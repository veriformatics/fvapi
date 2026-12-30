"""Independent serial relation + synthetic candidate construction from C/P tables."""

from __future__ import annotations

import copy
from dataclasses import dataclass, field
from typing import Any

from TestsU4.oracle import (
    FOUNDER,
    MAX,
    STORE_ID,
    accepts,
    blob,
    canonical,
    configure,
    empty_head,
    envelope,
    error,
    head_valid,
    id128,
    reference,
)
from TestsU4.transport import Harness, Session, check, equal


def captures(values: dict[str, str] | None = None) -> bytes:
    return canonical({"format": "fvapi.captures.v1", "version": 1, "captures": values or {}})


def summary(state: State) -> dict[str, Any]:
    return {"store_id": state.store_id, "generation": state.generation, "last_operation": state.operation,
            "last_request": state.request, "last_answer": state.answer, "last_change_seq": state.change,
            "catalog_revision": state.catalog}


def intent(command: dict[str, Any]) -> dict[str, Any]:
    return {key: command[key] for key in ("statement", "artifact_sha256", "note") if key in command}


@dataclass
class State:
    store_id: str = STORE_ID
    founder: str = FOUNDER
    generation: int = 0
    operation: int = 0
    request: int = 0
    answer: int = 0
    change: int = 0
    catalog: int = 0
    rows: dict[tuple[str, str], dict[str, Any]] = field(default_factory=dict)
    origins: dict[tuple[str, str], dict[str, Any]] = field(default_factory=dict)
    entries: dict[tuple[str, int], dict[str, Any]] = field(default_factory=dict)
    idempotency: dict[tuple[str, str], tuple[dict[str, Any], str]] = field(default_factory=dict)
    audits: list[dict[str, Any]] = field(default_factory=list)
    answers: list[dict[str, Any]] = field(default_factory=list)
    changes: list[dict[str, Any]] = field(default_factory=list)
    effects: list[dict[str, Any]] = field(default_factory=list)
    receipts: set[str] = field(default_factory=set)
    attempts: dict[tuple[str, str], list[dict[str, Any]]] = field(default_factory=dict)

    def basis(self, *, staged: bool = False) -> dict[str, Any]:
        return {"store_id": self.store_id, "generation": self.generation + int(staged), "operation": self.operation,
                "decision_operation": self.operation, "catalog_revision": self.catalog}


@dataclass
class Expected:
    tag: str | None = None
    failure: dict[str, Any] | None = None
    payload: dict[str, Any] | None = None
    row: dict[str, Any] | None = None
    audit: dict[str, Any] | None = None
    effect_tag: str | None = None
    extra: dict[str, Any] = field(default_factory=dict)


class SerialOracle:
    def __init__(self, *, ids: list[dict[str, Any]], allow: bool = True):
        self.state = State()
        self.ids = copy.deepcopy(ids)
        self.position = 0
        self.allow = allow
        self.objects: dict[tuple[str, str], dict[str, Any] | bytes] = {}

    def supplied(self, ref: dict[str, Any]) -> Any:
        return self.objects.get((ref.get("kind", "blob"), ref["sha256"]))

    def allocate(self) -> str | dict[str, Any]:
        used = {row for _, row in self.state.rows} | {p["id"] for p in self.state.answers}
        for _ in range(8):
            if self.position >= len(self.ids):
                return error("entropy_unavailable")
            event = self.ids[self.position]
            self.position += 1
            if "error" in event:
                return error("entropy_unavailable")
            candidate = event["bytes"]
            if candidate not in used:
                return candidate
        return error("collision_exhausted")

    def audit(self, command: dict[str, Any], route: str, status: int, outcome: str) -> dict[str, Any]:
        context = command["context"]
        actor = context["actor"]
        return {**actor, "route": route, "received_ms": context["received_ms"], "status": status,
                "outcome": outcome, "retention": "retained", "content": context["content"]}

    def _finish(self, expected: Expected, caller: str, *, row: dict[str, Any] | None = None,
                audit: dict[str, Any] | None = None, answer: dict[str, Any] | None = None) -> Expected:
        s = self.state
        s.operation += 1
        if audit is not None:
            s.request += 1
            s.audits.append(copy.deepcopy(audit))
            expected.audit = audit
        if row is not None:
            s.change += 1
            row["seq"] = s.change
            s.rows[(caller, row["id"])] = copy.deepcopy(row)
            s.changes.append(copy.deepcopy(row))
            expected.row = copy.deepcopy(row)
        if answer is not None:
            s.answer += 1
            s.answers.append(copy.deepcopy(answer))
            expected.payload = answer
        effect = {"command": expected.effect_tag, "caller_id": caller, "operation": s.operation,
                  "generation": s.generation + 1}
        if expected.effect_tag == "provision":
            effect["descriptor"] = copy.deepcopy(expected.extra["record"])
        s.effects.append(effect)
        return expected

    def decide(self, command: dict[str, Any], *, batch_generation: int) -> Expected:
        s = self.state
        kind = command["type"]
        caller = command.get("caller_id", command.get("context", {}).get("actor", {}).get("caller_id", FOUNDER))
        context = command.get("context", {})
        now = context.get("received_ms", 0)
        # Driver transport owns field presence/types; these are domain guards.
        content: Any = None
        if "context" in command:
            content = self.supplied(context["content"])
            if content is None:
                return Expected(failure=error("corrupt", stage="node"))
            if not isinstance(content, dict) or content["caller_id"] != caller:
                return Expected(failure=error("caller_reference"))
        if kind == "noop":
            return Expected(tag="noop")
        if kind == "request":
            from TestsU4.oracle import SHA, SOURCE, TOKEN, text
            if (not SOURCE.accepts(command["statement"])
                    or ("note" in command and not text(0, 65536).accepts(command["note"]))
                    or ("artifact_sha256" in command and not SHA.accepts(command["artifact_sha256"]))
                    or ("idempotency_key" in command and not TOKEN.accepts(command["idempotency_key"]))):
                return Expected(failure=error("invalid"))
            binding = s.idempotency.get((caller, command.get("idempotency_key", ""))) if "idempotency_key" in command else None
            if binding:
                old_intent, row_id = binding
                if old_intent != intent(command):
                    return Expected(failure=error("idempotency_mismatch"))
                audit = self.audit(command, "request", 202, "replay")
                exp = Expected(tag="replay", payload=copy.deepcopy(s.rows[(caller, row_id)]), effect_tag="request-replay")
                return self._finish(exp, caller, audit=audit)
            row_id = self.allocate()
            if isinstance(row_id, dict):
                return Expected(failure=row_id)
            audit = self.audit(command, "request", 202, "queued")
            origin = {"caller_id": caller, "id": row_id, "origin": "request",
                      "keys": {"artifact_sha256": command["artifact_sha256"]} if "artifact_sha256" in command else {},
                      "created_ms": now, "request": reference("request-record", audit), **intent(command)}
            origin.pop("artifact_sha256", None)
            if "idempotency_key" in command:
                origin["idempotency_key"] = command["idempotency_key"]
            row = {"caller_id": caller, "id": row_id, "revision": 1, "origin": reference("row-origin", origin),
                   "state": "queued", "count": 1, "attempts": empty_head(), "attempt_count": 0,
                   "attempt_events": 0, "seq": s.change + 1, "updated_ms": now}
            s.origins[(caller, row_id)] = origin
            if "idempotency_key" in command:
                s.idempotency[(caller, command["idempotency_key"])] = (intent(command), row_id)
            return self._finish(Expected(tag="created", effect_tag="request-created"), caller, row=row, audit=audit)
        if kind in ("lookup-miss", "lookup-hit", "check-answer", "semantic-failure"):
            if kind.startswith("lookup") and not command["keys"]:
                return Expected(failure=error("invalid"))
            if kind == "check-answer" and command["input"] != content["body"]:
                return Expected(failure=error("caller_reference"))
            if kind in ("lookup-hit", "check-answer"):
                issuance = self.supplied(command["issuance"])
                expected_outcome = "hit" if kind == "lookup-hit" else "verification_failed" if command["verification"]["status"] == "failed" else command["verdict"]
                expected_audit = self.audit(command, "lookup" if kind == "lookup-hit" else "check", 200, expected_outcome)
                actor = context["actor"]
                if (not isinstance(issuance, dict) or issuance["request"] != reference("request-record", expected_audit)
                        or issuance["entry"] != command["entry"] or issuance["caller_id"] != caller
                        or any(issuance[k] != actor[k] for k in ("principal", "credential_id", "scope", "policy"))):
                    return Expected(failure=error("caller_reference"))
                # E-A87: lookup-hit / uncertified check offer archive alone; certified check offers [archive, cert]
                # with answer optional (absent or matching this command's own answer).
                cert_check = kind == "check-answer" and command["verification"]["status"] == "kernel_certificate"
                if cert_check:
                    if len(issuance["offered"]) != 2 or issuance["offered"][1] != command["verification"]["certificate"]:
                        return Expected(failure=error("caller_reference"))
                elif len(issuance["offered"]) != 1:
                    return Expected(failure=error("caller_reference"))
                entry_p = s.entries.get((command["entry"]["id"], command["entry"]["revision"]))
                if entry_p is not None and (issuance["offered"][0] != entry_p["archive"] or issuance["terms"] != entry_p["terms"]):
                    return Expected(failure=error("caller_reference"))
                if "answer" in issuance and any(reference("answer", a) == issuance["answer"] for a in s.answers):
                    return Expected(failure=error("caller_reference"))
            basis = command["basis"]
            prefix, source_generation = basis["operation"], basis["generation"]
            group_ends = {effect["generation"]: effect["operation"] for effect in s.effects
                          if effect["generation"] <= s.generation}
            committed_boundary = group_ends.get(s.generation, 0)
            valid_source = ((source_generation == 0 and prefix == 0)
                            or (0 < source_generation <= s.generation and group_ends.get(source_generation) == prefix)
                            or (source_generation == batch_generation and committed_boundary < prefix <= s.operation))
            prefix_catalog = sum(effect["command"] == "admit" for effect in s.effects[:prefix])
            if (basis["store_id"] != s.store_id or command.get("expected_catalog_revision", s.catalog) != s.catalog
                    or not valid_source or prefix > s.operation or basis["catalog_revision"] != prefix_catalog
                    or basis["catalog_revision"] != s.catalog or basis["decision_operation"] != s.operation):
                return Expected(failure=error("stale_basis"))
            if kind == "semantic-failure" and (basis["operation"] != s.operation or basis["catalog_revision"] != s.catalog):
                return Expected(failure=error("stale_basis"))
            if kind in ("lookup-hit", "check-answer") and (command["entry"]["id"], command["entry"]["revision"]) not in s.entries:
                return Expected(failure=error("missing_entry"))
            if not self.allow:
                return Expected(failure=error("owner_rejected"))
            if kind == "semantic-failure":
                if (command["route"], command["status"], command["outcome"]) not in {
                    ("check", 404, "unknown_entry"), ("check", 409, "no_checker"), ("check", 409, "unknown_entry"),
                    *((r, status, result) for r in ("claim", "release", "decline", "resolve")
                      for status, result in ((404, "unknown_row"), (409, "bad_transition"))),
                }:
                    return Expected(failure=error("invalid"))
                audit = self.audit(command, command["route"], command["status"], command["outcome"])
                return self._finish(Expected(tag="recorded_failure", effect_tag="semantic-failure",
                                             extra={"status": command["status"], "outcome": command["outcome"]}), caller, audit=audit)
            row_id: str | dict[str, Any] = ""
            row = None
            match = None
            if kind == "lookup-miss":
                match = next((p for (c, rid), p in s.rows.items()
                              if c == caller and p["state"] in ("queued", "being_proved")
                              and s.origins[(c, rid)]["origin"] == "miss"
                              and s.origins[(c, rid)]["keys"] == command["keys"]), None)
                if match is None:
                    row_id = self.allocate()
                    if isinstance(row_id, dict):
                        return Expected(failure=row_id)
                    # Reserve the row in the shared namespace before the answer allocation.
                    self.state.rows[(caller, row_id)] = {"id": row_id}
                else:
                    row_id = match["id"]
            answer_id = self.allocate()
            if isinstance(answer_id, dict):
                return Expected(failure=answer_id)
            audit = self.audit(command, "lookup" if kind.startswith("lookup") else "check", 404 if kind == "lookup-miss" else 200,
                               "miss" if kind == "lookup-miss" else "hit" if kind == "lookup-hit" else
                               "verification_failed" if command["verification"]["status"] == "failed" else command["verdict"])
            result = {"operation": "lookup", "keys": command["keys"], "outcome": "miss" if kind == "lookup-miss" else "hit"} if kind.startswith("lookup") else {
                "operation": "check", **{key: command[key] for key in ("entry", "spec_id", "input", "output", "verdict", "coverage", "verification")}}
            if kind == "lookup-hit":
                result["entry"] = command["entry"]
            answer = {"caller_id": caller, "id": answer_id, "at_ms": now, "request": reference("request-record", audit),
                      "basis": copy.deepcopy(command["basis"]), "result": result}
            if kind in ("lookup-hit", "check-answer"):
                issuance = self.supplied(command["issuance"])
                if isinstance(issuance, dict) and "answer" in issuance and issuance["answer"] != reference("answer", answer):
                    return Expected(failure=error("caller_reference"))
                s.receipts.add(command["issuance"]["sha256"])
            effect_tag = "lookup-hit" if kind == "lookup-hit" else "check-answer"
            if kind == "lookup-miss":
                assert isinstance(row_id, str)
                if match is None:
                    origin = {"caller_id": caller, "id": row_id, "origin": "miss", "keys": copy.deepcopy(command["keys"]),
                              "created_ms": now, "request": reference("request-record", audit)}
                    s.origins[(caller, row_id)] = origin
                    row = {"caller_id": caller, "id": row_id, "revision": 1, "origin": reference("row-origin", origin),
                           "state": "queued", "count": 1, "attempts": empty_head(), "attempt_count": 0,
                           "attempt_events": 0, "seq": s.change + 1, "updated_ms": now}
                    effect_tag = "lookup-miss-new"
                else:
                    row = {**copy.deepcopy(match), "revision": match["revision"] + 1, "count": match["count"] + 1,
                           "seq": s.change + 1, "updated_ms": now}
                    effect_tag = "lookup-miss-coalesce"
            return self._finish(Expected(tag="answer", effect_tag=effect_tag), caller, row=row, audit=audit, answer=answer)
        if kind == "row-update":
            old = s.rows.get((caller, command["row"]))
            if old is None:
                return Expected(failure=error("missing_row"))
            if old["revision"] != command["expected_revision"]:
                return Expected(failure=error("revision_conflict"))
            origin = s.origins[(caller, old["id"])]
            state = command["state"]
            if (("entry" in command) != (state == "added") or ("reason" in command) != (state == "declined")
                    or ("resolved" in command and origin["origin"] != "miss")
                    or (command["action"] == "resolve" and "resolved" in old)
                    or ("resolved" in old and command.get("resolved", old["resolved"]) != old["resolved"])):
                return Expected(failure=error("invalid"))
            if (state in ("queued", "being_proved") and origin["origin"] == "miss"
                    and any(c == caller and row_id != old["id"] and row["state"] in ("queued", "being_proved")
                            and s.origins[(c, row_id)]["origin"] == "miss"
                            and s.origins[(c, row_id)]["keys"] == origin["keys"]
                            for (c, row_id), row in s.rows.items())):
                return Expected(failure=error("invalid"))
            if not self.allow:
                return Expected(failure=error("owner_rejected"))
            new = {key: copy.deepcopy(value) for key, value in old.items() if key not in {"state", "entry", "reason"}}
            new.update(state=state)
            for key in ("resolved", "entry", "reason"):
                if key in command:
                    new[key] = copy.deepcopy(command[key])
            if "attempt" in command:
                fact = self.supplied(command["attempt"])
                if not isinstance(fact, dict) or fact["caller_id"] != caller or fact["row"] != old["id"]:
                    return Expected(failure=error("caller_reference"))
                facts = s.attempts.setdefault((caller, old["id"]), [])
                latest = next((f for f in reversed(facts) if f["number"] == fact["number"]), None)
                if (fact["event"] != old["attempt_events"] + 1
                        or (latest is None and (fact["number"] != old["attempt_count"] + 1 or fact["version"] != 1))
                        or (latest is not None and (fact["version"] != latest["version"] + 1
                            or any(fact[k] != latest[k] for k in ("claimed_ms", "expires_ms"))))):
                    return Expected(failure=error("invalid"))
                facts.append(copy.deepcopy(fact))
                new["attempt_count"] += int(latest is None)
                new["attempt_events"] += 1
                new["attempts"] = {"_logical_events": copy.deepcopy(facts)}
            comparable = lambda p: {key: value for key, value in p.items() if key not in {"revision", "seq", "updated_ms"}}
            if comparable(new) == comparable(old):
                return Expected(failure=error("invalid"))
            new.update(revision=old["revision"] + 1, seq=s.change + 1, updated_ms=now)
            audit = self.audit(command, command["action"], 200, "row_updated")
            return self._finish(Expected(tag="updated", effect_tag="row-update"), caller, row=new, audit=audit)
        if kind == "provision":
            ref = command["record"]
            if caller != s.founder:
                return Expected(failure=error("caller_reference"))
            if not self.allow:
                return Expected(failure=error("owner_rejected"))
            payload = self.supplied(ref)
            if payload is None:
                return Expected(failure=error("corrupt", stage="node"))
            if not isinstance(payload, dict) or payload["caller_id"] != s.founder:
                return Expected(failure=error("caller_reference"))
            key = (ref["kind"], ref["sha256"])
            if any(effect["command"] == "provision" and (effect["descriptor"]["kind"], effect["descriptor"]["sha256"]) == key for effect in s.effects):
                return Expected(tag="provisioned", extra={"record": ref})
            return self._finish(Expected(tag="provisioned", effect_tag="provision", extra={"record": ref}), caller)
        if kind == "issue-reference":
            receipt = command["receipt"]
            payload = self.supplied(receipt)
            if payload is None:
                return Expected(failure=error("corrupt", stage="node"))
            if (not isinstance(payload, dict) or payload.get("caller_id") != caller
                    or "entry" not in payload
                    or (payload["entry"]["id"], payload["entry"]["revision"]) not in s.entries):
                return Expected(failure=error("caller_reference"))
            # E-A87 (CertificateNamed): C07 with two offers must name its answer at caller_reference rank,
            # before duplicate, owner_rejected and candidate DFS.
            if len(payload["offered"]) == 2 and "answer" not in payload:
                return Expected(failure=error("caller_reference"))
            entry_p = s.entries[(payload["entry"]["id"], payload["entry"]["revision"])]
            if payload["terms"] != entry_p["terms"]:
                return Expected(failure=error("caller_reference"))
            if "answer" in payload:
                ans = next((a for a in s.answers if reference("answer", a) == payload["answer"]), None)
                if (ans is None or ans["caller_id"] != caller or ans["request"] != payload["request"]
                        or ans["result"].get("entry") != payload["entry"]):
                    return Expected(failure=error("caller_reference"))
                res = ans["result"]
                expected_offers = ([entry_p["archive"], res["verification"]["certificate"]]
                                   if res["operation"] == "check" and res["verification"]["status"] == "kernel_certificate"
                                   else [entry_p["archive"]])
                if payload["offered"] != expected_offers:
                    return Expected(failure=error("caller_reference"))
            elif payload["offered"] != [entry_p["archive"]]:
                return Expected(failure=error("caller_reference"))
            if receipt["sha256"] in s.receipts:
                return Expected(failure=error("duplicate"))
            if not self.allow:
                return Expected(failure=error("owner_rejected"))
            s.receipts.add(receipt["sha256"])
            return self._finish(Expected(tag="issued", effect_tag="issue-reference", extra={"receipt": receipt}), caller)
        if kind == "admit":
            p = self.supplied(command["entry"])
            receipt = self.supplied(command["receipt"])
            if p is None or receipt is None:
                return Expected(failure=error("corrupt", stage="node"))
            if not isinstance(p, dict) or not isinstance(receipt, dict):
                return Expected(failure=error("invalid"))
            if receipt["entry"] != {"id": p["id"], "revision": p["revision"]}:
                return Expected(failure=error("invalid"))
            if (p["caller_id"] != caller or receipt["caller_id"] != caller
                    or not any(effect["command"] == "provision" and effect["descriptor"] == receipt["challenge"]
                               and effect["generation"] <= s.generation for effect in s.effects)):
                return Expected(failure=error("caller_reference"))
            old_row = s.rows.get((caller, command["row"]["id"])) if "row" in command else None
            if "row" in command and old_row is None:
                return Expected(failure=error("missing_row"))
            revisions = [rev for (entry_id, rev) in s.entries if entry_id == p["id"]]
            previous = max(revisions, default=0)
            if (command["expected_revision"] != previous
                    or old_row is not None and old_row["revision"] != command["row"]["expected_revision"]):
                return Expected(failure=error("revision_conflict"))
            # C11b: MAX has no next tuple; later owner/ordered-overflow guards still apply.
            if previous < MAX:
                if (p["id"], p["revision"]) in s.entries:
                    return Expected(failure=error("duplicate"))
                if p["revision"] != previous + 1:
                    return Expected(failure=error("revision_conflict"))
            if not self.allow:
                return Expected(failure=error("owner_rejected"))
            allocations = [("operation", s.operation), ("request", s.request)]
            if old_row is not None:
                allocations.append(("change", s.change))
            allocations.extend([("catalog", s.catalog), ("entry_revision", previous)])
            if old_row is not None:
                allocations.append(("row_revision", old_row["revision"]))
            for field_name, old_value in allocations:
                if old_value == MAX:
                    return Expected(failure=error("overflow", field=field_name))
            s.entries[(p["id"], p["revision"])] = copy.deepcopy(p)
            s.catalog += 1
            audit = self.audit(command, "admit", 200, "admitted")
            exp = Expected(tag="admitted", effect_tag="admit", extra={"entry": {"id": p["id"], "revision": p["revision"]},
                                                                      "admission": command["receipt"]})
            row = None
            if old_row is not None:
                row = {key: copy.deepcopy(value) for key, value in old_row.items() if key != "reason"}
                row.update(state="added", entry=exp.extra["entry"], revision=old_row["revision"] + 1,
                           seq=s.change + 1, updated_ms=now)
            return self._finish(exp, caller, row=row, audit=audit)
        return Expected(failure=error("invalid"))

    def batch(self, commands: list[dict[str, Any]]) -> tuple[list[Expected], dict[str, Any]]:
        start = copy.deepcopy(self.state)
        expected: list[Expected] = []
        for command in commands:
            before = copy.deepcopy(self.state)
            result = self.decide(command, batch_generation=start.generation + 1)
            if result.failure:
                self.state = before
            expected.append(result)
        if self.state.operation != start.operation:
            self.state.generation = start.generation + 1
        return expected, summary(self.state)


class World:
    def __init__(self, session: Session, *, configuration: dict[str, Any] | None = None,
                 store_id: str = STORE_ID, founder: str = FOUNDER, initialize: bool = True):
        self.session = session
        self.configuration = configuration or configure()
        self.oracle = SerialOracle(ids=self.configuration["entropy"]["ids"], allow=self.configuration["owner_policy"]["allow"])
        self.oracle.state.store_id = store_id
        self.oracle.state.founder = founder
        self.founder = founder
        self.clock = self.configuration["clock_ms"]
        self.pin_number = 800001
        self.collection_number = 0
        self.collection_epoch = 0
        self.actual_rows: dict[tuple[str, str], dict[str, Any]] = {}
        self.actual_entries: dict[tuple[str, int], dict[str, Any]] = {}
        self.row_versions: dict[tuple[str, str, int], dict[str, Any]] = {}
        self.actual_answers: list[dict[str, Any]] = []
        self.actual_changes: list[dict[str, Any]] = []
        self.actual_audits: list[dict[str, Any]] = []
        self.effect_records: list[dict[str, Any]] = []
        self.session.send(self.configuration).ok()
        if initialize:
            equal(self.session.send({"op": "init", "store_id": store_id, "founder": founder}).ok(), summary(self.oracle.state), "init summary")
        self.scope = self.stage_blob(b"synthetic scope snapshot")
        self.policy = self.stage_blob(b"synthetic policy snapshot")

    @property
    def state(self) -> State:
        return self.oracle.state

    def stage_blob(self, data: bytes) -> dict[str, Any]:
        ref = self.session.stage(data)
        self.oracle.objects[("blob", ref["sha256"])] = data
        return ref

    def stage_record(self, kind: str, p: dict[str, Any]) -> dict[str, Any]:
        ref = self.session.stage(canonical(envelope(kind, p)), kind)
        self.oracle.objects[(kind, ref["sha256"])] = copy.deepcopy(p)
        return ref

    def actor(self, caller: str = FOUNDER, credential: str = "credential") -> dict[str, Any]:
        return {"caller_id": caller, "principal": caller + ".principal", "credential_id": credential,
                "scope": self.scope, "policy": self.policy}

    def context(self, route: str, body: bytes, *, caller: str = FOUNDER, credential: str = "credential",
                query: bytes = b"", route_captures: dict[str, str] | None = None) -> dict[str, Any]:
        mode = "bytes" if route == "check" else "json" if route in {
            "request", "lookup", "claim", "release", "decline", "resolve", "admit"} else "none"
        content = {"caller_id": caller, "route": route, "body_mode": mode,
                   "captures": self.stage_blob(captures(route_captures)), "query": self.stage_blob(query), "body": self.stage_blob(body)}
        return {"actor": self.actor(caller, credential), "received_ms": self.clock,
                "content": self.stage_record("request-content", content)}

    def request(self, statement: str = "example : True := True.intro", *, caller: str = FOUNDER,
                credential: str = "credential", raw_body: bytes | None = None, **optionals: Any) -> dict[str, Any]:
        body = {"statement": statement, **optionals}
        return {"type": "request", "context": self.context("request", raw_body if raw_body is not None else canonical(body),
                                                            caller=caller, credential=credential), **body}

    def miss(self, keys: dict[str, str], *, caller: str = FOUNDER, basis: dict[str, Any] | None = None) -> dict[str, Any]:
        return {"type": "lookup-miss", "context": self.context("lookup", canonical(keys), caller=caller),
                "keys": keys, "basis": copy.deepcopy(basis or self.state.basis()), "expected_catalog_revision": self.state.catalog}

    def update(self, row: str, *, action: str, state: str, caller: str = FOUNDER,
               expected_revision: int | None = None, **fields: Any) -> dict[str, Any]:
        payload = {key: fields[key] for key in ("reason", "statement") if key in fields}
        if "resolved" in fields:
            payload["statement"] = fields["resolved"]["statement"]
        old = self.state.rows.get((caller, row), {})
        return {"type": "row-update", "context": self.context(action, canonical(payload), caller=caller, route_captures={"id": row}),
                "row": row, "expected_revision": expected_revision if expected_revision is not None else old.get("revision", 1),
                "action": action, "state": state, **fields}

    def pin(self) -> str:
        ident = id128(self.pin_number)
        self.pin_number += 1
        result = self.session.send({"op": "pin", "pin": ident}).ok()
        equal(set(result), {"pin", "instance_id", "snapshot"}, "pin fields")
        equal(result["pin"], ident, "pin id")
        equal(result["snapshot"], summary(self.state), "pin snapshot")
        return ident

    def object(self, pin: str, ref: dict[str, Any]) -> bytes:
        reply = self.session.send({"op": "read-object", "pin": pin, "reference": ref})
        result = reply.ok()
        data = reply.bodies[result["data"]]
        equal(blob(data), {key: ref[key] for key in ("bytes", "sha256")}, "read-object exact bytes/address")
        return data

    def _row(self, actual: dict[str, Any], expected: dict[str, Any], *, record_reads: bool = False) -> None:
        equal(set(actual), {"record", "payload"}, "row snapshot fields")
        p = actual["payload"]
        e = copy.deepcopy(expected)
        logical = e["attempts"].get("_logical_events")
        if logical is not None:
            check(head_valid(p["attempts"]), "valid bounded attempt head")
            equal(p["attempts"]["count"], len(logical), "attempt facts count")
            e["attempts"] = p["attempts"]
        equal(p, e, "serial row payload")
        equal(actual["record"], reference("row-revision", p), "row exact canonical address")
        if record_reads:
            pin = self.pin()
            equal(self.object(pin, actual["record"]), canonical(envelope("row-revision", e)), "selected row bytes")
            self.session.send({"op": "release", "pin": pin}).ok()

    def batch(self, commands: list[dict[str, Any]], *, check_objects: bool = False) -> list[dict[str, Any]]:
        expected, expected_summary = self.oracle.batch(commands)
        response = self.session.send({"op": "batch", "commands": commands}).ok()
        equal(set(response), {"results", "snapshot", "effects"}, "batch fields")
        equal(response["snapshot"], expected_summary, "committed counters")
        equal(len(response["results"]), len(commands), "one serial result per command")
        effect_expected = [item for item in expected if item.effect_tag]
        effect_commands = [command for command, item in zip(commands, expected, strict=True) if item.effect_tag]
        equal(len(response["effects"]), len(effect_expected), "authority effect count")
        for actual, exp, command in zip(response["results"], expected, commands, strict=True):
            if exp.failure:
                equal(actual, {"error": exp.failure}, "command-local failure")
                continue
            equal(set(actual), {"result"}, "successful command wrapper")
            result = actual["result"]
            equal(result.get("tag"), exp.tag, "serial result tag")
            result_fields = {"created": {"row"}, "replay": {"row"}, "updated": {"row"},
                             "answer": {"answer"} | ({"row"} if exp.row else set()),
                             "admitted": {"entry", "admission"} | ({"row"} if exp.row else set()),
                             "issued": {"receipt"}, "recorded_failure": {"status", "outcome", "audit"},
                             "provisioned": {"record"}, "noop": set()}
            assert exp.tag is not None
            equal(set(result), {"tag"} | result_fields[exp.tag], "closed command result fields")
            if exp.tag in ("created", "updated"):
                assert exp.row is not None
                self._row(result["row"], exp.row)
                self.actual_rows[(exp.row["caller_id"], exp.row["id"])] = result["row"]
                self.actual_changes.append(result["row"])
            elif exp.tag == "replay":
                assert exp.payload is not None
                self._row(result["row"], exp.payload)
            elif exp.tag == "answer":
                assert exp.payload is not None
                equal(result["answer"], {"record": reference("answer", exp.payload), "payload": exp.payload}, "exact answer snapshot")
                self.actual_answers.append(result["answer"])
                equal("row" in result, exp.row is not None, "miss-only row result")
                if exp.row is not None:
                    self._row(result["row"], exp.row)
                    self.actual_rows[(exp.row["caller_id"], exp.row["id"])] = result["row"]
                    self.actual_changes.append(result["row"])
            elif exp.tag == "admitted":
                entry_payload = self.oracle.supplied(command["entry"])
                assert isinstance(entry_payload, dict)
                self.actual_entries[(entry_payload["id"], entry_payload["revision"])] = {
                    "record": command["entry"], "payload": entry_payload}
                for key, value in exp.extra.items():
                    equal(result[key], value, key)
                if exp.row is not None:
                    self._row(result["row"], exp.row)
                    self.actual_rows[(exp.row["caller_id"], exp.row["id"])] = result["row"]
                    self.actual_changes.append(result["row"])
            elif exp.tag == "recorded_failure":
                assert exp.audit is not None
                equal(result, {"tag": exp.tag, **exp.extra, "audit": reference("request-record", exp.audit)}, "retained failure identity")
            else:
                equal(result, {"tag": exp.tag, **exp.extra}, "result fields")
            if exp.row is not None:
                self.row_versions[(exp.row["caller_id"], exp.row["id"], exp.row["revision"])] = result["row"]
            if exp.audit is not None:
                self.actual_audits.append({"record": reference("request-record", exp.audit), "payload": exp.audit})
        for actual, exp, command in zip(response["effects"], effect_expected, effect_commands, strict=True):
            from TestsU4.oracle import EFFECT, EFFECT_FIELDS
            assert exp.effect_tag is not None
            check(accepts(EFFECT, actual), "closed C12 authority effect schema")
            equal(actual["command"], exp.effect_tag, "authority command tag")
            equal(actual["generation"], self.state.generation, "one generation for effect batch")
            equal(actual["operation"], len(self.effect_records) + 1, "contiguous operation")
            equal(set(actual) - {"operation", "generation", "command", "caller_id"},
                  set(EFFECT_FIELDS[exp.effect_tag]) | ({"row"} if exp.tag == "admitted" and exp.row else set()), "exact effect members")
            if exp.audit is not None:
                equal(actual["request"], reference("request-record", exp.audit), "effect audit identity")
            if exp.row is not None:
                equal(actual["row"], self.row_versions[(exp.row["caller_id"], exp.row["id"], exp.row["revision"])]["record"], "effect row identity")
            if exp.payload is not None and exp.tag == "answer":
                equal(actual["answer"], reference("answer", exp.payload), "effect answer identity")
            if command["type"] in ("lookup-hit", "check-answer"):
                equal(actual["receipt"], command["issuance"], "answer and issuance commit atomically")
            if command["type"] == "admit":
                equal(actual["entry"], command["entry"], "exact candidate entry selected")
                equal(actual["receipt"], command["receipt"], "exact admission receipt selected")
            if command["type"] == "issue-reference":
                equal(actual["receipt"], command["receipt"], "exact independent issuance selected")
            if command["type"] == "provision":
                equal(actual["descriptor"], command["record"], "exact descriptor selected")
            self.effect_records.append(actual)
        if check_objects:
            self.validate_reads()
        return response["results"]

    def page(self, pin: str, collection: str, *, caller: str = FOUNDER, filter: dict[str, Any] | None = None,
             limit: int = 1000, byte_budget: int = 1048576, **fields: Any) -> dict[str, Any]:
        result = self.session.send({"op": "page", "pin": pin, "collection": collection, "caller": caller,
                                    "filter": filter or {}, "limit": limit, "byte_budget": byte_budget, **fields}).ok()
        if collection in {"catalog", "rows", "answers", "attempts", "other_matches", "key_matches"}:
            if self.collection_epoch != self.session.instance_epoch:
                self.collection_number = 0
                self.collection_epoch = self.session.instance_epoch
            self.collection_number += 1
            equal(result["collection_id"], id128(self.collection_number), "instance-local collection sequence, no cursor entropy")
        return result

    def validate_reads(self) -> None:
        pin = self.pin()
        entries = [snapshot for _, snapshot in sorted(self.actual_entries.items())]
        expected_entries = [{"entry": {"id": p["payload"]["id"], "revision": p["payload"]["revision"]}, "record": p["record"]} for p in entries]
        equal(self.page(pin, "entries")["items"], expected_entries, "all admitted revisions retained in entry index")
        heads: dict[str, dict[str, Any]] = {}
        for item in entries:
            heads[item["payload"]["id"]] = item
            equal(self.object(pin, item["record"]), canonical(envelope("entry-revision", item["payload"])), "entry bytes preserved")
        expected_heads = [{"entry": {"id": p["payload"]["id"], "revision": p["payload"]["revision"]}, "record": p["record"]} for p in heads.values()]
        equal(self.page(pin, "entry-heads")["items"], expected_heads, "greatest revision per entry id")
        equal(self.page(pin, "catalog")["items"], list(heads.values()), "structural dev catalog order is entry-head id")
        callers = {FOUNDER} | {caller for caller, _ in self.state.rows}
        for caller in sorted(callers):
            rows = sorted((item for (c, _), item in self.actual_rows.items() if c == caller), key=lambda r: r["payload"]["id"])
            result = self.page(pin, "rows_index", caller=caller)
            equal(result["items"], [{"caller_id": caller, "id": row["payload"]["id"], "record": row["record"]} for row in rows], "rows index = independent serial state")
            equal(result["total"], len(rows), "caller rows total")
            audits = [p for p in self.actual_audits if p["payload"]["caller_id"] == caller]
            equal(self.page(pin, "requests", caller=caller)["items"], audits, "audit stream order and caller")
            answers = [p for p in self.actual_answers if p["payload"]["caller_id"] == caller]
            equal(self.page(pin, "answers", caller=caller)["items"], answers, "answer stream order and caller")
            changes = [p for p in self.actual_changes if p["payload"]["caller_id"] == caller]
            change_page = self.page(pin, "changes", caller=caller, filter={"since": 0})
            equal(change_page["rows"], changes, "changes preserve historical revisions")
            equal(change_page["last_seq"], changes[-1]["payload"]["seq"] if changes else 0, "changes last seq")
            equal(change_page["more"], False, "complete changes")
            for row in rows:
                p = row["payload"]
                equal(self.object(pin, row["record"]), canonical(envelope("row-revision", p)), "row bytes")
                origin = self.state.origins[(caller, p["id"])]
                equal(self.object(pin, p["origin"]), canonical(envelope("row-origin", origin)), "immutable origin bytes")
            for (c, key), (_, row_id) in self.state.idempotency.items():
                if c == caller:
                    origin = self.state.origins[(c, row_id)]
                    expected = [{"caller_id": c, "key": key, "origin": reference("row-origin", origin), "row": row_id}]
                    equal(self.page(pin, "idempotency", caller=c, filter={"key": key})["items"], expected, "idempotency original binding")
        self.session.send({"op": "release", "pin": pin}).ok()

    def close(self) -> None:
        self.session.send({"op": "close"}).ok()


def with_world(harness: Harness, run: Any, *, configuration: dict[str, Any] | None = None) -> None:
    with harness.session() as session:
        world = World(session, configuration=configuration)
        run(world)
        world.close()
