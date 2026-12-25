"""E-A47 canonical retained-request histories; final issue/admit order is the sole defect."""

from __future__ import annotations

import copy
from typing import Any

from TestsU4.candidates import Candidates, Draft
from TestsU4.command_plan import batch_plan
from TestsU4.image import genesis_image
from TestsU4.model import SerialOracle, State, captures
from TestsU4.oracle import FOUNDER, INDEXES, canonical, configure, genesis, reference
from TestsU4.prefix_fixture import history
from TestsU4.transport import equal


def delivery(w: Any, request: dict[str, Any], entry: dict[str, Any], profile: dict[str, Any], *, at_ms: int = 0) -> dict[str, Any]:
    audit = w.oracle.supplied(request)
    if not isinstance(audit, dict):
        audit = next(p for p in w.state.audits if reference("request-record", p) == request)
    payload = {"caller_id": audit["caller_id"], "event": "reference_issued", "request": request,
               "entry": {"id": entry["id"], "revision": entry["revision"]}, "offered": [entry["archive"]],
               "terms": entry["terms"], "profile": profile, "at_ms": at_ms,
               **{key: copy.deepcopy(audit[key]) for key in ("principal", "credential_id", "scope", "policy")}}
    return w.stage_record("delivery-receipt", payload)


class FixtureWorld:
    def __init__(self):
        self.image = genesis_image()
        self.oracle = SerialOracle(ids=configure()["entropy"]["ids"])
        self.clock = 0
        self.scope = self.stage_blob(b"synthetic scope snapshot")
        self.policy = self.stage_blob(b"synthetic policy snapshot")
        self.effects: list[dict[str, Any]] = []

    @property
    def state(self) -> State:
        return self.oracle.state

    def stage_blob(self, data: bytes) -> dict[str, Any]:
        ref = self.image.put_blob(data)
        self.oracle.objects[("blob", ref["sha256"])] = data
        return ref

    def stage_record(self, kind: str, payload: dict[str, Any]) -> dict[str, Any]:
        ref = self.image.put_record(kind, payload)
        self.oracle.objects[(kind, ref["sha256"])] = copy.deepcopy(payload)
        return ref

    def context(self, route: str, body: bytes) -> dict[str, Any]:
        content = self.stage_record("request-content", {"caller_id": FOUNDER, "route": route, "body_mode": "json",
                    "captures": self.stage_blob(captures()), "query": self.stage_blob(b""), "body": self.stage_blob(body)})
        return {"actor": {"caller_id": FOUNDER, "principal": FOUNDER + ".principal", "credential_id": "credential",
                          "scope": self.scope, "policy": self.policy}, "received_ms": 0, "content": content}

    def request(self, statement: str) -> dict[str, Any]:
        return {"type": "request", "context": self.context("request", canonical({"statement": statement})), "statement": statement}

    def batch(self, commands: list[dict[str, Any]]) -> list[dict[str, Any]]:
        return self.commit(commands)["results"]

    def commit(self, commands: list[dict[str, Any]], *, reverse_last: bool = False) -> dict[str, Any]:
        previous = self.image.selected()[0]["generation"]
        result, trial = batch_plan(self.oracle, commands)
        self.oracle = trial
        if not result["effects"]:
            return result
        for kind, values in (("request-record", self.state.audits), ("row-origin", list(self.state.origins.values())),
                             ("row-revision", self.state.changes)):
            for payload in values:
                self.stage_record(kind, payload)
        effects = copy.deepcopy(result["effects"])
        if reverse_last:
            equal([effect["command"] for effect in effects], ["admit", "issue-reference"], "paired fixture changes only this complete final group")
            first = effects[0]["operation"]
            effects.reverse()
            for index, effect in enumerate(effects):
                effect["operation"] = first + index
        self.effects.extend(effects)
        g = genesis()
        g.update(number=self.state.generation, previous=previous, last_operation=self.state.operation,
                 last_request=self.state.request, last_answer=self.state.answer, last_change_seq=self.state.change,
                 catalog_revision=self.state.catalog, authority=history(self.image, "authority", self.effects),
                 requests=history(self.image, "requests", self.effects, "request"),
                 answers=history(self.image, "answers", self.effects, "answer"),
                 changes=history(self.image, "changes", self.effects, "row"))
        g["views"] = {index: {"covered_operation": 0, "tail_count": len(self.effects),
                              "tail_bytes": sum(len(canonical(effect)) for effect in self.effects)} for index in INDEXES}
        self.image.select(g)
        return result


def issue_image(*, illegal: bool = False, loose: bool = False, entry_id: str = "serial-entry") -> tuple[FixtureWorld, Draft, dict[str, Any]]:
    w = FixtureWorld()
    facts = Candidates(w)
    profile, challenge = facts.descriptors()
    w.commit([{"type": "provision", "caller_id": FOUNDER, "record": profile},
              {"type": "provision", "caller_id": FOUNDER, "record": challenge}])
    request = {"type": "request", "context": w.context("request", canonical({"statement": "retained original request"})),
               "statement": "retained original request"}
    w.commit([request])
    retained_request = reference("request-record", w.state.audits[-1])
    draft = facts.draft(entry_id)
    receipt = delivery(w, retained_request, draft.entry, profile)
    issue = {"type": "issue-reference", "caller_id": FOUNDER, "receipt": receipt}
    if not loose:
        w.commit([facts.admit(draft), issue], reverse_last=illegal)
    return w, draft, issue
