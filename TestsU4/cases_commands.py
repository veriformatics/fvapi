"""C00–C25/D06 differential cases at the model-driver boundary."""

from __future__ import annotations

import copy
import random
from typing import Any

from TestsU4.model import SerialOracle, State, World, summary, with_world
from TestsU4.oracle import (
    FOUNDER,
    MAX,
    RAW,
    canonical,
    configure,
    envelope,
    error,
    id128,
    sha,
)
from TestsU4.transport import Case, Harness, check, equal, frame


def _create(w: World, **fields: Any) -> str:
    result = w.batch([w.request(**fields)])[0]["result"]
    return result["row"]["payload"]["id"]


def _close(w: World, row: str, *, caller: str = FOUNDER) -> None:
    w.batch([w.update(row, action="decline", state="declined", caller=caller, reason="not selected")])


def _attempt(w: World, row: str, *, number: int, version: int, event: int, state: str = "active",
             claimed_ms: int = 0, expires_ms: int = 100, ended_ms: int | None = None,
             caller: str = FOUNDER) -> dict[str, Any]:
    payload = {"caller_id": caller, "row": row, "number": number, "version": version, "event": event,
               "state": state, "claimed_ms": claimed_ms, "expires_ms": expires_ms}
    if ended_ms is not None:
        payload["ended_ms"] = ended_ms
    return w.stage_record("row-attempt", payload)


def cases() -> list[Case]:
    out: list[Case] = []

    def add(ident: str, fn: Any, source: str = "C01/C11/C12", configuration: dict[str, Any] | None = None) -> None:
        out.append(Case(ident, "T2", source, lambda h, f=fn, c=configuration: with_world(h, f, configuration=c)))

    def noop(w: World) -> None:
        before = summary(w.state)
        for _ in range(3):
            w.batch([{"type": "noop", "caller_id": FOUNDER}])
        equal(summary(w.state), before, "no-effect batch retains exact generation")
        pin = w.pin()
        for collection, filter in (("rows_index", {}), ("entries", {}), ("requests", {}), ("changes", {"since": 0})):
            page = w.page(pin, collection, filter=filter)
            equal(page.get("items", page.get("rows")), [], "empty genesis collection")
        w.session.send({"op": "release", "pin": pin}).ok()
    add("C10-noop-empty-genesis", noop, "C10/C11/P24")

    def one(w: World) -> None:
        _create(w, note="", artifact_sha256=sha(RAW), idempotency_key="A._~-9")
        w.validate_reads()
        pin = w.pin()
        audit = w.actual_audits[0]["payload"]
        content_ref = audit["content"]
        content = w.oracle.supplied(content_ref)
        equal(w.object(pin, content_ref), canonical(envelope("request-content", content)), "exact retained content descriptor")
        assert isinstance(content, dict)
        body = w.oracle.supplied(content["body"])
        equal(w.object(pin, content["body"]), body, "exact original transport body")
        equal(set(audit), {"caller_id", "principal", "credential_id", "scope", "policy", "route", "received_ms", "status", "outcome", "retention", "content"}, "audit no secret/body/query/captures fields")
        w.session.send({"op": "release", "pin": pin}).ok()
    add("C01-created-audit-content-atomic", one, "P07/P08/P10/P11/C01")

    def idempotent(w: World) -> None:
        row = _create(w, statement="x\r\n", note="", idempotency_key="key")
        w.batch([w.request(statement="x\r\n", note="", idempotency_key="key", credential="replacement")])
        _close(w, row)
        w.batch([w.request(statement="x\r\n", note="", idempotency_key="key")])
        equal(w.state.change, 2, "replays do not allocate changes")
        equal(w.state.request, 4, "replays append audits")
        equal(w.state.rows[(FOUNDER, row)]["state"], "declined", "replay returns latest closed row")
        w.validate_reads()
    add("C01-idempotency-credential-closed-replay", idempotent, "C01/Q1/C11")

    mismatches = [
        ("statement-space", {"statement": "x "}), ("line-endings", {"statement": "x\r\n"}),
        ("note-empty-present", {"note": ""}), ("note-whitespace", {"note": " "}),
        ("artifact-present", {"artifact_sha256": "0" * 64}), ("unicode-not-normalized", {"statement": "é"}),
    ]
    for label, change in mismatches:
        def mismatch(w: World, change: dict[str, Any] = change, label: str = label) -> None:
            statement = "é" if "unicode" in label else "x"
            _create(w, statement=statement, idempotency_key="key")
            before = summary(w.state)
            request_fields: dict[str, Any] = {"statement": statement, "idempotency_key": "key", **change}
            command = w.request(**request_fields)
            result = w.batch([command])[0]
            equal(result, {"error": error("idempotency_mismatch")}, "different exact decoded intent")
            equal(summary(w.state), before, "mismatch publishes no audit/effect")
            w.validate_reads()
        add(f"C01-idempotency-mismatch-{label}", mismatch, "C00c/C01/Q1")

    def spellings(w: World) -> None:
        first = b'{ "statement" : "x", "idempotency_key" : "key" }'
        second = b'{"idempotency_key":"key","statement":"\\u0078"}'
        _create(w, statement="x", idempotency_key="key", raw_body=first)
        w.batch([w.request(statement="x", idempotency_key="key", raw_body=second)])
        equal(w.state.change, 1, "decoded equality ignores JSON spelling")
        w.validate_reads()
        pin = w.pin()
        retained: list[bytes] = []
        for audit in w.actual_audits:
            content = w.oracle.supplied(audit["payload"]["content"])
            assert isinstance(content, dict)
            retained.append(w.object(pin, content["body"]))
        equal(retained, [first, second], "raw spelling remains exact in separate content")
        w.session.send({"op": "release", "pin": pin}).ok()
    add("C01-decoded-idempotency-raw-content-distinct", spellings, "P10/C01/Q1/J")

    def namespaces(w: World) -> None:
        a = _create(w, caller="callerA", idempotency_key="same")
        b = _create(w, caller="callerB", idempotency_key="same")
        check(a != b, "shared generated-id namespace across callers")
        w.batch([w.request(caller="callerA", idempotency_key="same"), w.request(caller="callerB", idempotency_key="same")])
        equal(w.state.change, 2, "caller-key namespaces independent")
        w.validate_reads()
    add("C01-caller-idempotency-isolation", namespaces, "P00e/Q1/Q3")

    def serial(w: World) -> None:
        a = w.request(statement="a", idempotency_key="same")
        replay = w.request(statement="a", idempotency_key="same")
        bad = w.request(statement="b", idempotency_key="same")
        later = w.request(statement="later")
        values = w.batch([a, replay, bad, later])
        equal(values[0]["result"]["row"], values[1]["result"]["row"], "serial replay snapshot")
        equal([p["command"] for p in w.effect_records], ["request-created", "request-replay", "request-created"], "failure between successes has no effect")
        equal(w.state.generation, 1, "one durable batch generation")
        w.validate_reads()
    add("C21-batch-created-replay-reject-following-success", serial, "C01/C11/C12/C21")

    for field, value in (("statement", ""), ("statement", " \t\r\n"), ("statement", "x\0"),
                         ("statement", "x" * 65537), ("note", "x" * 65537), ("artifact_sha256", "A" * 64)):
        label = f"{field}-{len(value)}-{sha(value.encode())[:8]}"
        if len(value.encode("utf-8")) > 65536:
            def overcap(h: Harness, field: str = field, value: str = value) -> None:
                with h.session() as session:
                    w = World(session)
                    body = {"statement": "x", field: value}
                    command = {"type": "request", "context": w.context("request", canonical(body)), **body}
                    # V01's complete header is J1: this cannot reach a domain decision.
                    session.misuse(frame({"op": "batch", "commands": [command]}))
                    session.finish(assert_rc=False)
            out.append(Case(f"C01-invalid-{label}", "T2", "V01/J1/C01", overcap))
        else:
            def invalid(w: World, field: str = field, value: str = value) -> None:
                body = {"statement": "x", field: value}
                command = {"type": "request", "context": w.context("request", canonical(body)), **body}
                w.batch([command, w.request(statement="valid-after-invalid")])
                equal(w.state.operation, 1, "invalid command allocates nothing; successor survives")
            add(f"C01-invalid-{label}", invalid, "C00d/C01/C21")

    key_fields = {"spec_id": "spec", "artifact_sha256": sha(RAW), "statement_digest": "sd1:" + sha(b"statement")}
    for mask in range(1, 8):
        keys = {key: value for i, (key, value) in enumerate(key_fields.items()) if mask & (1 << i)}
        def coalesce(w: World, keys: dict[str, str] = keys) -> None:
            w.batch([w.miss(keys)])
            row = next(iter(w.state.rows.values()))["id"]
            original = copy.deepcopy(w.state.origins[(FOUNDER, row)])
            w.batch([w.miss(dict(reversed(list(keys.items()))))])
            equal(w.state.rows[(FOUNDER, row)]["count"], 2, "exact complete optional key tuple coalesces")
            equal(w.state.origins[(FOUNDER, row)], original, "coalesce keeps immutable origin")
            _close(w, row)
            w.batch([w.miss(keys)])
            equal(len(w.state.rows), 2, "closed miss is not reused")
            equal(w.state.rows[(FOUNDER, row)]["count"], 2, "closed historical count unchanged")
            w.validate_reads()
        add(f"C03-complete-key-mask-{mask}", coalesce, "C03/Q2/P07/P08")

    def key_presence(w: World) -> None:
        requests = [({"spec_id": "spec"}, "callerA"), ({"spec_id": "spec", "artifact_sha256": sha(RAW)}, "callerA"),
                    ({"artifact_sha256": sha(RAW)}, "callerA"), ({"spec_id": "spec"}, "callerB")]
        for keys, caller in requests:
            w.batch([w.miss(keys, caller=caller)])
        equal(len(w.state.rows), 4, "no caller/key-presence collapse")
        _create(w, artifact_sha256=sha(RAW))
        w.batch([w.miss({"artifact_sha256": sha(RAW)})])
        equal(len(w.state.rows), 6, "request origin never coalesces as miss")
        w.validate_reads()
    add("C03-key-presence-caller-request-origin", key_presence, "C03/Q2/Q3")

    def staged_miss(w: World) -> None:
        source = w.state.basis()
        commands = []
        for i in range(4):
            commands.append(w.miss({"spec_id": "spec"}, basis={**source, "decision_operation": i}))
        values = w.batch(commands)
        equal([p["result"]["row"]["payload"]["count"] for p in values], [1, 2, 3, 4], "same-batch results captured at each serial position")
        equal([p["result"]["answer"]["payload"]["id"] for p in values], [id128(i) for i in (2, 3, 4, 5)], "miss row allocated before answer; coalesce allocates answer only")
        equal(w.state.generation, 1, "one same-batch publication")
        w.validate_reads()
    add("C03-same-batch-coalesce-serial-basis-allocations", staged_miss, "C03/C11/C21/D06/P20c")

    def stale(w: World) -> None:
        command = w.miss({"spec_id": "spec"})
        command["basis"]["store_id"] = "f" * 32
        w.batch([command])
        command = w.miss({"spec_id": "spec"})
        command["expected_catalog_revision"] = 1
        w.batch([command])
        equal(w.state.operation, 0, "stale basis no audit/allocation")
    add("C03-stale-instance-catalog", stale, "C00d/C03/P20c")

    def cas(w: World) -> None:
        row = _create(w)
        good = w.update(row, action="decline", state="declined", reason="first")
        stale = w.update(row, action="decline", state="declined", reason="second")
        values = w.batch([good, stale])
        equal(values[1], {"error": error("revision_conflict")}, "CAS against preceding staged effect")
        equal(w.state.rows[(FOUNDER, row)]["reason"], "first", "rejected CAS no overwrite")
        w.validate_reads()
    add("C05-same-batch-CAS-race", cas, "C05/C21")

    def row_failures(w: World) -> None:
        row = _create(w, caller="callerA")
        equal(w.batch([w.update(row, action="claim", state="being_proved", caller="callerB")]),
              [{"error": error("missing_row")}], "A32 foreign-only id is absent in this caller scope")
        equal(w.batch([w.update(id128(999), action="claim", state="being_proved")]),
              [{"error": error("missing_row")}], "A32 global absence has the same scoped result")
        equal(w.batch([w.update(row, action="claim", state="queued", caller="callerA")]),
              [{"error": error("invalid")}], "existing owned row still rejects a true structural no-op")
        equal(w.state.change, 1, "foreign/missing/no-op updates preserve state")
        w.validate_reads()
    add("C05-caller-missing-structural-noop", row_failures, "C00d/C05/P08")

    def attempts(w: World) -> None:
        row = _create(w)
        first = _attempt(w, row, number=1, version=1, event=1)
        w.batch([w.update(row, action="claim", state="being_proved", attempt=first)])
        released = _attempt(w, row, number=1, version=2, event=2, state="released", ended_ms=10)
        w.batch([w.update(row, action="release", state="queued", attempt=released)])
        second = _attempt(w, row, number=2, version=1, event=3, claimed_ms=20, expires_ms=30)
        w.batch([w.update(row, action="claim", state="being_proved", attempt=second)])
        equal(w.state.rows[(FOUNDER, row)]["attempt_count"], 2, "versions do not increment distinct attempts")
        equal(w.state.rows[(FOUNDER, row)]["attempt_events"], 3, "all immutable facts retained")
        w.validate_reads()
        pin = w.pin()
        page = w.page(pin, "attempts", filter={"row": row, "revision": 4})
        equal([item["payload"] for item in page["items"]], [w.oracle.supplied(second), w.oracle.supplied(released)], "newest number first, latest version per number")
        old = w.page(pin, "attempts", filter={"row": row, "revision": 2})
        equal([item["payload"] for item in old["items"]], [w.oracle.supplied(first)], "historical row revision pins old attempt fact")
        w.session.send({"op": "release", "pin": pin}).ok()
    add("C05-attempt-immutable-version-ordinal-history", attempts, "P08/P09/C05/V12")

    for defect, change in (
        ("event-gap", {"event": 2}), ("number-gap", {"number": 2}), ("version-gap", {"version": 2}),
        ("wrong-row", {"row": id128(99)}), ("wrong-caller", {"caller_id": "other"}),
    ):
        def attempt_bad(w: World, change: dict[str, Any] = change) -> None:
            row = _create(w)
            payload = {"caller_id": FOUNDER, "row": row, "number": 1, "version": 1, "event": 1,
                       "state": "active", "claimed_ms": 0, "expires_ms": 10, **change}
            ref = w.stage_record("row-attempt", payload)
            before = summary(w.state)
            w.batch([w.update(row, action="claim", state="being_proved", attempt=ref)])
            equal(summary(w.state), before, "bad attempt no allocation/effect")
            w.validate_reads()
        add(f"C05-attempt-reject-{defect}", attempt_bad, "P09/C05/C00d")

    def resolve(w: World) -> None:
        w.batch([w.miss({"artifact_sha256": sha(RAW)})])
        row = next(iter(w.state.rows.values()))["id"]
        origin = copy.deepcopy(w.state.origins[(FOUNDER, row)])
        context = w.context("resolve", canonical({"statement": "independent challenge"}), route_captures={"id": row})
        command: dict[str, Any] = {"type": "row-update", "context": context, "row": row, "expected_revision": 1,
                                   "action": "resolve", "state": "queued"}
        audit = w.oracle.audit(command, "resolve", 200, "row_updated")
        audit_ref = w.stage_record("request-record", audit)
        command["resolved"] = {"statement": "independent challenge", "request": audit_ref}
        w.batch([command])
        equal(w.state.origins[(FOUNDER, row)], origin, "resolution never replaces origin")
        changed = w.update(row, action="resolve", state="queued", resolved={"statement": "changed", "request": audit_ref})
        w.batch([changed])
        w.validate_reads()
    add("C05-resolve-once-origin-stable", resolve, "P07/P08/C05")

    def provision(w: World) -> None:
        source = w.stage_blob(b"independently supplied synthetic source\n")
        challenge = w.stage_blob(b"synthetic owner-format challenge\x00\xff")
        p = {"caller_id": FOUNDER, "format": "synthetic.challenge.v1", "version": 1,
             "challenge": challenge, "expected_source": source, "snapshot_sha256": source["sha256"],
             "provenance": "founder_provisioned", "provisioned_ms": 0}
        descriptor = w.stage_record("challenge", p)
        w.batch([{"type": "provision", "caller_id": FOUNDER, "record": descriptor}])
        before = summary(w.state)
        w.batch([{"type": "provision", "caller_id": FOUNDER, "record": descriptor}])
        equal(summary(w.state), before, "authoritative exact descriptor provision is a no-op")
        pin = w.pin()
        equal(w.object(pin, descriptor), canonical(envelope("challenge", p)), "selected descriptor bytes")
        equal(w.object(pin, challenge), b"synthetic owner-format challenge\x00\xff", "raw operational challenge bytes")
        w.session.send({"op": "release", "pin": pin}).ok()
    add("C09-provision-orphan-selection-exact-noop", provision, "C09/P14/P03b")

    failures = [("check", 404, "unknown_entry"), ("check", 409, "no_checker"), ("check", 409, "unknown_entry")]
    failures += [(route, status, result) for route in ("claim", "release", "decline", "resolve")
                 for status, result in ((404, "unknown_row"), (409, "bad_transition"))]
    for route, status, outcome in failures:
        def retained_failure(w: World, route: str = route, status: int = status, outcome: str = outcome) -> None:
            context = w.context(route, RAW if route == "check" else b"{}", route_captures={"id": "missing"})
            command = {"type": "semantic-failure", "context": context, "route": route, "status": status,
                       "outcome": outcome, "basis": w.state.basis()}
            w.batch([command])
            equal((w.state.operation, w.state.request, w.state.answer, w.state.change, w.state.catalog), (1, 1, 0, 0, 0), "audit-only exact allocation")
            w.validate_reads()
        add(f"C08-retained-{route}-{status}-{outcome}", retained_failure, "C00b/C08/P11")

    def owner(w: World) -> None:
        result = w.batch([w.miss({"spec_id": "spec"})])
        equal(result, [{"error": error("owner_rejected")}], "explicit owner seam false")
        stale = w.miss({"spec_id": "spec"})
        stale["basis"]["store_id"] = "f" * 32
        equal(w.batch([stale]), [{"error": error("stale_basis")}], "basis guard precedes owner")
        equal(w.state.operation, 0, "owner failure no audit")
    add("C00-owner-rejected-basis-precedence", owner, "C00d/V02a", configure(allow=False))

    entropy_cases = [
        ("first-error", [{"error": "entropy_unavailable"}, {"bytes": id128(44)}], "entropy_unavailable"),
        ("empty-tape", [], "entropy_unavailable"),
        ("eight-collisions", [{"bytes": id128(1)}] * 9 + [{"bytes": id128(99)}], "collision_exhausted"),
        ("collision-then-entropy-error", [{"bytes": id128(1)}, {"bytes": id128(1)}, {"error": "entropy_unavailable"}, {"bytes": id128(99)}], "entropy_unavailable"),
    ]
    for label, tape, expected_tag in entropy_cases:
        def entropy_failure(w: World, label: str = label, expected_tag: str = expected_tag) -> None:
            if label in ("eight-collisions", "collision-then-entropy-error"):
                _create(w)
            before = summary(w.state)
            equal(w.batch([w.request(statement="fails")]), [{"error": error(expected_tag)}], "entropy/collision failure")
            equal(summary(w.state), before, "allocation failure no semantic state")
            if label != "empty-tape":
                values = w.batch([w.request(statement="after-failure")])
                check("result" in values[0], "unused entropy suffix remains available")
            w.validate_reads()
        add(f"D06-{label}", entropy_failure, "D06/C11", configure(ids=tape))

    def failed_miss_alloc(w: World) -> None:
        equal(w.batch([w.miss({"spec_id": "spec"})]), [{"error": error("entropy_unavailable")}], "answer allocation fails after row candidate")
        equal(summary(w.state), summary(State()), "row candidate not retained on answer entropy failure")
        row = _create(w)
        equal(row, id128(1), "uncommitted failed row candidate not permanently allocated")
        w.validate_reads()
    add("D06-miss-row-then-answer-failure-atomic", failed_miss_alloc, "D06/C03/C11",
        configure(ids=[{"bytes": id128(1)}, {"error": "entropy_unavailable"}, {"bytes": id128(1)}]))

    def collision_success(w: World) -> None:
        _create(w)
        result = w.batch([w.miss({"spec_id": "spec"})])[0]["result"]
        equal(result["row"]["payload"]["id"], id128(2), "row resamples committed collision")
        equal(result["answer"]["payload"]["id"], id128(3), "answer resamples staged row collision")
        _create(w)
        equal(w.oracle.position, 6, "only needed candidates consumed")
        w.validate_reads()
    add("D06-shared-committed-staged-namespace", collision_success, "D06/C03",
        configure(ids=[{"bytes": id128(i)} for i in (1, 1, 2, 2, 3, 4)]))

    def generated(w: World) -> None:
        rng = random.Random(0xF4C001)
        for step in range(80):
            option = rng.randrange(6)
            if option <= 1:
                key = f"key{rng.randrange(6)}"
                command = w.request(statement=f"statement{rng.randrange(5)}", idempotency_key=key)
            elif option <= 3:
                command = w.miss({"spec_id": f"spec{rng.randrange(4)}"}, caller=rng.choice([FOUNDER, "other"]))
            elif w.state.rows:
                (caller, row), p = rng.choice(list(w.state.rows.items()))
                if p["state"] in ("queued", "being_proved"):
                    command = w.update(row, action="decline", state="declined", caller=caller, reason=f"reason{step}")
                else:
                    command = {"type": "noop", "caller_id": caller}
            else:
                command = {"type": "noop", "caller_id": FOUNDER}
            w.batch([command])
        w.validate_reads()
    add("C-generated-short-history-seed-f4c001-n80", generated, "C01/C03/C05/C10/C11/Q1/Q2")

    def counter(h: Harness, old: int, amount: int) -> None:
        with h.session() as s:
            reply = s.send({"op": "counter", "old": old, "amount": amount})
            if old + amount <= MAX:
                equal(reply.ok(), {"value": old + amount}, "checked sum")
            else:
                reply.err("overflow", field="counter")
    for old, amount in ((0, 0), (0, 1), (1, 0), (MAX - 1, 1), (MAX, 0), (MAX, 1), (MAX - 1, 2), (0, MAX), (MAX, MAX)):
        out.append(Case(f"C11-counter-{old}-{amount}", "T2", "C11/C11b/V10", lambda h, o=old, a=amount: counter(h, o, a)))
    return out


def oracle_controls() -> None:
    from TestsU4.oracle import configure
    oracle = SerialOracle(ids=configure()["entropy"]["ids"])
    content = {"caller_id": FOUNDER, "route": "request", "body_mode": "json", "captures": {}, "query": {}, "body": {}}
    content_ref = {"kind": "request-content", "sha256": sha(b"content"), "bytes": 7}
    oracle.objects[("request-content", content_ref["sha256"])] = content
    actor = {"caller_id": FOUNDER, "principal": "p", "credential_id": "c", "scope": {}, "policy": {}}
    command = {"type": "request", "context": {"actor": actor, "received_ms": 0, "content": content_ref},
               "statement": "x", "idempotency_key": "key"}
    expected, counters = oracle.batch([command, command, {**command, "statement": "different"}])
    equal([e.tag or (e.failure or {})["tag"] for e in expected], ["created", "replay", "idempotency_mismatch"], "independent serial control")
    equal((counters["generation"], counters["last_operation"], counters["last_request"], counters["last_change_seq"]), (1, 2, 2, 1), "serial counters control")
    before = copy.deepcopy(oracle.state)
    oracle.batch([{"type": "noop", "caller_id": FOUNDER}])
    equal(oracle.state, before, "noop relation identity")
