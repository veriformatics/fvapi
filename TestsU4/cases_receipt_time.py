"""E-A44: receipt labels are audit metadata; only a new row needs its time guard."""

from __future__ import annotations

import copy
import random
from typing import Any

from TestsU4.cases_domains import rejected
from TestsU4.cases_resources import entropy_counts
from TestsU4.image import Image
from TestsU4.model import Expected, SerialOracle, World, summary
from TestsU4.oracle import FOUNDER, MAX, canonical, configure, error, id128
from TestsU4.transport import Case, Harness, check, equal, frame


class ReceiptClockOracle(SerialOracle):
    def __init__(self, source: SerialOracle, now: int):
        self.__dict__.update(copy.deepcopy(source.__dict__))
        self.now = now

    def decide(self, command: dict[str, Any], *, batch_generation: int) -> Expected:
        if command["type"] != "request":
            return super().decide(command, batch_generation=batch_generation)
        context = command["context"]
        if self.supplied(context["content"]) is None:
            return super().decide(command, batch_generation=batch_generation)
        caller = context["actor"]["caller_id"]
        binding = self.state.idempotency.get((caller, command["idempotency_key"])) if "idempotency_key" in command else None
        if binding is None and context["received_ms"] > self.now:
            return Expected(failure=error("invalid"))
        result = super().decide(command, batch_generation=batch_generation)
        if result.tag == "created":
            assert result.row is not None
            # P07 origin.created_ms retains received; the actual P08 constructor uses Facts.now.
            result.row["updated_ms"] = self.now
            self.state.rows[(caller, result.row["id"])] = copy.deepcopy(result.row)
            self.state.changes[-1] = copy.deepcopy(result.row)
        return result


def timed_world(session: Any, now: int = 7) -> World:
    world = World(session, configuration=configure(clock_ms=now))
    world.oracle = ReceiptClockOracle(world.oracle, now)
    return world


def wall(world: World, now: int, monotonic: int = 1) -> None:
    result = world.session.send({"op": "clock", "clock_ms": now, "monotonic_ms": monotonic}).ok()
    equal((result["clock_ms"], result["monotonic_ms"]), (now, monotonic), "wall time may regress without changing receipt labels")
    assert isinstance(world.oracle, ReceiptClockOracle)
    world.oracle.now = now
    world.clock = now


def replay(h: Harness, backend: str, now: int, received: int) -> None:
    with h.session(backend) as session:
        w = timed_world(session)
        original = w.batch([w.request(statement="exact source\r\nλ", note="", artifact_sha256="a" * 64, idempotency_key="time")])[0]["result"]["row"]
        before = summary(w.state)
        wall(w, now)
        command = w.request(statement="exact source\r\nλ", note="", artifact_sha256="a" * 64, idempotency_key="time", credential="replacement")
        command["context"]["received_ms"] = received
        entropy = entropy_counts(w)
        result = w.batch([command])[0]["result"]
        equal(result, {"tag": "replay", "row": original}, "every N receipt label replays the exact serial row under clock regression")
        equal(w.actual_audits[-1]["payload"]["received_ms"], received, "fresh audit retains this supplied time verbatim")
        equal((w.state.operation, w.state.request, w.state.answer, w.state.change, w.state.catalog),
              (before["last_operation"] + 1, before["last_request"] + 1, 0, 1, 0), "replay adds only one operation/audit")
        if backend == "pure":
            equal(entropy_counts(w), entropy, "pure replay has no native allocator attempts")
        successor = w.batch([w.request(statement="next unused semantic id")])[0]["result"]["row"]
        equal(successor["payload"]["id"], id128(2), "receipt replay consumes no semantic id despite its real audit publication")
        w.validate_reads()
        selected = Image.from_export(session.send({"op": "export"})).validate()
        equal(selected["effects"], w.effect_records, "audit-only replay has an independent complete authority trace")
        w.close()


def new_row(h: Harness, backend: str, now: int, received: int, keyed: bool) -> None:
    with h.session(backend) as session:
        w = timed_world(session, now)
        optionals: dict[str, Any] = {"idempotency_key": "new"} if keyed else {}
        command = w.request(statement="new-row actual constructor", **optionals)
        command["context"]["received_ms"] = received
        if received > now:
            before = summary(w.state)
            entropy = entropy_counts(w)
            equal(w.batch([command]), [{"error": error("invalid")}], "new-row inequality rejects before allocation, not on replay")
            equal(summary(w.state), before, "invalid new-row time publishes nothing")
            equal(entropy_counts(w), entropy, "invalid new-row time consumes no purpose event")
            command["context"]["received_ms"] = now
        row = w.batch([command])[0]["result"]["row"]
        origin = w.state.origins[(FOUNDER, row["payload"]["id"])]
        equal((origin["created_ms"], row["payload"]["updated_ms"]), (command["context"]["received_ms"], now),
              "origin uses exact received time; row uses actual current Facts.now")
        equal(row["payload"]["id"], id128(1), "refused construction leaves the first generated id unused")
        w.validate_reads()
        w.close()


def mismatch(h: Harness, backend: str, difference: str) -> None:
    with h.session(backend) as session:
        w = timed_world(session)
        fields: dict[str, Any] = {"statement": "original\r\nλ", "idempotency_key": "same"}
        if difference == "note-removed":
            fields["note"] = ""
        if difference == "artifact-changed":
            fields["artifact_sha256"] = "a" * 64
        original = w.batch([w.request(**fields)])[0]["result"]["row"]
        wall(w, 0)
        changed = copy.deepcopy(fields)
        if difference == "statement":
            changed["statement"] += " "
        elif difference == "note-added":
            changed["note"] = ""
        elif difference == "note-removed":
            del changed["note"]
        else:
            changed["artifact_sha256"] = "b" * 64
        command = w.request(**changed)
        command["context"]["received_ms"] = MAX
        entropy = entropy_counts(w)
        rejected(w, command, "idempotency_mismatch")
        equal(entropy_counts(w), entropy, "future metadata never masks mismatch or consumes entropy")
        replay_command = w.request(**fields)
        replay_command["context"]["received_ms"] = MAX
        results = w.batch([command, replay_command, w.request(statement="unrelated successor")])
        equal(results[0], {"error": error("idempotency_mismatch")}, "mismatch remains local inside the real batch")
        equal(results[1], {"result": {"tag": "replay", "row": original}}, "same binding survives the failed mismatched replay")
        equal(results[2]["result"]["row"]["payload"]["id"], id128(2), "failure/replay leave the next id for the successor")
        w.validate_reads()
        w.close()


def closed_replay(h: Harness, backend: str) -> None:
    with h.session(backend) as session:
        w = timed_world(session)
        row = w.batch([w.request(statement="closed original", idempotency_key="closed")])[0]["result"]["row"]["payload"]
        closed = w.batch([w.update(row["id"], action="decline", state="declined", reason="finished")])[0]["result"]["row"]
        wall(w, 0)
        command = w.request(statement="closed original", idempotency_key="closed")
        command["context"]["received_ms"] = MAX
        equal(w.batch([command])[0], {"result": {"tag": "replay", "row": closed}}, "regression replays the original row's current closed serial snapshot")
        equal((w.state.change, len(w.state.rows)), (2, 1), "closed replay neither reopens nor creates a row/change")
        w.validate_reads()
        w.close()


def metadata(h: Harness, defect: str) -> None:
    with h.session() as session:
        w = timed_world(session)
        w.batch([w.request(statement="metadata original", idempotency_key="metadata")])
        wall(w, 0)
        command = w.request(statement="metadata original", idempotency_key="metadata")
        command["context"]["received_ms"] = MAX
        if defect == "caller":
            payload = copy.deepcopy(w.oracle.supplied(command["context"]["content"]))
            payload["caller_id"] = "other"
            command["context"]["content"] = w.stage_record("request-content", payload)
            rejected(w, command, "caller_reference")
            w.close()
        elif defect == "principal":
            command["context"]["actor"]["principal"] = ""
            rejected(w, command, "invalid")
            w.close()
        else:
            if defect == "missing-time":
                del command["context"]["received_ms"]
            elif defect == "boolean-time":
                command["context"]["received_ms"] = True
            elif defect == "null-time":
                command["context"]["received_ms"] = None
            else:
                command["context"]["extra"] = 0
            session.misuse(frame({"op": "batch", "commands": [command]}))
            session.finish(assert_rc=False)


def generated(h: Harness, backend: str) -> None:
    rng = random.Random(0xA44001)
    with h.session(backend) as session:
        w = timed_world(session, 0)
        original = w.batch([w.request(statement="generated exact intent", idempotency_key="property")])[0]["result"]["row"]
        for step in range(32):
            now = [0, 1, MAX - 1, MAX][step] if step < 4 else rng.randrange(MAX + 1)
            received = [MAX, MAX - 1, 1, 0][step] if step < 4 else rng.randrange(MAX + 1)
            wall(w, now, step + 1)
            w.scope = w.stage_blob(f"received scope {step}".encode())
            w.policy = w.stage_blob(f"received policy {step}".encode())
            command = w.request(statement="generated exact intent", idempotency_key="property", credential=f"credential{step}")
            command["context"]["received_ms"] = received
            equal(w.batch([command])[0], {"result": {"tag": "replay", "row": original}}, "generated receipt metadata is not an intent component")
            audit = w.actual_audits[-1]["payload"]
            equal((audit["received_ms"], audit["scope"], audit["policy"], audit["credential_id"]),
                  (received, w.scope, w.policy, f"credential{step}"), "every generated audit preserves its exact received context")
        equal((w.state.operation, w.state.request, w.state.change, w.oracle.position), (33, 33, 1, 1), "all generated replays share one original row/id")
        w.validate_reads()
        w.close()


def cases() -> list[Case]:
    out = []
    for backend in ("pure", "model"):
        for now in (0, 7, MAX):
            for received in (0, 6, 7, 8, MAX - 1, MAX):
                out.append(Case(f"A44-replay-{backend}-now-{now}-received-{received}", "T2", "E-A44/C01/P11/V11-clock",
                                lambda h, b=backend, n=now, r=received: replay(h, b, n, r)))
        for now, received in ((0, 0), (1, 0), (1, 1), (MAX, 1), (MAX, MAX - 1), (MAX, MAX), (0, 1), (0, MAX), (MAX - 1, MAX)):
            for keyed in (False, True):
                out.append(Case(f"A44-new-{backend}-now-{now}-received-{received}-key-{str(keyed).lower()}", "T2", "E-A44/P07/P08/C01/C11",
                                lambda h, b=backend, n=now, r=received, k=keyed: new_row(h, b, n, r, k)))
        for difference in ("statement", "note-added", "note-removed", "artifact-changed"):
            out.append(Case(f"A44-future-mismatch-{backend}-{difference}", "T2", "E-A44/C00d/C01/C21",
                            lambda h, b=backend, d=difference: mismatch(h, b, d)))
        out.append(Case(f"A44-closed-row-clock-regression-{backend}", "T2", "E-A44/C01/Q1", lambda h, b=backend: closed_replay(h, b)))
        out.append(Case(f"A44-generated-receipt-context-{backend}-seed-a44001-n32", "T2", "E-A44/P00e/P11/C01", lambda h, b=backend: generated(h, b)))
    for defect in ("caller", "principal", "missing-time", "boolean-time", "null-time", "extra-context"):
        out.append(Case(f"A44-receipt-metadata-{defect}", "T5" if defect not in {"caller", "principal"} else "T2", "E-A44/V04a/V09/C00d",
                        lambda h, d=defect: metadata(h, d)))
    return out


def oracle_controls() -> None:
    from TestsU4.model import captures
    from TestsU4.oracle import blob, reference

    empty = blob(b"")
    base = SerialOracle(ids=[{"bytes": id128(1)}, {"bytes": id128(2)}])
    content = {"caller_id": FOUNDER, "route": "request", "body_mode": "json", "captures": blob(captures()), "query": empty, "body": empty}
    ref = reference("request-content", content)
    base.objects[("request-content", ref["sha256"])] = content
    actor = {"caller_id": FOUNDER, "principal": "p", "credential_id": "c", "scope": empty, "policy": empty}
    for now in (0, 1, MAX - 1, MAX):
        for received in (0, 1, MAX - 1, MAX):
            oracle = ReceiptClockOracle(base, now)
            command = {"type": "request", "context": {"actor": actor, "received_ms": received, "content": ref}, "statement": "s", "idempotency_key": "k"}
            result = oracle.batch([command])[0][0]
            if received > now:
                equal(result.failure, error("invalid"), "reference new-row time inequality")
                equal((oracle.position, oracle.state.operation), (0, 0), "time failure has no entropy/state")
                command["context"]["received_ms"] = now
                result = oracle.batch([command])[0][0]
            assert result.row is not None
            equal((oracle.state.origins[(FOUNDER, id128(1))]["created_ms"], result.row["updated_ms"]),
                  (command["context"]["received_ms"], now), "reference actual constructor fields")
            original = copy.deepcopy(result.row)
            for label in (0, 1, MAX - 1, MAX):
                oracle.now = 0
                command["context"]["received_ms"] = label
                replayed = oracle.batch([command])[0][0]
                equal((replayed.tag, replayed.payload), ("replay", original), "reference replay universally independent of time ordering")
                assert replayed.audit is not None
                equal(replayed.audit["received_ms"], label, "reference exact audit time")
                changed = {**command, "statement": "s "}
                before = copy.deepcopy(oracle.state)
                rejected_result = oracle.batch([changed])[0][0]
                equal(rejected_result.failure, error("idempotency_mismatch"), "reference mismatch before time/entropy")
                equal(oracle.state, before, "reference mismatch has no effects")
            equal(oracle.position, 1, "reference replay labels consume no ids")
    check(canonical({"received_ms": MAX}), "MAX remains an admitted receipt scalar")
