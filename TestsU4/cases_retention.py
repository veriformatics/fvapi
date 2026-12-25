"""E-A43 frozen nonzero retained R=max(completion, one-ticket drain), plus exact release."""

from __future__ import annotations

import copy
from typing import Any

from TestsU4.cases_diagnostic import profile
from TestsU4.cases_domains import resolved_miss
from TestsU4.cases_resources import batch_header, entropy_counts, selected, unchanged
from TestsU4.model import SerialOracle, World, summary
from TestsU4.oracle import FOUNDER, MAX, blob, canonical, id128, reference
from TestsU4.transport import Case, Harness, SetupError, check, equal

NOOP = {"type": "noop", "caller_id": FOUNDER}
TICKET = id128(694001)


def retained_headers(outcome: dict[str, Any], snapshot: dict[str, Any]) -> tuple[int, dict[str, Any], dict[str, Any]]:
    completion = {"op": "completion", "decision": "ok", "result": {"ticket": TICKET, "result": outcome}, "blobs": []}
    drain = {"op": "drain", "decision": "ok", "result": {"settled": [{"ticket": TICKET, "result": outcome}], "snapshot": snapshot}, "blobs": []}
    return max(len(canonical(completion)), len(canonical(drain))), completion, drain


def setup(w: World) -> dict[str, Any]:
    row, _ = resolved_miss(w, statement="\n" * 65535 + '"')
    return row


def plan(w: World, row: dict[str, Any], amount: int) -> tuple[list[dict[str, Any]], list[dict[str, Any]], dict[str, Any]]:
    growth = [w.request(statement="retention growth", idempotency_key="retention-growth") for _ in range(10)]
    _, grown = batch_header(w.oracle, growth)
    commands = [w.update(row["payload"]["id"], action="claim" if index % 2 == 0 else "release",
                         state="being_proved" if index % 2 == 0 else "queued", expected_revision=row["payload"]["revision"] + index)
                for index in range(amount)]
    grown.objects.update(copy.deepcopy(w.oracle.objects))
    header, _ = batch_header(grown, commands)
    return growth, commands, header


def seed_fits(h: Harness, backend: str, budget: int) -> bool:
    with h.session(backend) as session:
        w = World(session, configuration=profile(reply_bytes=budget, tail_operations=MAX))
        setup(w)
        _, _, drain = retained_headers({"result": {"tag": "noop"}}, summary(w.state))
        reply = session.send({"op": "enqueue", "ticket": TICKET, "command": NOOP})
        accepted = reply.header["decision"] == "pending"
        if accepted:
            equal(session.send({"op": "drain"}).header, drain, "queued seed settles at its independent original snapshot")
            session.send({"op": "release-completion", "ticket": TICKET}).ok()
        else:
            reply.err("busy", resource="driver_reply")
        w.close()
    return accepted


def padded(w: World, commands: list[dict[str, Any]], target: int) -> tuple[list[dict[str, Any]], dict[str, Any], SerialOracle]:
    length = 1
    for _ in range(4):
        check(1 <= length <= 4096, "published reason domain can tune the direct release probe")
        final = w.update(commands[-1]["row"], action="decline", state="declined", reason="x" * length,
                         expected_revision=commands[-1]["expected_revision"])
        candidate = [*commands[:-1], final]
        header, trial = batch_header(w.oracle, candidate)
        cost = len(canonical(header))
        if cost == target:
            return candidate, header, trial
        length += target - cost
    raise SetupError("retained_release_header_not_constructible: no exact published-domain padding in four corrections")


def nonzero_retention(h: Harness, backend: str) -> None:
    chosen = None
    with h.session(backend) as control:
        w = World(control, configuration=profile(reply_bytes=MAX, tail_operations=MAX))
        row = setup(w)
        snapshot = summary(w.state)
        retained, completion, drain = retained_headers({"result": {"tag": "noop"}}, snapshot)
        completion_only = len(canonical(completion))
        check(retained > completion_only, "one-ticket drain wrapper is strictly larger than completion-only charge")
        for amount in (8, 16, 32, 64, 96, 120):
            _, _, header = plan(w, row, amount)
            cost = len(canonical(header))
            if retained + cost + 1 > 16777216:
                break
            # This probes the documented queued ceiling; it is not an asserted coefficient.
            if seed_fits(h, backend, completion_only + cost):
                chosen = amount, cost, retained, completion_only, completion, drain
                break
        w.close()
    if chosen is None:
        raise SetupError("retained_seed_ceiling_not_qualified: no framed large direct header admits the original queue reservation")
    amount, cost, retained, completion_only, completion, drain = chosen
    for label, budget in (("at", retained + cost), ("below", retained + cost - 1), ("completion-only", completion_only + cost)):
        with h.session(backend) as session:
            w = World(session, configuration=profile(reply_bytes=budget, tail_operations=MAX))
            row = setup(w)
            old_snapshot = summary(w.state)
            actual_r, actual_c, actual_d = retained_headers({"result": {"tag": "noop"}}, old_snapshot)
            equal((actual_r, actual_c, actual_d), (retained, completion, drain), "same independent O/S and exact alternative wrappers")
            growth, commands, expected = plan(w, row, amount)
            equal(len(canonical(expected)), cost, "large direct header H is independently fixed before settlement")
            equal(session.send({"op": "enqueue", "ticket": TICKET, "command": NOOP}).header,
                  {"op": "enqueue", "decision": "pending", "ticket": TICKET, "blobs": []}, "both exact boundary profiles admit the original queued reservation")
            equal(session.send({"op": "drain"}).header, drain, "settlement freezes R at this drain's final installed summary")
            for _ in range(3):
                equal(session.send({"op": "completion", "ticket": TICKET}).header, completion, "completion reads neither alter O nor allocate another retained charge")
            w.batch(growth)
            repriced, _, _ = retained_headers({"result": {"tag": "noop"}}, summary(w.state))
            check(repriced > retained, "later state growth crosses decimal widths and would expose erroneous repricing")
            for _ in range(3):
                equal(session.send({"op": "completion", "ticket": TICKET}).header, completion, "later state growth preserves the same terminal O and frozen old R")
            before, entropy = selected(w), entropy_counts(w)
            reply = session.send({"op": "batch", "commands": commands})
            if label == "at":
                equal(reply.header, expected, "direct normal header fits at frozen R+H after live state growth")
                session.send({"op": "release-completion", "ticket": TICKET}).ok()
                session.send({"op": "completion", "ticket": TICKET}).err("invalid")
            else:
                reply.err("busy", resource="driver_reply")
                unchanged(w, before, entropy)
                check(budget >= completion_only + cost, "completion-only implementation would wrongly admit this refused boundary")
                equal(session.send({"op": "completion", "ticket": TICKET}).header, completion, "full mutation arena still permits stable completion readout")
                session.send({"op": "release-completion", "ticket": TICKET}).ok()
                session.send({"op": "completion", "ticket": TICKET}).err("invalid")
                over_commands, over_header, _ = padded(w, commands, budget + 1)
                equal(len(canonical(over_header)), budget + 1, "post-release over-budget probe costs exactly B+1")
                session.send({"op": "batch", "commands": over_commands}).err("busy", resource="driver_reply")
                unchanged(w, before, entropy)
                exact_commands, exact_header, _ = padded(w, commands, budget)
                equal(len(canonical(exact_header)), budget, "post-release exact probe costs exactly the entire arena")
                equal(session.send({"op": "batch", "commands": exact_commands}).header, exact_header, "release removes exactly R, neither leaking nor granting extra capacity")
            w.close()


def cases() -> list[Case]:
    return [Case(f"A43-retained-max-frozen-exact-release-{backend}", "T3", "E-A43/E-A14b/E-A20", lambda h, b=backend: nonzero_retention(h, b), slow=True)
            for backend in ("pure", "model")]


def oracle_controls() -> None:
    snapshot = {"store_id": id128(0), "generation": 1, "last_operation": 9, "last_request": 9,
                "last_answer": 0, "last_change_seq": 1, "catalog_revision": 0}
    for outcome in ({"result": {"tag": "noop"}}, {"error": {"tag": "entropy_unavailable"}}, {"error": {"tag": "stopped", "status": "indeterminate"}}):
        retained, completion, drain = retained_headers(outcome, snapshot)
        equal(retained, max(len(canonical(completion)), len(canonical(drain))), "E-A43 charges the larger alternative once, never their sum")
        check(retained > len(canonical(completion)), "completion-only charge misses the settlement snapshot wrapper")
        newer = {**snapshot, "last_operation": 10, "last_request": 10}
        grown, _, _ = retained_headers(outcome, newer)
        check(grown > retained, "snapshot-width growth makes a repricing bug observable")
    oracle = SerialOracle(ids=[{"bytes": id128(1)}, {"bytes": id128(2)}])
    empty = blob(b"")
    actor = {"caller_id": FOUNDER, "principal": "principal", "credential_id": "credential", "scope": empty, "policy": empty}
    def context(route: str) -> dict[str, Any]:
        content = {"caller_id": FOUNDER, "route": route, "body_mode": "json", "captures": empty, "query": empty, "body": empty}
        ref = reference("request-content", content)
        oracle.objects[("request-content", ref["sha256"])] = content
        return {"actor": actor, "received_ms": 0, "content": ref}
    first = oracle.batch([{"type": "lookup-miss", "context": context("lookup"), "keys": {"spec_id": "retention"},
                           "basis": oracle.state.basis(), "expected_catalog_revision": 0}])[0][0].row
    assert first is not None
    resolve = {"type": "row-update", "context": context("resolve"), "row": first["id"], "expected_revision": 1,
               "action": "resolve", "state": "queued"}
    resolve["resolved"] = {"statement": "\n" * 65535 + '"', "request": reference("request-record", oracle.audit(resolve, "resolve", 200, "row_updated"))}
    oracle.batch([resolve])
    update = {"type": "row-update", "context": context("claim"), "row": first["id"], "expected_revision": 2,
              "action": "claim", "state": "being_proved"}
    before = copy.deepcopy(oracle.state)
    header, trial = batch_header(oracle, [update])
    equal(header["result"]["results"][0]["result"]["tag"], "updated", "exact header builder covers ordinary C05 results")
    equal(header["result"]["effects"][0]["row"], header["result"]["results"][0]["result"]["row"]["record"], "row-update effect binds the canonical serial row snapshot")
    check(len(canonical(header)) > 131072, "large retained challenge makes the direct normal header genuinely large")
    equal(oracle.state, before, "large direct-header preview does not mutate the source state")
    equal(trial.state.rows[(FOUNDER, first["id"])]["revision"], 3, "new updated-header branch keeps exact serial revision")
