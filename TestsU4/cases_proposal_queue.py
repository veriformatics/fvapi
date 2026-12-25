"""E-A62/E-A63: proposal summaries and observable enqueue refusal order."""

from __future__ import annotations

import copy
from typing import Any

from TestsU4.cases_diagnostic import NOOP, profile
from TestsU4.cases_queue import one_ticket
from TestsU4.cases_resources import entropy_counts, selected, unchanged
from TestsU4.cases_retention import retained_headers
from TestsU4.cases_source_envelope import LIMIT, absence, command, descriptor, settle
from TestsU4.command_plan import batch_plan
from TestsU4.issue_fixture import FixtureWorld
from TestsU4.model import SerialOracle, State, World, summary
from TestsU4.oracle import FOUNDER, MAX, blob, canonical, error, id128, reference
from TestsU4.transport import Case, Harness, SetupError, check, equal, frame

T, U, V = (id128(i) for i in (63003, 63001, 63002))
STORE = id128(62)


def projection(oracle: SerialOracle, cmd: dict[str, Any]) -> dict[str, Any]:
    if cmd["type"] == "semantic-failure":
        # C08 is a successful Store decision. Its sole effect is the completed audit.
        audit = reference("request-record", oracle.audit(cmd, "check", 404, "unknown_entry"))
        snapshot = summary(oracle.state)
        for key in ("generation", "last_operation", "last_request"):
            snapshot[key] += 1
        effects = [{"caller_id": FOUNDER, "command": "semantic-failure", "request": audit,
                    "generation": snapshot["generation"], "operation": snapshot["last_operation"]}]
        outcome = {"result": {"tag": "recorded_failure", "status": 404, "outcome": "unknown_entry", "audit": audit}}
    else:
        plan, _ = batch_plan(oracle, [cmd])
        snapshot, effects, outcome = plan["snapshot"], plan["effects"], plan["results"][0]
    return {"op": "apply", "decision": "ok", "blobs": [],
            "result": {"snapshot": snapshot, "effects": effects, "outcome": outcome}}


def challenge(w: World | FixtureWorld, index: int) -> dict[str, Any]:
    source = w.stage_blob(f"independent source {index}".encode())
    p = descriptor(source, source)
    w.stage_record("challenge", p)
    return command(p)


def proposed(h: Harness, variant: str) -> None:
    with h.session("pure") as s:
        w = World(s, configuration=profile(), store_id=STORE)
        original = challenge(w, 1)
        w.batch([original, w.request(statement="exact", idempotency_key="key")])
        w.batch([w.miss({"spec_id": "absent"})])
        if variant == "recorded-failure":
            cmd = {"type": "semantic-failure", "route": "check", "status": 404, "outcome": "unknown_entry",
                   "basis": w.state.basis(), "context": w.context("check", b"\x00\xff", route_captures={"id": "missing"})}
        elif variant in {"rejected", "replay"}:
            cmd = w.request(statement="exact" if variant == "replay" else "changed", idempotency_key="key",
                            credential="next-credential")
        else:
            cmd = original if variant == "existing" else NOOP
        expected = projection(w.oracle, cmd)
        result = expected["result"]
        base = summary(w.state)
        if variant in {"replay", "recorded-failure"}:
            equal(len(result["effects"]), 1, "one audit-only operation")
            effect = result["effects"][0]
            equal(result["snapshot"], {**base, "generation": 3, "last_operation": 4, "last_request": 3},
                  "only the proposed generation, operation and request advance")
            equal((effect["generation"], effect["operation"]), (3, 4), "proposed group identity is not the base")
        else:
            equal((result["snapshot"], result["effects"]), (base, []), "no effect means the complete exact base")
            if variant == "rejected":
                equal(result["outcome"], {"error": error("idempotency_mismatch")}, "command-local rejection")
        old = w.pin()
        before, entropy = selected(w), entropy_counts(w)
        for _ in range(2):
            equal(s.send({"op": "apply", "command": cmd}).header, expected, "one complete inert V11 proposal")
        unchanged(w, before, entropy)
        fresh = w.pin()
        for pin in (old, fresh):
            equal(w.page(pin, "requests")["items"], w.actual_audits, "neither pin exposes an uninstalled audit")
            for effect in result["effects"]:
                s.send({"op": "read-object", "pin": pin, "reference": effect["request"]}).err("caller_reference")
            s.send({"op": "release", "pin": pin}).ok()
        equal(w.batch([cmd])[0], result["outcome"], "the real batch can still decide the same command")
        equal(summary(w.state), result["snapshot"], "only the batch installs the proposal")
        w.validate_reads()
        w.close()


def boundary_fixture(w: World | FixtureWorld) -> tuple[dict[str, Any], dict[str, Any]]:
    for index in range(9):
        w.batch([challenge(w, index)])
    equal((w.state.generation, w.state.operation), (9, 9), "nine real nonempty groups")
    return w.request(statement="x" * 1200), w.request(statement="x")


def widths(oracle: SerialOracle, long: dict[str, Any], short: dict[str, Any]) -> int:
    normal = projection(oracle, long)
    snapshot = normal["result"]["snapshot"]
    effect = normal["result"]["effects"][0]
    equal((snapshot["generation"], effect["generation"], snapshot["last_operation"], effect["operation"]),
          (10, 10, 10, 10), "C12 and all counters cross the decimal boundary together")
    cost = len(canonical(normal))
    hybrid = copy.deepcopy(normal)
    hybrid["result"]["snapshot"]["generation"] = 9
    equal(len(canonical(hybrid)), cost - 1, "the wrong generation alone saves one byte")
    equal(len(canonical(projection(oracle, short))), cost - 2, "shorter origin saves one byte each in the effect and returned row; it fits H−1")
    return cost


def decimal_header(h: Harness, delta: int) -> None:
    template = FixtureWorld()
    template.state.store_id = STORE
    long, short = boundary_fixture(template)
    cost = widths(template.oracle, long, short)
    with h.session("pure") as s:
        w = World(s, configuration=profile(reply_bytes=cost + delta), store_id=STORE)
        real = boundary_fixture(w)
        equal(real, (long, short), "same exact candidate commands at both thresholds")
        equal(widths(w.oracle, *real), cost, "control and application use the same complete header width")
        before, entropy = selected(w), entropy_counts(w)
        if delta:
            s.send({"op": "apply", "command": long}).err("busy", resource="driver_reply")
            unchanged(w, before, entropy)
        cmd = short if delta else long
        expected = projection(w.oracle, cmd)
        equal(s.send({"op": "apply", "command": cmd}).header, expected, "exact H fits including the proposed generation")
        equal(expected["result"]["outcome"]["result"]["row"]["payload"]["id"], id128(1), "no speculative ID use")
        unchanged(w, before, entropy)
        pin = w.pin()
        for member in ("request", "origin", "row"):
            s.send({"op": "read-object", "pin": pin, "reference": expected["result"]["effects"][0][member]}).err("caller_reference")
        s.send({"op": "release", "pin": pin}).ok()
        w.close()


def cancelled(w: World, ticket: str, cmd: dict[str, Any]) -> None:
    req = {"op": "enqueue", "ticket": ticket, "command": cmd, "cancelled": True}
    equal(w.session.send(req).ok(), {"state": "cancelled_before_accept"}, "a fresh cancellation precedes every capacity check")
    absence(w.session, ticket)


def blocked(w: World, ticket: str, cmd: dict[str, Any], resource: str) -> None:
    before, entropy = selected(w), entropy_counts(w)
    cancelled(w, ticket, cmd)
    for _ in range(2):
        w.session.send({"op": "enqueue", "ticket": ticket, "command": cmd}).err("busy", resource=resource)
        absence(w.session, ticket)
    unchanged(w, before, entropy)


def noop_settles(w: World, ticket: str) -> None:
    settle(w.session, [ticket], {"snapshot": summary(w.state), "results": [{"result": {"tag": "noop"}}]})


def duplicate(h: Harness, state: str) -> None:
    with h.session("pure") as s:
        w = World(s, configuration=profile())
        cancelled(w, T, NOOP)
        one_ticket(w, NOOP, T)
        if state == "retained":
            noop_settles(w, T)
        elif state == "detached":
            equal(s.send({"op": "cancel", "ticket": T}).ok(), {"state": "detached_accepted"}, "still live")
        cancelled(w, U, NOOP)
        s.misuse(frame({"op": "enqueue", "ticket": T, "command": NOOP, "cancelled": True}))
        s.finish(assert_rc=False)


def active_count(h: Harness) -> None:
    with h.session("pure") as s:
        w = World(s, configuration=profile(batch_retained_bytes=LIMIT, queue_commands=1, batch_commands=1))
        absent = blob(b"not staged")
        p = descriptor({**absent, "bytes": MAX}, absent)
        w.stage_record("challenge", p)
        one_ticket(w, NOOP, T)
        blocked(w, U, command(p), "batch_retained_bytes")
        blocked(w, U, NOOP, "queue_commands")
        noop_settles(w, T)
        blocked(w, U, command(p), "batch_retained_bytes")
        one_ticket(w, NOOP, U)
        noop_settles(w, U)
        w.close()


def wide(w: World) -> dict[str, Any]:
    # Keep the P10 bytes tiny: C20 pressure comes from separate V04a inputs,
    # not ownership of a shared raw body. Equal requests are ordinary replays.
    return w.request(statement="x" * 65536, note="n" * 65536, idempotency_key="capacity", raw_body=b"{}")


def occupancy(h: Harness, capacity: str, budget: int, limit: int, *, padded: bool) -> int:
    with h.session("pure") as s:
        settings = profile(batch_retained_bytes=LIMIT, batch_commands=1, queue_commands=limit, **{capacity: budget})
        w = World(s, configuration=settings)
        cmd = wide(w) if padded else NOOP
        for index in range(limit):
            ticket = id128(65000 + index)
            reply = s.send({"op": "enqueue", "ticket": ticket, "command": cmd})
            if reply.header["decision"] == "error":
                reply.err("busy", resource="driver_reply" if capacity == "reply_bytes" else capacity)
                absence(s, ticket)
                return index
            equal(reply.header, {"op": "enqueue", "decision": "pending", "ticket": ticket, "blobs": []}, "isolated waiting capacity")
        # Calibration ends the transport here. The actual paired trials below
        # drain the head, prove release and retry the same refused ticket.
        return limit


def first_fit(h: Harness, capacity: str, *, padded: bool = False) -> int:
    def fits(n: int) -> bool:
        return occupancy(h, capacity, n, 1, padded=padded) == 1

    lo, hi = 1, LIMIT
    if not fits(hi):
        hi = MAX
        check(fits(hi), "one legal ticket fits the isolated pool")
    while lo < hi:
        mid = (lo + hi) // 2
        if fits(mid):
            hi = mid
        else:
            lo = mid + 1
    check(lo > 1 and not fits(lo - 1) and fits(lo), "adjacent one-ticket capacity boundary")
    return lo


def reply_limit(h: Harness, waiting: int) -> int:
    # The multiplication is a search hint only. Verify the losing reply
    # guard on the actual full prefix without the retained-input limit.
    lo, hi = 1, MAX
    trial = min(MAX, first_fit(h, "queue_reply_bytes", padded=True) * waiting)
    while lo <= hi:
        count = occupancy(h, "queue_reply_bytes", trial, waiting + 1, padded=True)
        if count == waiting:
            return trial
        if count < waiting:
            lo = trial + 1
        else:
            hi = trial - 1
        trial = (lo + hi) // 2
    raise SetupError("no isolated queue reply boundary for the measured retained-input prefix")


def retained_pair(h: Harness, count_first: bool) -> None:
    waiting = occupancy(h, "queue_retained_bytes", LIMIT, 1024, padded=True)
    if not 0 < waiting < 1024:
        raise SetupError("no isolated retained-byte refusal within the 1024-input calibration prefix")
    reply = MAX if count_first else reply_limit(h, waiting)
    slots = waiting if count_first else waiting + 1
    winner = "queue_commands" if count_first else "queue_retained_bytes"
    loser = "queue_retained_bytes" if count_first else "queue_reply_bytes"
    trials = [(slots, LIMIT, reply, winner),
              (waiting + 1, LIMIT if count_first else MAX, reply, loser),
              (slots, MAX if count_first else LIMIT, MAX, winner)]
    for commands, retained, replies, expected in trials:
        with h.session("pure") as s:
            w = World(s, configuration=profile(batch_retained_bytes=LIMIT, batch_commands=1,
                                              queue_commands=commands, queue_retained_bytes=retained, queue_reply_bytes=replies))
            cmd = wide(w)
            for i in range(waiting):
                one_ticket(w, cmd, id128(65000 + i))
            s.measurements["E-A63"] = {"waiting": waiting, "slots": commands, "retained": retained, "replies": replies}
            blocked(w, U, cmd, expected)
            first = id128(65000)
            normal, w.oracle = batch_plan(w.oracle, [cmd])
            settle(s, [first], normal)
            s.send({"op": "release-completion", "ticket": first}).ok()
            one_ticket(w, cmd, U)
            w.close()


def reply_pair(h: Harness) -> None:
    queue = first_fit(h, "queue_reply_bytes")
    arena = first_fit(h, "reply_bytes")
    for q, a, expected in ((queue - 1, arena - 1, "queue_reply_bytes"), (queue, arena - 1, "driver_reply"),
                           (queue - 1, arena, "queue_reply_bytes"), (queue, arena, None)):
        with h.session("pure") as s:
            w = World(s, configuration=profile(queue_reply_bytes=q, reply_bytes=a))
            if expected is not None:
                blocked(w, T, NOOP, expected)
            else:
                cancelled(w, T, NOOP)
                one_ticket(w, NOOP, T)
                noop_settles(w, T)
            w.close()


def aggregate(h: Harness) -> None:
    ceiling = first_fit(h, "reply_bytes")
    retained, _, _ = retained_headers({"result": {"tag": "noop"}}, summary(State()))
    check(ceiling >= retained, "E-A20 covers actual settled R")
    for delta in (-1, 0):
        with h.session("pure") as s:
            w = World(s, configuration=profile(reply_bytes=retained + 2 * ceiling + delta))
            one_ticket(w, NOOP, T)
            noop_settles(w, T)
            one_ticket(w, NOOP, U)
            if delta:
                blocked(w, V, NOOP, "driver_reply")
                s.send({"op": "release-completion", "ticket": T}).ok()
            one_ticket(w, NOOP, V)
            settle(s, [U, V], {"snapshot": summary(w.state), "results": [{"result": {"tag": "noop"}}] * 2})
            w.close()


def cases() -> list[Case]:
    apply = "E-A62/V04/V11/C11/C12"
    enqueue = "E-A63/V04/C20/E-A19/E-A20"
    return [*[Case("A62-apply-" + name, "T2", apply, lambda h, n=name: proposed(h, n))
              for name in ("rejected", "noop", "existing", "replay", "recorded-failure")],
            *[Case("A62-generation-9-to-10-" + label, "T3", apply + "/E-A14b/E-A41", lambda h, d=delta: decimal_header(h, d))
              for label, delta in (("H", 0), ("H-minus-1", -1))],
            *[Case(f"A63-duplicate-{state}-before-cancelled", "T5", enqueue, lambda h, a=state: duplicate(h, a))
              for state in ("live", "detached", "retained")],
            Case("A63-active-before-count", "T3", enqueue + "/E-A54", active_count),
            Case("A63-count-before-retained", "T3", enqueue, lambda h: retained_pair(h, True), slow=True),
            Case("A63-retained-before-queue-reply", "T3", enqueue, lambda h: retained_pair(h, False), slow=True),
            Case("A63-queue-reply-before-arena", "T3", enqueue, reply_pair),
            Case("A63-waiting-plus-retained-arena", "T3", enqueue + "/E-A43", aggregate)]


def oracle_controls() -> None:
    w = FixtureWorld()
    long, short = boundary_fixture(w)
    before = copy.deepcopy(w.state)
    cost = widths(w.oracle, long, short)
    check(1 < cost <= 16777216, "one legal H/H−1 feasibility pair")
    equal(w.state, before, "proposal calculation is not installation")
    equal(projection(w.oracle, NOOP)["result"],
          {"effects": [], "snapshot": summary(before), "outcome": {"result": {"tag": "noop"}}}, "no-effect base identity")
    check(len({T, U, V}) == 3 and 0 < LIMIT <= MAX, "distinct ticket labels and admissible limits")
