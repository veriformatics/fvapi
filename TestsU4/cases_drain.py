"""E-A60: size the actual FIFO drain (not a batch or sum of ceilings)."""

from __future__ import annotations

from typing import Any

from TestsU4.cases_diagnostic import NOOP, profile
from TestsU4.cases_domains import resolved_miss
from TestsU4.cases_no_normal import fatal, faults
from TestsU4.cases_queue import one_ticket
from TestsU4.cases_resources import batch_header
from TestsU4.crash_oracle import count, stopped
from TestsU4.diagnostic import CAP
from TestsU4.model import State, World, summary
from TestsU4.oracle import MAX, SOURCE, canonical, id128, sample_payloads
from TestsU4.transport import Case, Failure, Harness, SetupError, check, equal

UPDATES = 43


def drain(results: list[dict[str, Any]], snapshot: dict[str, Any]) -> dict[str, Any]:
    settled = [{"ticket": id128(950000 - i), "result": result} for i, result in enumerate(results)]
    return {"op": "drain", "decision": "ok", "result": {"settled": settled, "snapshot": snapshot}, "blobs": []}


def padding() -> tuple[str, int]:
    # P08 byte widths: 3 digits for the P07/P11 targets and 6 for a resolved P08.
    # Hash contents have fixed width. Only the 43 statements and the final reason vary.
    row = sample_payloads()["row-revision"]
    row["origin"]["bytes"] = 300
    row_ref = {"kind": "row-revision", "bytes": 300000, "sha256": "0" * 64}
    audit = {"kind": "request-record", "bytes": 600, "sha256": "0" * 64}
    results = []
    for i in range(UPDATES):
        item = {**row, "revision": 4 + i, "seq": 4 + i, "count": 2,
                "state": "queued" if i % 2 else "being_proved", "resolved": {"request": audit, "statement": ""}}
        if i == UPDATES - 1:
            item.update(state="declined", reason="x")
        results.append({"result": {"tag": "updated", "row": {"record": row_ref, "payload": item}}})
    tail = {**row, "seq": 4 + UPDATES}
    results.append({"result": {"tag": "created", "row": {"record": {**row_ref, "bytes": 400}, "payload": tail}}})
    n = 4 + UPDATES
    snapshot = summary(State(generation=4, operation=n, request=n, answer=2, change=n))
    size, remainder = divmod(CAP - len(canonical(drain(results, snapshot))), UPDATES)
    escapes, plain = divmod(size, 6)
    statement = "\x01" * escapes + "x" * plain
    check(SOURCE.accepts(statement), "J1/P08 legal source expands in J4 without exceeding the scalar bound")
    equal(len(canonical(statement)), size + 2, "only canonical string contents enter the width equation")
    return statement, remainder + 1


def frame_boundary(h: Harness, backend: str, variant: str) -> None:
    statement, reason = padding()
    with h.session(backend) as s:
        config = profile(tail_operations=MAX)
        if variant == "no-header":
            config["entropy"]["ids"] = config["entropy"]["ids"][:3]
        w = World(s, configuration=config)
        row = resolved_miss(w, statement=statement)[0]["payload"]
        commands = [w.update(row["id"], action="release" if i % 2 else "claim",
                             state="queued" if i % 2 else "being_proved", expected_revision=3 + i)
                    for i in range(UPDATES - 1)]
        commands.append(w.update(row["id"], action="decline", state="declined", expected_revision=UPDATES + 2,
                                 reason="x" * (reason + int(variant != "equal"))))
        commands.append(w.request(statement="suffix"))
        if backend == "model" and variant == "over":
            # Keep the same full size but exclude a resolved row, leaving room
            # for the separate V16 wrapper and all waiting IDs on continue.
            commands[-2], commands[-1] = commands[-1], commands[-2]
        if variant == "no-header":
            # Independent hypothetical success size only; no fourth ID in the real tape.
            equal(w.oracle.position, len(w.oracle.ids), "three setup IDs exhausted")
            w.oracle.ids.append({"bytes": id128(4)})
        batch, trial = batch_header(w.oracle, commands)
        normal = batch["result"]
        predicted = drain(normal["results"], normal["snapshot"])
        size = len(canonical(predicted))
        equal(size, CAP + int(variant != "equal"), "independent full V11 drain header boundary")
        check(len(canonical(batch)) > CAP, "the internal batch is too large even at exact drain equality")
        if backend == "pure" and variant == "equal":
            s.send({"op": "batch", "commands": commands}).err("busy", resource="driver_reply")
        settled = predicted["result"]["settled"]
        for command, item in zip(commands, settled, strict=True):
            one_ticket(w, command, item["ticket"])
        last = settled[-1]
        equal(s.send({"op": "cancel", "ticket": last["ticket"]}).ok(), {"state": "detached_accepted"}, "suffix remains owned")
        snapshot = normal["snapshot"].copy()
        for counter in ("last_operation", "last_request", "last_change_seq"):
            snapshot[counter] -= 1
        prefix = {"settled": settled[:-1], "snapshot": snapshot}
        if variant == "no-header":
            occurrence = count(s.send({"op": "observe"}).ok(), "entropy", "store") + 1
            faults(w, occurrence)
            s.send({"op": "cut", "hook": "before.entropy", "role": "store", "occurrence": occurrence}).ok()
            pause = s.send({"op": "drain"})
            stop = stopped(pause, hook="before.entropy", occurrence=occurrence)
            equal((stop["pending"].get("ticket"), stop["pending"].get("command_index")), (last["ticket"], UPDATES),
                  "no normal header: reach the last real semantic demand before any writer attempt")
            equal(stop["pending"]["accepted"], [item["ticket"] for item in settled], "no premature loss or settlement")
            fatal(s, {"op": "continue", "stop_id": stop["stop_id"]})
            return
        if variant == "close":
            w.close()
            # Opening again checks the real installed generation; close returns no drain header.
            equal(s.send({"op": "open"}).ok(), {**normal["snapshot"], "generation": 5}, "close partitions the same FIFO")
        elif variant == "fault":
            before = s.send({"op": "observe"}).ok()
            occurrence = count(before, "entropy", "store") + 1
            s.send({"op": "faults", "script": [{"call": "entropy", "role": "store", "occurrence": occurrence,
                                                  "result": {"errno": 5}}]}).ok()
            # The true shorter last outcome fits. The successful no-fault preview would split.
            failed = {"ticket": last["ticket"], "result": {"error": {"tag": "entropy_unavailable"}}}
            equal(s.send({"op": "drain"}).ok(), {**prefix, "settled": [*settled[:-1], failed]},
                  "model uses the actual continued result for size, not a successful guess")
            equal(s.send({"op": "completion", "ticket": last["ticket"]}).ok(), failed, "true model failure retained")
        elif variant == "equal":
            equal(s.send({"op": "drain"}).header, predicted, "equality includes blobs and excludes decimal framing")
        else:
            if backend == "model":
                before = s.send({"op": "observe"}).ok()
                occurrence = count(before, "entropy", "store") + 1
                s.send({"op": "cut", "hook": "before.entropy", "role": "store", "occurrence": occurrence}).ok()
                pause = s.send({"op": "drain"})
                stop = stopped(pause, hook="before.entropy", occurrence=occurrence)
                expected = {"stop_id": stop["stop_id"], "pending": stop["pending"],
                            "response": {"decision": "ok", "result": prefix}}
                wrapped = len(canonical({"op": "continue", "decision": "ok", "result": expected, "blobs": []}))
                s.measurements["drain"] = {"full": size, "continued_prefix": wrapped}
                resume = {"op": "continue", "stop_id": stop["stop_id"]}
                if variant == "wrapper":
                    check(wrapped > CAP, "accepted IDs overflow the separate control header, not the normal drain")
                    prior = s.output_bytes
                    try:
                        s.send(resume)
                    except SetupError:
                        s.finish(assert_rc=False)
                        evidence = h.evidence.invocations[-1]
                        equal((evidence["rc"], s.output_bytes), (70, prior), "no oversized, partial or invented normal continue")
                        check(bool(evidence["stderr"]), "real V09 runtime diagnostic")
                        return
                    raise Failure("unrepresentable V16 continuation emitted a normal reply")
                check(wrapped <= CAP, "the separate V16 control frame really fits")
                equal(s.send(resume).ok(), expected, "real cut reaches only the selected prefix")
            else:
                equal(s.send({"op": "drain"}).ok(), prefix, "one byte over excludes exactly the last ticket")
            for _ in range(2):
                equal(s.send({"op": "completion", "ticket": last["ticket"]}).header,
                      {"op": "completion", "decision": "pending", "ticket": last["ticket"], "blobs": []}, "retained suffix")
            equal(s.send({"op": "completion", "ticket": settled[0]["ticket"]}).ok(), settled[0], "prefix result stays settled")
            trial.state.generation += 1
            equal(s.send({"op": "drain"}).ok(), {"settled": [last], "snapshot": summary(trial.state)},
                  "next head fits alone; discarded trial did not consume the first unused ID")
        if variant not in ("close", "fault"):
            equal(s.send({"op": "completion", "ticket": last["ticket"]}).ok(), last, "detached terminal result retained")
            equal(s.send({"op": "drain"}).ok(), {"settled": [], "snapshot": summary(trial.state)}, "single settlement")
        w.close()


def count_boundary(h: Harness) -> None:
    with h.session("pure") as s:
        w = World(s, configuration=profile(queue_commands=1025, batch_commands=1025))
        expected = {"result": {"tag": "noop"}}
        tickets = [id128(930000 - i) for i in range(1025)]
        for ticket in tickets:
            one_ticket(w, NOOP, ticket)
        # C20 still allows >1024 waiting. Only the V11 *result* has the extra cap.
        for group in (tickets[:-1], tickets[-1:], []):
            settled = [{"ticket": t, "result": expected} for t in group]
            equal(s.send({"op": "drain"}).ok(), {"settled": settled, "snapshot": summary(w.state)}, "1024 / 1 / empty FIFO")
        w.close()


def close_count(h: Harness) -> None:
    with h.session() as s:
        w = World(s, configuration=profile(queue_commands=1025, batch_commands=1025))
        last = [w.request(statement="end of prefix"), w.request(statement="first suffix")]
        for i, cmd in enumerate([NOOP] * 1023 + last):
            one_ticket(w, cmd, id128(920000 - i))
        w.close()
        # Placing the first effect at 1024 makes even the internal close
        # partition observable: 1023 or 1025 in the first drain yields g1.
        for cmd in last:
            w.oracle.batch([cmd])
        equal(s.send({"op": "open"}).ok(), summary(w.state), "two real close drains install consecutive generations")
        events = s.send({"op": "observe"}).ok()["events"]
        completed = [e for e in events if e["kind"] == "completion"]
        equal([e["ticket"] for e in completed], [id128(920000 - i) for i in range(1025)], "close never drops or sorts tickets")
        equal([e["generation"] for e in completed[-2:]], [1, 2], "only the last command waits for generation two")
        w.close()


def active_boundary(h: Harness) -> None:
    # The owner sets active-work coefficients. A two-request probe reached
    # the one-ticket admission floor before the aggregate prefix bound. Use
    # independent P14 closures and isolate a full waiting FIFO on both sides.
    from TestsU4.cases_source_envelope import command, descriptor
    from TestsU4.command_plan import batch_plan

    size = 64

    def sample(budget: int) -> tuple[int, int]:
        with h.session("pure") as s:
            w = World(s, configuration=profile(batch_commands=size, batch_retained_bytes=budget))
            commands, tickets = [], []
            for i in range(size):
                data = w.stage_blob(bytes([i]) * 4096)
                p = descriptor(data, data)
                w.stage_record("challenge", p)
                cmd = command(p)
                ticket = id128(940100 - i)
                reply = s.send({"op": "enqueue", "ticket": ticket, "command": cmd})
                if reply.header["decision"] != "pending":
                    reply.err("busy", resource="batch_retained_bytes")
                    s.send({"op": "completion", "ticket": ticket}).err("invalid")
                    break
                equal(reply.header["ticket"], ticket, "actual admission")
                commands.append(cmd)
                tickets.append(ticket)
            start = 0
            first = 0
            while start < len(tickets):
                actual = s.send({"op": "drain"}).ok()
                width = len(actual["settled"])
                check(1 <= width <= len(tickets) - start, "active fit always permits its first accepted ticket")
                if start == 0:
                    first = width
                normal, w.oracle = batch_plan(w.oracle, commands[start:start + width])
                expected = [{"ticket": t, "result": result} for t, result in
                            zip(tickets[start:start + width], normal["results"], strict=True)]
                equal(actual, {"settled": expected, "snapshot": normal["snapshot"]}, "only the actual prefix executes")
                start += width
            w.close()
            return len(tickets), first

    low, high = 1, 64 * 1024 * 1024
    equal(sample(high), (size, size), "ample active capacity takes the full fitting FIFO")
    while low < high:
        mid = (low + high) // 2
        if sample(mid)[1] == size:
            high = mid
        else:
            low = mid + 1
    check(low > 1, "bounded work has a positive nonempty threshold")
    samples = [sample(low + delta) for delta in (-1, 0, 1)]
    equal([x[0] for x in samples], [size] * 3, "same already-waiting FIFO on both sides of active fit")
    equal([x[1] for x in samples], [size - 1, size, size], "longest prefix at B−1, B, B+1")


def cases() -> list[Case]:
    source = "E-A60/C21/V01/V11/E-A41/E-A43"
    return [Case("A60-count-1025", "T3", source, count_boundary, slow=True),
            Case("A60-close-count-1025", "T3", source, close_count, slow=True),
            Case("A60-active-prefix", "T3", source, active_boundary, slow=True),
            *[Case(f"A60-frame-{backend}-{variant}", "T3", source,
                   lambda h, b=backend, v=variant: frame_boundary(h, b, v), slow=True)
              for backend, variant in (("pure", "equal"), ("pure", "over"), ("model", "over"),
                                       ("model", "fault"), ("model", "close"), ("model", "wrapper"),
                                       ("model", "no-header"))]]


def oracle_controls() -> None:
    statement, reason = padding()
    check(1 <= reason < 4096 and len(statement) <= 65536, "both adjacent header probes are in-domain")
    equal(len(canonical("x" * (reason + 1))) - len(canonical("x" * reason)), 1, "exact one-byte step")
    equal(len(drain([{"result": {"tag": "noop"}}] * 1025, summary(State()))["result"]["settled"]), 1025,
          "count excess independent of encoded header excess")
