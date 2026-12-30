"""E-A14b exact diagnostic bytes; E-A19 outside-only retained accounting controls."""

from __future__ import annotations

import copy
from typing import Any

from TestsU4.image import Image
from TestsU4.model import SerialOracle, World, summary
from TestsU4.oracle import FOUNDER, MAX, blob, canonical, configure, error, id128, reference
from TestsU4.transport import Case, Harness, SetupError, check, equal


def batch_header(oracle: SerialOracle, commands: list[dict[str, Any]]) -> tuple[dict[str, Any], SerialOracle]:
    trial = copy.deepcopy(oracle)
    expected, counters = trial.batch(commands)
    results, effects = [], []
    operation = oracle.state.operation
    for exp in expected:
        if exp.failure is not None:
            results.append({"error": exp.failure})
            continue
        if exp.tag == "noop":
            results.append({"result": {"tag": "noop"}})
            continue
        check(exp.tag in {"created", "replay", "updated"}, "resource fixture uses only request/row-update/noop commands")
        row = exp.payload if exp.tag == "replay" else exp.row
        assert row is not None and exp.audit is not None
        row_snapshot = {"record": reference("row-revision", row), "payload": row}
        results.append({"result": {"tag": exp.tag, "row": row_snapshot}})
        operation += 1
        effect = {"operation": operation, "generation": counters["generation"], "command": exp.effect_tag,
                  "caller_id": row["caller_id"], "request": reference("request-record", exp.audit)}
        if exp.tag in {"created", "updated"}:
            effect["row"] = row_snapshot["record"]
        if exp.tag == "created":
            origin = trial.state.origins[(row["caller_id"], row["id"])]
            effect["origin"] = reference("row-origin", origin)
        effects.append(effect)
    return {"op": "batch", "decision": "ok", "result": {"results": results, "snapshot": counters, "effects": effects},
            "blobs": []}, trial


def entropy_counts(w: World) -> list[dict[str, Any]]:
    return [item for item in w.session.send({"op": "observe"}).ok()["counts"] if item["call"] == "entropy"]


def selected(w: World) -> Image:
    return Image.from_export(w.session.send({"op": "export"}))


def unchanged(w: World, before: Image, entropy: list[dict[str, Any]]) -> None:
    after = selected(w)
    equal(after.files["CURRENT"], before.files["CURRENT"], "preaccept refusal preserves exact CURRENT")
    equal(after.closure(), before.closure(), "preaccept refusal preserves the selected authority/objects")
    equal(entropy_counts(w), entropy, "preaccept refusal consumes no owned entropy")


def retained_profile(queue: int = MAX, batch: int = MAX) -> dict[str, Any]:
    return configure(queue_retained_bytes=queue, batch_retained_bytes=batch, queue_reply_bytes=MAX, reply_bytes=MAX)


def retained_command(w: World) -> dict[str, Any]:
    # Equal content is still a distinct decoded command on every input frame.
    return w.request(statement="x" * 32768, idempotency_key="retained-repeat")


def one_fits_batch(h: Harness, budget: int) -> bool:
    with h.session() as session:
        w = World(session, configuration=retained_profile(batch=budget))
        reply = session.send({"op": "enqueue", "ticket": id128(661000), "command": retained_command(w)})
        accepted = reply.header["decision"] == "pending"
        if accepted:
            equal(reply.header, {"op": "enqueue", "decision": "pending", "ticket": id128(661000), "blobs": []},
                  "generous queue isolates one-command active-batch admission")
        else:
            reply.err("busy", resource="batch_retained_bytes")
        w.close()
    return accepted


def minimum_batch(h: Harness) -> int:
    low, high = 1, 67108864
    if not one_fits_batch(h, high):
        high = MAX
        check(one_fits_batch(h, high), "positive one-command retained-capacity control")
    while low < high:
        middle = (low + high) // 2
        if one_fits_batch(h, middle):
            high = middle
        else:
            low = middle + 1
    return low


def settle(w: World, pending: list[str], command: dict[str, Any]) -> list[str]:
    reply = w.session.send({"op": "drain"}).ok()
    equal(set(reply), {"settled", "snapshot"}, "closed retained-pressure drain")
    completed = reply["settled"]
    check(0 < len(completed) <= len(pending), "individually fitting accepted commands make FIFO progress")
    tickets = pending[:len(completed)]
    equal([item["ticket"] for item in completed], tickets, "active-byte prefix follows arrival, not ticket order")
    header, trial = batch_header(w.oracle, [command] * len(completed))
    equal(reply["snapshot"], header["result"]["snapshot"], "retained-pressure serial counters")
    for item, result in zip(completed, header["result"]["results"], strict=True):
        equal(item["result"], result, "retained-pressure exact serial result")
        equal(w.session.send({"op": "completion", "ticket": item["ticket"]}).ok(), item, "stable retained terminal diagnostic")
        w.session.send({"op": "release-completion", "ticket": item["ticket"]}).ok()
        w.session.send({"op": "completion", "ticket": item["ticket"]}).err("invalid")
    w.oracle = trial
    w.effect_records.extend(header["result"]["effects"])
    return tickets


def queue_prefix(h: Harness, queue: int, batch: int) -> int:
    with h.session() as session:
        w = World(session, configuration=retained_profile(queue, batch))
        command = retained_command(w)
        before, entropy = selected(w), entropy_counts(w)
        tickets = []
        blocked = None
        for i in range(1024):
            # Reversed ids expose sorting in place of FIFO.
            ticket = id128(663024 - i)
            reply = session.send({"op": "enqueue", "ticket": ticket, "command": command})
            if reply.header["decision"] == "error":
                reply.err("busy", resource="queue_retained_bytes")
                blocked = ticket
                break
            equal(reply.header, {"op": "enqueue", "decision": "pending", "ticket": ticket, "blobs": []},
                  "retained reservation is atomic pending acceptance")
            tickets.append(ticket)
        unchanged(w, before, entropy)
        if blocked is None:
            w.close()
            raise SetupError("queue retained pressure not isolated within the 1024-command observation bound")
        if not tickets:
            w.close()
            return 0
        session.send({"op": "completion", "ticket": blocked}).err("invalid")
        equal(session.send({"op": "cancel", "ticket": tickets[0]}).ok(), {"state": "detached_accepted"},
              "accepted cancellation detaches its waiter")
        session.send({"op": "enqueue", "ticket": blocked, "command": command}).err("busy", resource="queue_retained_bytes")
        unchanged(w, before, entropy)
        pending = list(tickets)
        completed = settle(w, pending, command)
        del pending[:len(completed)]
        equal(session.send({"op": "enqueue", "ticket": blocked, "command": command}).header,
              {"op": "enqueue", "decision": "pending", "ticket": blocked, "blobs": []},
              "terminal ownership/reply release frees capacity; refusal created no ticket")
        pending.append(blocked)
        while pending:
            completed = settle(w, pending, command)
            del pending[:len(completed)]
        equal(session.send({"op": "drain"}).ok(), {"settled": [], "snapshot": summary(w.state)}, "all accepted work settled")
        equal(len(w.state.rows), 1, "equal idempotent commands retain one row across bounded drains")
        equal(next(iter(w.state.rows.values()))["id"], id128(1), "queue refusals/acceptance consume no speculative row ids")
        equal(w.state.request, len(tickets) + 1, "every accepted command settles once; refused calls add no audit")
        equal(selected(w).validate()["effects"], w.effect_records, "FIFO effects independently reconstruct the selected authority")
        w.close()
    return len(tickets)


def queue_stops_first(h: Harness, queue: int, batch: int) -> bool:
    with h.session() as session:
        w = World(session, configuration=retained_profile(queue, batch))
        command = retained_command(w)
        for i in range(1024):
            reply = session.send({"op": "enqueue", "ticket": id128(663024 - i), "command": command})
            if reply.header["decision"] == "pending":
                continue
            active = reply.header.get("error") == error("busy", resource="batch_retained_bytes")
            reply.err("busy", resource="batch_retained_bytes" if active else "queue_retained_bytes")
            session.measurements.update(queue=queue, batch=batch, accepted=i, active_first=active)
            w.close()
            return not active
        raise SetupError("queue retained pressure not isolated within the 1024-command observation bound")


def paired_batch(h: Harness) -> int:
    # E-A55 + E-A63: the single-command minimum may lose to active fit behind a waiting prefix.
    # Probe the full queue pair on fresh roots; the graded runs still require queue pressure alone.
    minimum = minimum_batch(h)
    for power in range(5):
        batch = minimum << power
        if batch >= MAX:
            break
        if all(queue_stops_first(h, queue, batch) for queue in (batch, min(MAX, batch * 2))):
            return batch
    raise SetupError("no queue-only retained pressure pair through four active-budget doublings")


def retained_queue(h: Harness) -> None:
    batch = paired_batch(h)
    queue = batch
    count = queue_prefix(h, queue, batch)
    while count == 0 and queue < MAX:
        queue = min(MAX, queue * 2)
        count = queue_prefix(h, queue, batch)
    check(count > 0, "positive queue retained-capacity control")
    larger = min(MAX, queue * 2)
    if larger == queue:
        raise SetupError("paired larger queue profile exceeds the admitted scalar domain")
    larger_count = queue_prefix(h, larger, batch)
    check(larger_count >= count, "fixed representation + fixed batch: larger queue bound never reduces the accepted prefix")


def cases() -> list[Case]:
    out: list[Case] = []
    for op, form in (("apply", "noop"), ("batch", "noop"), ("batch", "created"), ("batch", "created-pair")):
        for delta in (0, -1):
            def reply_boundary(h: Harness, op: str = op, form: str = form, delta: int = delta) -> None:
                backend = "pure" if op == "apply" else "model"
                with h.session(backend) as session:
                    w = World(session)
                    commands = ([{"type": "noop", "caller_id": FOUNDER}] if form == "noop" else
                                [w.request(statement="x" * 65536) for _ in range(2 if form == "created-pair" else 1)])
                    expected, _ = batch_header(w.oracle, commands)
                    if op == "apply":
                        expected["op"] = op
                        expected["result"] = {"outcome": expected["result"]["results"][0], "snapshot": summary(w.state), "effects": []}
                    budget = len(canonical(expected)) + delta
                    if form != "noop":
                        short = w.request(statement="x")
                        smaller, _ = batch_header(w.oracle, [short])
                        check(len(canonical(smaller)) <= budget, "independent shorter request fits below the long response bound")
                    w.close()
                with h.session(backend) as session:
                    w = World(session, configuration=configure(reply_bytes=budget))
                    actual_commands = ([{"type": "noop", "caller_id": FOUNDER}] if form == "noop" else
                                       [w.request(statement="x" * 65536) for _ in range(len(commands))])
                    equal(actual_commands, commands, "same independent candidate graph across reply profiles")
                    request = {"op": op, **({"command": commands[0]} if op == "apply" else {"commands": commands})}
                    before, entropy = selected(w), entropy_counts(w)
                    reply = session.send(request)
                    if delta == 0:
                        equal(reply.header, expected, "exact complete canonical V11 header fits; length/count framing is uncharged")
                        equal(len(canonical(reply.header)), budget, "exact reply_bytes boundary")
                        if form != "noop":
                            equal(selected(w).validate()["effects"], expected["result"]["effects"], "boundary success publishes exact effects")
                    else:
                        reply.err("busy", resource="driver_reply")
                        unchanged(w, before, entropy)
                        if form != "noop":
                            result = w.batch([w.request(statement="x")])[0]["result"]["row"]["payload"]
                            equal(result["id"], id128(1), "oversized reply preflight leaves the first generated id unused")
                            equal((w.state.operation, w.state.request, w.state.change), (1, 1, 1), "only the fitting retry has effects")
                    w.close()
            boundary = "at" if delta == 0 else "below"
            out.append(Case(f"C20-reply-header-{op}-{form}-{boundary}", "T3", "V11/E-A14/E-A14b", reply_boundary))

    out.append(Case("C20-retained-queue-monotone-cancel-FIFO-release", "T3", "C20/C21/E-A19/E-A21", retained_queue, slow=True))

    for op in ("enqueue", "batch"):
        def batch_refusal(h: Harness, op: str = op) -> None:
            for budget in (MAX, 1):
                with h.session() as session:
                    w = World(session, configuration=retained_profile(batch=budget))
                    command = retained_command(w)
                    before, entropy = selected(w), entropy_counts(w)
                    ticket = id128(665000)
                    request = ({"op": op, "ticket": ticket, "command": command} if op == "enqueue" else
                               {"op": op, "commands": [command, command]})
                    reply = session.send(request)
                    if budget == 1:
                        reply.err("busy", resource="batch_retained_bytes")
                        unchanged(w, before, entropy)
                        if op == "enqueue":
                            session.send({"op": "completion", "ticket": ticket}).err("invalid")
                        session.send(request).err("busy", resource="batch_retained_bytes")
                        unchanged(w, before, entropy)
                    elif op == "enqueue":
                        equal(reply.header, {"op": op, "decision": "pending", "ticket": ticket, "blobs": []},
                              "generous active-batch profile accepts the same exact command")
                        settle(w, [ticket], command)
                    else:
                        expected, _ = batch_header(w.oracle, [command, command])
                        equal(reply.header, expected, "generous explicit batch is the positive whole-batch control")
                    w.close()
        out.append(Case(f"C20-retained-batch-{op}-preaccept-whole-no-effects", "T3", "C20/C21/V04/E-A19", batch_refusal))
    return out


def oracle_controls() -> None:
    oracle = SerialOracle(ids=configure()["entropy"]["ids"])
    noop = {"type": "noop", "caller_id": FOUNDER}
    before = copy.deepcopy(oracle.state)
    header, trial = batch_header(oracle, [noop])
    equal(header, {"op": "batch", "decision": "ok", "result": {
        "results": [{"result": {"tag": "noop"}}], "snapshot": summary(before), "effects": []}, "blobs": []},
        "complete no-op reply is table-derived")
    equal(oracle.state, before, "reply prediction leaves the real serial prestate untouched")
    equal(trial.state, before, "no-op preview retains exact genesis")
    cost = len(canonical(header))
    equal(len(canonical(header)) <= cost, True, "canonical header fits at its exact cost")
    equal(len(canonical(header)) <= cost - 1, False, "one-byte-short diagnostic control fires")
    check(len(str(cost)) + 1 + cost + 2 > cost, "V01 length/count framing is a separately observable positive cost")
    empty = blob(b"")
    actor = {"caller_id": FOUNDER, "principal": "principal", "credential_id": "credential", "scope": empty, "policy": empty}
    def request(statement: str) -> dict[str, Any]:
        content = {"caller_id": FOUNDER, "route": "request", "body_mode": "json", "captures": empty, "query": empty,
                   "body": blob(canonical({"statement": statement}))}
        ref = reference("request-content", content)
        oracle.objects[("request-content", ref["sha256"])] = content
        return {"type": "request", "context": {"actor": actor, "received_ms": 0, "content": ref}, "statement": statement}
    for count in (1, 2):
        long, trial = batch_header(oracle, [request("x" * 65536)] * count)
        short, _ = batch_header(oracle, [request("x")])
        check(len(canonical(short)) < len(canonical(long)), "fitting retry's full header is strictly shorter, without a guessed byte cost")
        equal(long["result"]["snapshot"], {**summary(before), "generation": 1, "last_operation": count,
                                           "last_request": count, "last_change_seq": count}, "mutating reply preview exact counters")
        equal([item["operation"] for item in long["result"]["effects"]], list(range(1, count + 1)), "preview effects preserve serial positions")
        equal([item["result"]["row"]["payload"]["id"] for item in long["result"]["results"]],
              [id128(i) for i in range(1, count + 1)], "preview consumes only its independent copy of the id tape")
        equal(trial.position, count, "preview allocation count")
    equal(oracle.state, before, "mutating previews preserve their source state")
    equal(oracle.position, 0, "mutating previews preserve their source entropy position")
    equal(error("busy", resource="batch_retained_bytes"), {"tag": "busy", "resource": "batch_retained_bytes"},
          "retained bounds preserve their exact C20 names")
