"""E-A34 direct-operation serialization; lifecycle refusals precede local guards."""

from __future__ import annotations

from typing import Any

from TestsU4.cases_resources import batch_header
from TestsU4.crash_oracle import count
from TestsU4.diagnostic import normalized_observation
from TestsU4.model import World, summary
from TestsU4.oracle import FOUNDER, MAX, configure, id128
from TestsU4.transport import Case, Harness, check, equal, frame

NOOP = {"type": "noop", "caller_id": FOUNDER}


def profile(**bounds: int) -> dict[str, Any]:
    result = configure(queue_retained_bytes=MAX, batch_retained_bytes=MAX, queue_reply_bytes=MAX,
                       reply_bytes=MAX, tail_bytes=MAX)
    result["limits"].update(bounds)
    return result


def direct(op: str, command: dict[str, Any]) -> dict[str, Any]:
    return {"op": op, **({"command": command} if op == "apply" else {"commands": [command]})}


def no_progress(w: World, request: dict[str, Any], reason: str) -> None:
    before = w.session.send({"op": "observe"})
    w.session.send(request).err("busy", resource=reason)
    after = w.session.send({"op": "observe"})
    equal(normalized_observation(after), normalized_observation(before), "lifecycle refusal preserves every diagnostic/model counter, window, fact position and exact byte")


def noop_available(w: World, op: str) -> None:
    reply = w.session.send(direct(op, NOOP)).ok()
    expected = ({"outcome": {"result": {"tag": "noop"}}, "snapshot": summary(w.state), "effects": []} if op == "apply" else
                {"results": [{"result": {"tag": "noop"}}], "snapshot": summary(w.state), "effects": []})
    equal(reply, expected, "direct no-op available without nonterminal accepted work")


def one_ticket(w: World, command: dict[str, Any], ticket: str) -> dict[str, Any]:
    equal(w.session.send({"op": "enqueue", "ticket": ticket, "command": command}).header,
          {"op": "enqueue", "decision": "pending", "ticket": ticket, "blobs": []}, "positive FIFO admission control")
    return command


def cases() -> list[Case]:
    out: list[Case] = []
    for backend, op in (("pure", "apply"), ("pure", "batch"), ("model", "batch")):
        for detached in (False, True):
            for invalid in (False, True):
                def pending(h: Harness, backend: str = backend, op: str = op, detached: bool = detached, invalid: bool = invalid) -> None:
                    with h.session(backend) as session:
                        w = World(session, configuration=profile())
                        queued = w.request(statement="accepted FIFO head")
                        refused = w.request(statement="" if invalid else "direct may not overtake")
                        noop_available(w, op)
                        ticket = id128(683001)
                        one_ticket(w, queued, ticket)
                        if detached:
                            equal(session.send({"op": "cancel", "ticket": ticket}).ok(), {"state": "detached_accepted"}, "detachment retains writer ownership/order")
                        for _ in range(3):
                            no_progress(w, direct(op, refused), "queue_pending")
                            equal(session.send({"op": "completion", "ticket": ticket}).header,
                                  {"op": "completion", "decision": "pending", "ticket": ticket, "blobs": []}, "refusal neither drains nor cancels accepted work")
                        predicted, trial = batch_header(w.oracle, [queued])
                        settled = session.send({"op": "drain"}).ok()
                        equal(settled, {"settled": [{"ticket": ticket, "result": predicted["result"]["results"][0]}],
                                        "snapshot": predicted["result"]["snapshot"]}, "FIFO settles exactly once with the first unused generated id")
                        equal(settled["settled"][0]["result"]["result"]["row"]["payload"]["id"], id128(1), "refused direct commands consumed no ids")
                        w.oracle = trial
                        terminal = session.send({"op": "completion", "ticket": ticket}).ok()
                        noop_available(w, op)
                        equal(session.send({"op": "completion", "ticket": ticket}).ok(), terminal, "retained terminal completion is not queue_pending")
                        session.send({"op": "release-completion", "ticket": ticket}).ok()
                        noop_available(w, op)
                        w.close()
                        session.send(direct(op, NOOP)).err("closed")
                name = f"C21-queue-pending-{backend}-{op}-{'detached' if detached else 'waiting'}-{'local-invalid' if invalid else 'valid'}"
                out.append(Case(name, "T3", "E-A34/C21/V04/C25", pending))

    for hook in ("before.write", "after.write"):
        def paused(h: Harness, hook: str = hook) -> None:
            with h.session() as session:
                w = World(session, configuration=profile())
                command = w.request(statement="pause retains FIFO head")
                one_ticket(w, command, id128(683002))
                occurrence = count(session.send({"op": "observe"}).ok(), "write", "object_temp") + 1
                session.send({"op": "cut", "hook": hook, "role": "object_temp", "occurrence": occurrence}).ok()
                stopped = session.send({"op": "drain"}).header
                equal(stopped["decision"], "pending", "real queued write reaches before/after pause")
                no_progress(w, direct("batch", NOOP), "model_paused")
                session.send({"op": "continue", "stop_id": stopped["stopped"]["stop_id"]}).ok()
                _, expected = w.oracle.batch([command])
                equal(session.send({"op": "drain"}).ok(), {"settled": [], "snapshot": expected}, "continued head settled once")
                noop_available(w, "batch")
                w.close()
        out.append(Case(f"C21-queue-pending-precedence-model-paused-{hook}", "T4", "E-A34/V16", paused))

    def poisoned(h: Harness) -> None:
        with h.session() as session:
            w = World(session, configuration=profile(batch_commands=1))
            command = w.request(statement="poison never admits direct work")
            for ticket in (id128(683004), id128(683003)):
                one_ticket(w, command, ticket)
            occurrence = count(session.send({"op": "observe"}).ok(), "sync_file", "object_temp") + 1
            session.send({"op": "faults", "script": [{"call": "sync_file", "role": "object_temp", "occurrence": occurrence,
                                                       "result": {"errno": 5}}]}).ok()
            result = session.send({"op": "drain"}).ok()
            check(bool(result["settled"]), "failed FIFO prefix has a terminal outcome")
            no_progress(w, direct("batch", NOOP), "poisoned")
            for item in result["settled"]:
                session.send({"op": "release-completion", "ticket": item["ticket"]}).ok()
            no_progress(w, direct("batch", NOOP), "poisoned")
            w.close()
            session.send(direct("batch", NOOP)).err("closed")
    out.append(Case("C21-queue-pending-precedence-poisoned-then-closed", "T4", "E-A34/E-A23/C25", poisoned))

    def schema(h: Harness) -> None:
        with h.session("pure") as session:
            w = World(session, configuration=profile())
            one_ticket(w, NOOP, id128(683005))
            session.misuse(frame({"op": "batch", "commands": [NOOP], "extra": True}))
            session.finish(assert_rc=False)
    out.append(Case("C21-queue-pending-keeps-schema-usage2", "T5", "E-A34/V01/V04", schema))

    def close_fifo(h: Harness) -> None:
        with h.session() as session:
            w = World(session, configuration=profile(batch_commands=1))
            command = w.request(statement="close settles without a bypass batch", idempotency_key="close-queue")
            tickets = [id128(683010), id128(683008), id128(683009)]
            for ticket in tickets:
                one_ticket(w, command, ticket)
            session.send({"op": "cancel", "ticket": tickets[0]}).ok()
            w.close()
            captured = session.send({"op": "observe"}).ok()
            events = [event for event in captured["events"] if event["kind"] == "completion" and event["ticket"] in tickets]
            equal([event["ticket"] for event in events], tickets, "close settles/explicitly fails the accepted FIFO in order")
            check(all(event["status"] in {"ok", "known_not_committed", "indeterminate"} for event in events), "every accepted ticket terminal on close")
            session.send(direct("batch", NOOP)).err("closed")
    out.append(Case("C21-queue-pending-close-settles-detached-FIFO", "T3", "E-A34/C25", close_fifo))
    return out


def oracle_controls() -> None:
    equal(direct("apply", NOOP), {"op": "apply", "command": NOOP}, "pure apply transport")
    equal(direct("batch", NOOP), {"op": "batch", "commands": [NOOP]}, "batch transport")
