"""E-A24b/E-A25b: observer IDs and FIFO tickets have independent lifetimes."""

from __future__ import annotations

from typing import Any

from TestsU4.cases_diagnostic import paused_reply, profile
from TestsU4.cases_epochs import acknowledgment
from TestsU4.cases_queue import one_ticket
from TestsU4.cases_resources import batch_header
from TestsU4.crash_oracle import choose
from TestsU4.diagnostic import Transfer, normalized_observation
from TestsU4.model import World, summary
from TestsU4.oracle import id128
from TestsU4.transport import Case, Harness, Session, check, equal

TICKETS = [id128(2), id128(1)]
OBSERVE = {"op": "observe", "paged": True}


def stale(s: Session, old: Transfer) -> None:
    s.send(old.request("model", 0)).err("invalid")
    for ack in (True, False):
        s.send({"op": "diagnostic-release", "transfer_id": old.ident, "ack": ack}).err("invalid")


def fresh(s: Session, old: Transfer) -> Transfer:
    stale(s, old)
    new = Transfer.from_reply(s.send(OBSERVE), s)
    equal(new.ident, id128(int(old.ident, 16) + 1), "new descriptor has the next run-local identity")
    stale(s, old)
    equal(s.send(OBSERVE).ok(), new.start, "stale control never acknowledges or aborts a new transfer")
    s.send({"op": "diagnostic-release", "transfer_id": new.ident, "ack": True}).err("invalid")
    new.collect()
    return new


def setup(w: World) -> tuple[list[dict[str, Any]], list[dict[str, Any]]]:
    predictions = []
    acks = []
    commands = [w.request(statement="same", idempotency_key="repeat") for _ in TICKETS]
    basis = w.oracle
    for ticket, command in zip(TICKETS, commands, strict=True):
        one_ticket(w, command, ticket)
        expected, basis = batch_header(basis, [command])
        predictions.append({"settled": [{"ticket": ticket, "result": expected["result"]["results"][0]}],
                            "snapshot": expected["result"]["snapshot"]})
        acks.append({"ticket": ticket, "generation": basis.state.generation})
    equal(w.session.send({"op": "cancel", "ticket": TICKETS[0]}).ok(), {"state": "detached_accepted"}, "detached FIFO head")
    return predictions, acks


def retire(h: Harness, action: str) -> None:
    with h.session() as s:
        config = {**profile(batch_commands=1), "capture_mode": "epoch-paged"}
        w = World(s, configuration=config)
        drains, acks = setup(w)
        old = Transfer.from_reply(s.send(OBSERVE), s)
        equal(old.ident, id128(1), "initial observation id is independent of the same-spelling accepted ticket")
        old.page("model", 0, retry=True)
        s.send({"op": "drain"}).err("busy", resource="diagnostic_active")
        equal(s.send(OBSERVE).ok(), old.start, "identical retry while FIFO waits")
        if action == "close":
            w.close()
        else:
            if action == "complete":
                old.collect()
            old.release(ack=action == "complete")
        new = fresh(s, old)
        rebuilt, observed, accepted = new.observation()
        equal(accepted, [], "accepted section belongs to stopped operations only")
        if action == "close":
            equal(observed, acks, "normal close settles both tickets in FIFO order and aborts, never acknowledges, the old transfer")
            equal(new.start["after_sequence"], 0, "close does not acknowledge an event epoch")
            s.send({**config, "capture_ack": acknowledgment(new)}).ok()
            equal(s.send({"op": "open"}).ok(), drains[-1]["snapshot"], "fresh Store instance adopts the two close drains")
            later = fresh(s, new)
            equal((later.start["epoch"], later.start["after_sequence"]), (2, new.start["sequence"]), "only the new closed epoch was acknowledged")
            equal(later.observation()[1], acks, "old ticket acknowledgments stay run-wide")
            later.release()
            for ticket in TICKETS:
                s.send({"op": "completion", "ticket": ticket}).err("invalid")
        else:
            equal(observed, [], "release/abort makes no FIFO progress")
            equal({k: v for k, v in new.start.items() if k != "transfer"},
                  {k: v for k, v in old.start.items() if k != "transfer"}, "same event epoch without implicit acknowledgment")
            if action == "complete":
                equal(normalized_observation(rebuilt), normalized_observation(old.observation()[0]), "same frozen model on recapture")
            new.release()
            for ticket, expected in zip(TICKETS, drains, strict=True):
                equal(s.send({"op": "completion", "ticket": ticket}).header,
                      {"op": "completion", "decision": "pending", "ticket": ticket, "blobs": []}, "retirement left queue and reservations intact")
                equal(s.send({"op": "drain"}).ok(), expected, "first unused semantic ID and exact FIFO outcomes")
        w.close()


def handoff(h: Harness, action: str) -> None:
    with h.session() as s:
        w = World(s, configuration={**profile(batch_commands=1), "capture_mode": "epoch-paged"})
        drains, acks = setup(w)
        s.send({"op": "cut", "hook": "before.entropy", "role": "store",
                "occurrence": 1 + entropy_attempts(s)}).ok()
        pause = s.send({"op": "drain"})
        old = Transfer.from_reply(pause, s)
        equal(old.ident, id128(2), "one pre-cut capture followed by compact stop")
        old.collect()
        expanded = paused_reply(pause, old)
        pending = expanded.header["stopped"]["pending"]
        equal(pending["accepted"], TICKETS, "the stopped transfer has both tickets in arrival order")
        if action == "continue":
            equal(s.send({"op": "continue", "stop_id": 1}).ok(),
                  {"stop_id": 1, "pending": pending, "response": {"decision": "ok", "result": drains[0]}}, "only one real drain")
        else:
            choice = choose(expanded, current="old")
            equal(s.send({"op": "crash", "stop_id": 1, "persistence": choice.persistence}, choice.attachments).ok(),
                  {"stop_id": 1, "state": "crashed", "pending": pending, "acknowledged": []}, "crash closes both ticket transports")
            equal(s.send({"op": "recover"}).ok(), summary(w.state), "real chosen pre-drain base")
        new = fresh(s, old)
        equal(new.observation()[1], acks[:1] if action == "continue" else [], "diagnostic retirement never fabricates an acknowledgment")
        new.release()
        if action == "continue":
            equal(s.send({"op": "drain"}).ok(), drains[1], "suffix survives continuation")
        else:
            for ticket in TICKETS:
                s.send({"op": "completion", "ticket": ticket}).err("invalid")
        w.close()


def entropy_attempts(s: Session) -> int:
    from TestsU4.crash_oracle import count
    view = Transfer.from_reply(s.send(OBSERVE), s)
    view.collect()
    result = count(view.observation()[0].ok(), "entropy", "store")
    view.release()
    return result


def cases() -> list[Case]:
    return [Case(f"A57-id-{action}", "T4", "E-A24b/E-A25b/E-A57/V16/C25",
                 lambda h, a=action: (handoff if a in {"crash", "continue"} else retire)(h, a))
            for action in ("complete", "abort", "close", "crash", "continue")]


def oracle_controls() -> None:
    check(TICKETS == sorted(TICKETS, reverse=True) and len(set(TICKETS)) == 2, "reverse FIFO, both numeric transfer spellings occupied")
