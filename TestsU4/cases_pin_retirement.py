"""E-A49: same-instance released pins vs closed/retired instance identities."""

from __future__ import annotations

import random
from typing import Any

from TestsU4.cases_diagnostic import profile
from TestsU4.crash_oracle import choose, count, observation, stopped
from TestsU4.image import Image
from TestsU4.model import World, summary
from TestsU4.oracle import FOUNDER, id128
from TestsU4.transport import Case, Harness, check, equal


def identities() -> list[str]:
    rng = random.Random(0xA49001)
    values = [id128(0), id128(2**128 - 1)] + [id128(rng.getrandbits(128)) for _ in range(16)]
    equal(len(set(values)), len(values), "fixed-seed full-width diagnostic pins are distinct")
    return values


def reject(w: World, pins: list[str], reference: dict[str, Any], tag: str) -> None:
    before, _ = observation(w.session.send({"op": "observe"})) if w.session.backend == "model" else (w.session.send({"op": "observe"}).ok(), {})
    for pin in pins:
        requests = [
            {"op": "read", "pin": pin, "collection": "rows_index", "caller": FOUNDER, "filter": {}},
            {"op": "read-object", "pin": pin, "reference": reference},
            {"op": "page", "pin": pin, "collection": "rows", "caller": FOUNDER, "filter": {}, "limit": 1, "byte_budget": 1048576},
            {"op": "release", "pin": pin},
        ]
        for request in requests:
            reply = w.session.send(request)
            reply.err(tag)
            equal(reply.bodies, {}, "rejected stale pin never emits an item or exact-object attachment")
    after = w.session.send({"op": "observe"}).ok()
    equal((after["sequence"], after["counts"], after["events"]), (before["sequence"], before["counts"], before["events"]),
          "pin rejection performs no object read, entropy, hook, completion or semantic progress")
    if "model" in before:
        equal(after["model"], before["model"], "pin rejection never substitutes or mutates a physical view")


def same_instance(h: Harness, backend: str) -> None:
    with h.session(backend) as session:
        w = World(session, configuration=profile())
        row = w.batch([w.request(statement="released pin control")])[0]["result"]["row"]
        pins = identities()
        for pin in pins:
            equal(session.send({"op": "pin", "pin": pin}).ok()["snapshot"], summary(w.state), "live pin captures this instance")
            equal(w.page(pin, "rows_index")["items"], [{"caller_id": FOUNDER, "id": row["payload"]["id"], "record": row["record"]}],
                  "positive live pin reads the committed row before release")
            session.send({"op": "release", "pin": pin}).ok()
        reject(w, pins, row["record"], "closed")
        reject(w, [id128(749999)], row["record"], "invalid")
        w.validate_reads()
        w.close()


def retired(h: Harness, transition: str, released: bool) -> None:
    with h.session() as session:
        w = World(session, configuration=profile())
        row = w.batch([w.request(statement="retired pin control")])[0]["result"]["row"]
        pins = identities()
        instances = set()
        for pin in pins:
            result = session.send({"op": "pin", "pin": pin}).ok()
            instances.add(result["instance_id"])
            equal(result["snapshot"], summary(w.state), "each old pin is genuinely bound to the acknowledged base")
            if released:
                session.send({"op": "release", "pin": pin}).ok()
        equal(len(instances), 1, "one old live instance owns every generated pin")
        if released:
            reject(w, pins, row["record"], "closed")
        if transition == "open":
            w.close()
            reject(w, pins, row["record"], "closed")
            equal(session.send({"op": "open"}).ok(), summary(w.state), "ordinary open creates a new instance over the same selected root")
        else:
            before, _ = observation(session.send({"op": "observe"}))
            occurrence = 1 + sum(event["kind"] == "phase" and event.get("hook") == "batch.staged" for event in before["events"])
            session.send({"op": "cut", "hook": "batch.staged", "occurrence": occurrence}).ok()
            paused = session.send({"op": "batch", "commands": [w.request(statement="unacknowledged successor")]})
            stop = stopped(paused, hook="batch.staged", occurrence=occurrence)
            choice = choose(paused, current="old")
            equal(choice.image.validate()["effects"], w.effect_records, "independent permitted crash choice selects the acknowledged base")
            equal(session.send({"op": "crash", "stop_id": stop["stop_id"], "persistence": choice.persistence}, choice.attachments).ok(),
                  {"stop_id": stop["stop_id"], "state": "crashed", "pending": stop["pending"], "acknowledged": paused.header["acknowledged"]},
                  "actual crash discards the old process instance rather than retaining a pin tombstone")
            reject(w, pins, row["record"], "closed")
            equal(session.send({"op": "recover"}).ok(), summary(w.state), "healthy recovery must open the actual chosen image")
            equal(Image.from_export(session.send({"op": "export"})).validate()["effects"], choice.image.validate()["effects"],
                  "recovery's view comes from selected crash bytes")
        reject(w, pins, row["record"], "invalid")
        fresh = id128(749998)
        check(fresh not in pins, "fresh pin has a distinct diagnostic spelling")
        before, _ = observation(session.send({"op": "observe"}))
        new = session.send({"op": "pin", "pin": fresh}).ok()
        check(new["instance_id"] not in instances, "successful open/recover allocates a different Store instance")
        equal(new["snapshot"], summary(w.state), "fresh pin captures the actual new root")
        equal(count(session.send({"op": "observe"}).ok(), "entropy"), count(before, "entropy"), "diagnostic pin spelling does not allocate an entropy candidate")
        equal(w.page(fresh, "rows_index")["items"], [{"caller_id": FOUNDER, "id": row["payload"]["id"], "record": row["record"]}],
              "a fresh distinct pin succeeds after every rejected stale identity")
        w.object(fresh, row["record"])
        session.send({"op": "release", "pin": fresh}).ok()
        reject(w, [fresh], row["record"], "closed")
        reject(w, pins, row["record"], "invalid")
        w.validate_reads()
        w.close()


def cases() -> list[Case]:
    return [Case(f"A49-pin-same-instance-release-{backend}", "T3", "E-A49/V05/V11/C22", lambda h, b=backend: same_instance(h, b))
            for backend in ("pure", "model")] + [
        Case(f"A49-pin-retired-{transition}-{'released' if released else 'live'}", "T4" if transition == "recover" else "T3",
             "E-A49/V05/V11/C22/C25/V16", lambda h, t=transition, r=released: retired(h, t, r))
        for transition in ("open", "recover") for released in (False, True)]


def oracle_controls() -> None:
    equal(len(identities()), 18, "seeded retirement property includes both id128 boundaries plus sixteen full-width generated identities")
    equal(identities(), identities(), "retirement property seed is reproducible")
