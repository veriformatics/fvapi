"""R8, C22–C25 and O9 at both holds of the reader lock."""
from __future__ import annotations

import errno
from copy import deepcopy
from functools import partial

from TestsU4.model import summary
from TestsU4.oracle import FOUNDER, MAX, blob, error, id128
from TestsU4.transport import equal
from TestsU4N.binding import NOOP, Case, J, Trial
from TestsU4N.engine import CLOSED, alive, one, page, seeded, settled, view
from TestsU4N.host import Host
from TestsU4N.reference import Book

INVALID = {"error": error("invalid")}
UNAVAILABLE = {"error": error("unavailable")}
FULL = {"error": error("busy", resource="cursor_handles")}


def more(cursor: int, limit: int = 1000, **fields: object) -> J:
    return page("rows", cursor=id128(cursor), op="continue", limit=limit, **fields)


def expect(b: Book, cid: int, start: int, n: int, cursor: int = 0) -> J:
    rows = b.rows()
    answer = dict(snapshot=summary(b.state), instance_id=id128(1), collection_id=id128(cid),
                  caller=FOUNDER, filter={}, collection="rows", total=len(rows), position=start, items=rows[start:start+n])
    equal(bool(cursor), start+n < len(rows), "oracle continuation iff more")
    if cursor:
        answer["next_cursor"] = id128(cursor)
    return answer


def tape_count(h: Host, n: int) -> None:
    equal(h.call("status")["log"].count("cursor"), n, "O9 exact outside cursor draws")


def binding(t: Trial) -> None:
    with Host(t) as h:
        h.start(cursor_lifetime_ms=10)
        b = seeded(h, 4)
        original = deepcopy(b)
        h.call("set", cursors=[41, 42, 43], mono=5)
        equal(h.call(**page(limit=3, budget=1)), expect(b, 1, 0, 1, 41), "oversize first item and required handle")
        for bad in (more(42), more(41, caller="other"), more(41, filter={"state": "queued"}),
                    dict(more(41), collection="answers")):
            equal(h.call(**bad), INVALID, "foreign context never discloses data")
        tape_count(h, 1)
        ref = b.gref
        equal(h.call("view", reference=ref), {**view(b), "object": blob(b.image.read(ref))}, "exact pinned bytes")
        one(h, b, "advance", b.descriptor(246))
        equal(h.call("view", reference=ref), {**view(b), "object": {"error": error("caller_reference")}},
              "previous generation no longer selected")
        h.call("set", mono=14)
        for handle in (42, 43):
            equal(h.call(**more(41, 2)), expect(original, 1, 1, 2, handle), "retry old root and position")
        equal(h.call(**more(41)), expect(original, 1, 1, 3), "limit not part of membership")
        h.call("set", mono=15)
        equal(h.call(**more(41)), INVALID, "expiry exactly at allocation + lifetime")
        equal(h.call(**more(42)), expect(original, 1, 3, 1), "later handles have independent expiry")
        tape_count(h, 3)
        alive(h, b, cursors=2)
        h.close(); alive(h, b, closing=True)
    with Host(t, h.root) as new:
        new.start("open")
        equal(new.call(**more(42)), INVALID, "no restart handle table")
        alive(new, b); new.close()


def collisions(t: Trial) -> None:
    with Host(t) as h:
        h.start()
        b = seeded(h, 3)
        h.call("set", cursors=[41]*10+[42])
        equal(h.call(**page(limit=1)), expect(b, 1, 0, 1, 41))
        equal(h.call(**page(limit=1)), {"error": error("collision_exhausted")}, "eight collisions no rebind")
        tape_count(h, 9)
        h.gate("cursor", code=errno.EIO)
        h.call("fork", key="candidate", job=page(limit=1))
        h.reached(); h.release()
        equal(h.call("join", key="candidate"), {"error": error("entropy_unavailable")}, "source failure")
        tape_count(h, 10)
        alive(h, b, cursors=1)
        equal(h.call(**page(limit=2)), expect(b, 2, 0, 2, 42), "resample on collision only")
        tape_count(h, 12)
        equal(h.call(**more(41)), expect(b, 1, 1, 2), "failed allocation never rebinds original")
        h.close()


def expiry(t: Trial) -> None:
    with Host(t) as h:
        h.start(cursor_handles=1, cursor_lifetime_ms=10)
        b = seeded(h, 3)
        h.call("set", mono=MAX-10, cursors=[50])
        equal(h.call(**page(limit=1)), expect(b, 1, 0, 1, 50), "last representable expiry")
        equal(h.call(**page(limit=2)), FULL, "capacity before entropy")
        h.call("set", mono=MAX-9)
        equal(h.call(**page(limit=2)), {"error": error("overflow", field="cursor_expiry")},
              "overflow precedes capacity")
        equal(h.call(**more(50)), expect(b, 1, 1, 2), "final continuation needs no expiry addition")
        h.call("set", mono=MAX)
        equal(h.call(**more(50)), INVALID, "MAX used but not exceeded")
        equal(h.call(**page()), expect(b, 2, 0, 3), "final first page at MAX")
        tape_count(h, 1); alive(h, b); h.close()


def race(t: Trial, mode: str) -> None:
    with Host(t) as h:
        h.start(cursor_handles=1 if mode == "room" else 5, cursor_lifetime_ms=10)
        b = seeded(h, 3)
        h.call("set", cursors=[41, 41, 42] if mode == "freed" else [41, 42])
        existing = mode in {"freed", "expiry"}
        if existing:
            equal(h.call(**page(limit=1)), expect(b, 1, 0, 1, 41))
        h.gate("cursor", skip=int(mode == "freed"))
        h.call("fork", key="reader", job=more(41, 1) if mode == "expiry" else page(limit=1))
        h.reached(); alive(h, b, readers=1, cursors=int(existing))
        if mode == "room":
            equal(h.call(**page(limit=2)), expect(b, 1, 0, 2, 41), "competitor can win last handle")
            wanted = FULL
        elif existing:
            h.call("set", mono=10)
            wanted = expect(b, 2, 0, 1, 41) if mode == "freed" else INVALID
        elif mode == "close":
            h.call("fork", key="stop", job=dict(op="close"))
            h.wait(lambda: h.call("health")["closing"], "closing flag")
            equal(h.call("done", key="stop"), False, "close joins existing reader")
            equal(h.call("view"), CLOSED, "no new view during close")
            equal(h.call(**page()), CLOSED, "no new page during close")
            equal(h.call("submit", id="late", command=NOOP), CLOSED, "one closing transition")
            wanted = CLOSED
        else:
            h.call("set", mono=MAX)
            wanted = {"error": error("overflow", field="cursor_expiry")}
        h.release()
        got = h.call("join", key="reader")
        if t.plant == "last_draw":
            got["next_cursor"] = id128(42)
        equal(got, wanted, "R8 deciding hold over all candidates and current epoch")
        tape_count(h, {"freed": 3, "room": 2, "expiry": 2}.get(mode, 1))
        if mode == "close":
            equal(h.call("join", key="stop"), {})
        else:
            alive(h, b, cursors=int(mode in ("freed", "room")))
            h.close()
        alive(h, b, closing=True)


def limits(t: Trial, resource: str) -> None:
    with Host(t) as h:
        bound: J = {resource: 1}
        h.start(**bound)
        b = Book()
        if resource == "cursor_bytes":
            b = seeded(h, 2)
        else:
            equal(h.call("view"), {"error": error("busy", resource=resource)}, "no free view pin")
        equal(h.call(**page(limit=1)), {"error": error("busy", resource=resource)}, "specific exhausted pool")
        tape_count(h, 0); alive(h, b); h.close()


def poison(t: Trial) -> None:
    with Host(t) as h:
        h.start()
        b = seeded(h, 4)
        h.call("set", cursors=[301, 302])
        equal(h.call(**page(limit=1)), expect(b, 1, 0, 1, 301))
        h.gate("write", code=errno.ENOSPC)
        h.submit("fail", b.descriptor(88), b.sources())
        h.reached()
        equal(h.call("view"), view(b), "no provisional view")
        h.release()
        equal(h.answer("fail"), settled({"error": error("stopped", status="known_not_committed")}, b.state.generation))
        alive(h, b, poison=True, cursors=1)
        equal(h.call("view"), UNAVAILABLE, "poison visible before answer")
        equal(h.call(**page()), UNAVAILABLE)
        equal(h.call(**page("changes", filter={"since": 0})), UNAVAILABLE)
        equal(h.call(**more(301, 1)), expect(b, 1, 1, 1, 302), "pinned cursor may finish after poison")
        equal(h.call(**more(302)), expect(b, 1, 2, 2))
        alive(h, b, poison=True, cursors=2); h.close(); alive(h, b, poison=True, closing=True)


def cases() -> list[Case]:
    out = [Case(f"cursor/race-{mode}", "R8,O9,C23", "binding before the deciding hold, leaked reader or missed close",
                partial(race, mode=mode)) for mode in ("room", "expiry", "overflow", "freed", "close")]
    out.extend(Case(f"cursor/{resource}", "C22,C23,R8", "uncharged read or wrong resource",
                    partial(limits, resource=resource)) for resource in ("cursor_bytes", "pinned_bytes"))
    out.extend([
        Case("cursor/binding", "V13,C22,C23,C24,R6", "retry rebinds context, extends expiry or follows current root", binding),
        Case("cursor/collisions", "D06,O9", "missed collision, extra demand or dropped handle", collisions),
        Case("cursor/max", "E-A22,C23", "overflow late, false final or entropy spent", expiry),
        Case("cursor/poison", "C25,R8", "new pin granted or old continuation lost after poison", poison),
    ])
    return out
