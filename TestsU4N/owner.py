"""Atomic acceptance, service turn boundaries, failure fanout and serial completion."""
from __future__ import annotations

import errno
from copy import deepcopy
from functools import partial
from itertools import groupby

from TestsU4.oracle import error
from TestsU4.transport import SetupError, check, equal
from TestsU4N.binding import NOOP, RENAME, Case, Trial, disk
from TestsU4N.engine import BIG, CLOSED, alive, one, page, settled, view
from TestsU4N.host import Host
from TestsU4N.power import reopen
from TestsU4N.reference import Book

STOP = {"error": error("stopped", status="known_not_committed")}
UNAVAILABLE = {"error": error("unavailable")}
BUSY = error("busy", resource="poisoned")


def turns(t: Trial) -> None:
    with Host(t) as h:
        h.start(batch_commands=2, **BIG)
        b = Book()
        leader = b.descriptor(1)
        h.gate("write"); h.submit("leader", leader, b.sources()); h.reached()
        # [good, cancelled], [good, malformed], [good]. Skipping either
        # non-ticket at collection would combine effects in one generation.
        cmds = [b.descriptor(i) for i in range(2, 5)]
        for i, c in enumerate(cmds):
            h.submit(str(i), c, b.sources())
            if i == 0:
                h.submit("cancel", b.descriptor(14), b.sources())
                equal(h.call("cancel", id="cancel"), True, "before acceptance")
            if i == 1:
                h.submit("malformed", {"type": "noop"}, [])
        h.release()
        for k, cmd in zip(("leader", "0", "1", "2"), [leader, *cmds], strict=True):
            expected = b.commit([cmd])["results"][0]
            equal(h.answer(k), settled(expected, b.state.generation), "finite turn includes cancelled and refused entries")
        equal(h.answer("malformed"), {"refused": error("invalid")})
        equal(h.answer("cancel"), {"cancelled": True})
        alive(h, b); h.close(); b.proves(disk(h.root))


def completion(t: Trial) -> None:
    with Host(t) as h:
        h.start(**BIG)
        b = Book()
        first = b.descriptor(99)
        h.gate("write"); h.submit("first", first, b.sources()); h.reached()
        h.gate("wall", "next")
        keys = {"spec_id": "shared"}
        miss = b.miss(keys)
        stale = deepcopy(miss)
        del miss["basis"]["decision_operation"]
        failure = dict(type="semantic-failure", context=b.context("check", b"", route_captures={"id": "missing"}),
                       route="check", status=404, outcome="unknown_entry")
        group = [miss, failure, stale, miss]
        for i, cmd in enumerate(group):
            h.submit(str(i), cmd, b.sources())
        h.release(); h.reached("next")
        equal(h.answer("first"), settled(b.commit([first])["results"][0], 1))
        h.call("set", tape=[1, 1, 2, 3])
        before = h.call("status")["serial"]
        prior = set(b.selected())
        h.release("next")
        # SerialOracle's independently supplied ids are 1,2,3. The second
        # physical candidate 1 collides with the staged row before answer 2.
        result = b.commit(group)
        for i, answer in enumerate(result["results"]):
            equal(h.answer(str(i)), settled(answer, 2), "E-A80 exact serial decision at position " + str(i))
        equal(result["results"][2], {"error": error("stale_basis")}, "supplied basis never rewritten")
        equal(h.call("status")["serial"]-before, 4 + len(set(b.selected())-prior) + 1, "D06 shared namespace demand order")
        alive(h, b); h.close(); b.proves(disk(h.root))


def entropy(t: Trial) -> None:
    with Host(t) as h:
        h.start()
        b = Book(ids=[{"error": "entropy_unavailable"}, *[{"bytes": f"{41:032x}"}]*9, {"bytes": f"{42:032x}"}])
        h.gate("random", code=errno.EIO)
        c = b.request("no issue")
        h.submit("before", c, b.sources()); h.reached(); h.release()
        equal(h.answer("before"), settled(b.commit([c])["results"][0], 0), "id failure is command-local")
        alive(h, b)
        h.call("set", tape=[41])
        one(h, b, "ok", c)
        count = h.call("status")["serial"]
        h.call("set", tape=[41]*8+[42])
        answer = one(h, b, "collision", b.request("second"))
        equal(answer, {"error": error("collision_exhausted")})
        equal(h.call("status")["serial"]-count, 8, "no ninth draw or publication on collision")
        one(h, b, "next", b.request("third"))
        alive(h, b); h.close(); b.proves(disk(h.root))


def split_limit(t: Trial, n: int) -> int:
    # E-A21/E-A40: calibrate on fresh, clean turns. A refusal is not a split.
    for mib in (18, 12, 8, 7, 6, 4):
        with Host(t) as h:
            h.start(batch_commands=64, batch_retained_bytes=mib << 20)
            leader = Book()
            cmd = leader.descriptor(1)
            h.gate("write"); h.submit("leader", cmd, leader.sources())
            h.wait(lambda: "block" in h.call("status")["hit"] or h.call("ready", id="leader"), "leader write or refusal")
            if h.call("ready", id="leader"):
                equal(h.answer("leader"), {"refused": error("busy", resource="batch_retained_bytes")})
                h.close()
                break
            for i in range(n):
                book = Book()
                cmd = book.descriptor(i+2, size=15000)
                h.submit(str(i), cmd, book.sources())
            h.release()
            equal(h.answer("leader")["generation"], 1, "calibration leader committed")
            answers = [h.answer(str(i)) for i in range(n)]
            h.close()
            if all(a.get("settled", {}).get("result", {}).get("tag") == "provisioned" for a in answers):
                if len({a["generation"] for a in answers}) > 1:
                    t.probes.append(dict(split_limit_mib=mib))
                    return mib << 20
    raise SetupError("no active budget split the fully admitted service turn")


def suffix(t: Trial, failed: bool) -> None:
    # Implementation-owned charges. Exhibit, rather than predict, the exact
    # split: a nonempty accepted prefix AND suffix is required in this probe.
    # The barrier stops the first run after collection, not its predecessor.
    n = 64
    limit = split_limit(t, n)
    with Host(t) as h:
        h.start(batch_commands=64, batch_retained_bytes=limit)
        b = Book(); c = b.descriptor(1)
        h.gate("write"); h.submit("leader", c, b.sources()); h.reached()
        wanted = b.commit([c])["results"][0]
        group = []
        for i in range(n):
            w = Book()
            cmd = w.descriptor(i+2, size=15000)
            group.append(cmd); b.oracle.objects.update(w.oracle.objects)
            h.submit(str(i), cmd, w.sources())
        # The leader writes all nonempty fresh files and CURRENT; stopped
        # before the first write, so skip the remaining |fresh| writes.
        h.gate("write", "prefix", skip=len(b.selected()), code=errno.EIO if failed else 0)
        h.release(); h.reached("prefix")
        equal(h.answer("leader"), settled(wanted, 1))
        alive(h, b)
        equal(h.call("ready", id="0"), False, "first publication is blocked")
        equal(h.call("cancel", id=str(n-1)), False, "suffix already accepted")
        equal(h.call("ready", id=str(n-1)), False, "suffix neither refused nor settled")
        w = Book(); late = w.descriptor(800)
        b.oracle.objects.update(w.oracle.objects)
        h.submit("late", late, w.sources()); h.release("prefix")
        answers = [h.answer(str(i)) for i in range(n)]
        if t.plant == "wrong_suffix":
            answers[-1] = answers[0]
        late_request = {}
        if failed:
            k = sum(a == settled(STOP, 1) for a in answers)
            check(0 < k < n, "positive failed-prefix and accepted-suffix witness")
            equal(answers, [settled(STOP, 1)]*k + [settled(UNAVAILABLE, 1)]*(n-k), "N3 poison partitions FIFO exactly")
            equal(h.answer("late"), {"refused": BUSY}, "no acceptance after poison")
            late_request = h.call("submit", command=NOOP, id="later")
            if late_request == {"entered": True}:
                late_answer = h.answer("later")
                equal(late_answer, {"refused": BUSY}, "ticket refusal after poison")
                equal(h.call("cancel", id="later"), False, "refused ticket no longer cancellable")
            alive(h, b, poison=True)
        else:
            widths = [len(list(it)) for _, it in groupby(answers, key=lambda a: a.get("generation"))]
            check(len(widths) > 1, "accepted work splits into active prefixes")
            k = widths[0]
            pos = 0
            for count in widths:
                want = b.commit(group[pos:pos+count])["results"]
                equal(answers[pos:pos+count], [settled(v, b.state.generation) for v in want], "service FIFO prefix")
                pos += count
            result = b.commit([late])["results"][0]
            equal(h.answer("late"), settled(result, b.state.generation), "later arrival cannot join admitted suffix")
            alive(h, b)
        t.probes.append(dict(accepted=n, first=k, failed=failed))
        h.close(); b.proves(disk(h.root))
    reopen(t, h.root, b, RENAME)
    if failed:
        equal(late_request, {"error": BUSY}, "post-poison refusal")


def stop(t: Trial, mode: str) -> None:
    with Host(t) as h:
        h.start()
        b = Book()
        c = b.descriptor(44)
        prepared = mode == "prepare"
        h.gate("wall" if prepared else "replace")
        h.submit("pending", c, b.sources(), alone=prepared)
        h.reached()
        h.submit("waiting", NOOP, [])
        if mode == "cancel":
            equal(h.call("cancel", id="waiting"), True)
        h.call("fork", key="close", job=dict(op="close"))
        h.wait(lambda: h.call("health")["closing"], "engine closing")
        equal(h.call("done", key="close"), False, "owner not quiescent yet")
        equal(h.call("submit", id="outside", command=NOOP), CLOSED)
        equal(h.call("view"), CLOSED)
        equal(h.call(**page()), CLOSED)
        h.release()
        equal(h.answer("waiting"), {"cancelled": True} if mode == "cancel" else {"refused": CLOSED["error"]},
              "waiting submissions close without acceptance")
        if prepared:
            equal(h.answer("pending"), {"refused": CLOSED["error"]}, "close before acceptance beats prepared work")
        else:
            equal(h.answer("pending"), settled(b.commit([c])["results"][0], 1), "accepted work survives close")
        equal(h.call("join", key="close"), {})
        alive(h, b, closing=True); b.proves(disk(h.root))
    reopen(t, h.root, b, RENAME)


def failure(t: Trial, call: str) -> None:
    with Host(t) as h:
        h.start()
        b = Book(); c = b.descriptor(2)
        after = deepcopy(b); after.commit([c])
        if call == "barrier":
            h.gate("replace"); h.submit("commit", c, b.sources()); h.reached()
            h.gate("sync", "fail", code=errno.EIO); h.release()
        else:
            h.gate(call, "fail", code=errno.EIO); h.submit("commit", c, b.sources())
        h.reached("fail")
        equal(h.call("view"), view(b), "no early install, including after live replacement")
        equal(h.call("ready", id="commit"), False, "no early completion")
        h.release("fail")
        status = "indeterminate" if call in ("replace", "barrier") else "known_not_committed"
        equal(h.answer("commit"), settled({"error": error("stopped", status=status)}, 0), "S17 poison status")
        alive(h, b, poison=True); h.close()
        (after if call == "barrier" else b).proves(disk(h.root))


def cases() -> list[Case]:
    out = [Case("owner/turns", "R8,E-A77", "cancel or refusal extends collection turn", turns),
           Case("owner/completion", "R8,E-A80,D06", "stale supplied or omitted basis; incorrect id collision", completion),
           Case("owner/ids", "O9,D06,C21", "entropy failure poisons or consumes an extra candidate", entropy)]
    out.extend(Case(f"owner/prefix-{name}", "N3,E-A71,E-A77", "queued suffix overtaken, lost or misclassified",
                    partial(suffix, failed=failed)) for name, failed in (("ok", False), ("failure", True)))
    out.extend(Case(f"owner/close-{mode}", "N3,R8,C25", "accept after closing, lose accepted work or leak waiting entry",
                    partial(stop, mode=mode)) for mode in ("prepare", "commit", "cancel"))
    out.extend(Case(f"owner/fault-{call}", "S17,R8,N3", "release before barrier, wrong poison or rollback",
                    partial(failure, call=call)) for call in ("create", "stat", "sync", "close", "rename", "replace", "barrier"))
    return out
