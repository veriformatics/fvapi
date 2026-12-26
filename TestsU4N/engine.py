"""N3 + O9 service oracle. Recover the order from changes, not the task array."""
from __future__ import annotations

import random
from functools import partial
from typing import Any

from TestsU4.candidates import Candidates
from TestsU4.issue_fixture import delivery
from TestsU4.model import summary
from TestsU4.oracle import FOUNDER, error, id128, reference
from TestsU4.transport import check, equal
from TestsU4N.binding import LINK, NOOP, RENAME, SEED, Case, J, Trial, disk, tape
from TestsU4N.host import Host
from TestsU4N.power import reopen
from TestsU4N.reference import Book

INBOX = {"error": error("busy", resource="inbox")}
ENTERED = {"entered": True}
CLOSED = {"error": error("closed")}
BIG = dict(batch_retained_bytes=1<<31, queue_retained_bytes=1<<31, queue_reply_bytes=1<<31, reply_bytes=1<<31)


def page(name: str = "rows", **members: Any) -> J:
    return {"op": "page", "caller": FOUNDER, "collection": name, "filter": {}, **members}


def changes(b: Book) -> J:
    return dict(snapshot=summary(b.state), collection="changes", caller=FOUNDER, filter={"since": 0},
                rows=b.changes.copy(), last_seq=b.state.change, more=False)


def view(b: Book) -> J:
    return dict(current=b.selector().decode(), snapshot=summary(b.state))


def alive(h: Host, b: Book, *, poison: bool = False, closing: bool = False,
          waiting: int = 0, cursors: int = 0, readers: int = 0) -> None:
    selected = b.selected()
    equal(h.call("health"), dict(generation=b.state.generation, poisoned=poison, closing=closing,
            waiting=waiting, readers=readers, cursors=cursors, objects=len(selected),
            bytes=sum(map(len, selected.values())), held=len(selected)), "R8 health = live graph and reservations")


def settled(result: J, generation: int) -> J:
    return dict(settled=result, generation=generation)


def one(h: Host, b: Book, key: str, cmd: J, *, sources: list[J] | None = None,
        threshold: int = 1024, **fields: Any) -> J:
    h.submit(key, cmd, b.sources() if sources is None else sources, **fields)
    actual = h.answer(key)
    result = b.commit([cmd], threshold=threshold)["results"][0]
    equal(actual, settled(result, b.state.generation), "serial outcome for " + key)
    equal(h.call("view"), view(b), "install before release")
    return result


def seeded(h: Host, n: int) -> Book:
    """Known first id per run. The purpose of every subsequent draw is a temp."""
    b = Book(ids=tape(501, n))
    for i in range(n):
        h.call("set", tape=[501+i])
        one(h, b, f"seed{i}", b.request(f"seed-{i}"))
    return b


def wave(t: Trial, n: int, width: int, profile: str) -> None:
    # One blocked write → all n submissions wait together → finite turns.
    # They have distinct intents. C01's global change sequence identifies a
    # permutation; replay with independent entropy and group boundaries.
    rng = random.Random(SEED+n)
    with Host(t) as h:
        h.start(batch_commands=width, profile=profile, **BIG)
        b = Book()
        first = b.descriptor(117)
        h.gate("write")
        h.submit("leader", first, b.sources())
        h.reached()
        tasks: list[J] = []
        commands: dict[str, J] = {}
        for i in range(n):
            key = str(i)
            w = Book()
            c = w.request(f"caller-{i}-{rng.getrandbits(31)}", idempotency_key=f"id{i}")
            b.oracle.objects.update(w.oracle.objects)
            commands[key] = c
            tasks.append(dict(op="submit", id=key, command=c, sources=w.sources()))
        rng.shuffle(tasks)
        readers = [dict(op="view"), page("changes", filter={"since": 0})]
        got = h.call("parallel", jobs=tasks+readers)
        equal(got, [ENTERED]*n + [view(b), changes(b)], "racing readers see committed base only")
        alive(h, b, waiting=n)
        equal(h.call("cancel", id="leader"), False, "accepted leader cannot cancel")
        equal(h.call("ready", id="leader"), False, "blocked write precedes settlement")
        h.release()
        first_result = b.commit([first])["results"][0]
        equal(h.answer("leader"), settled(first_result, 1), "leader installed")
        roots = [view(b)]
        pages = [changes(b)]
        # These independent jobs can linearize anywhere from leader to last root.
        for i, reader in enumerate(readers*2):
            h.call("fork", key=str(i), job=reader)
        answers = h.call("parallel", jobs=[dict(op="answer", id=str(i)) for i in range(n)])
        if t.plant == "swap_rows":
            answers[0], answers[1] = answers[1], answers[0]
        check(all(a.get("settled", {}).get("result", {}).get("tag") == "created" for a in answers),
              f"every caller settled once: {[a for a in answers if 'result' not in a.get('settled', {})][:2]}")
        order = sorted(range(n), key=lambda i: answers[i]["settled"]["result"]["row"]["payload"]["seq"])
        t.probes.append(dict(seed=SEED+n, n=n, width=width, order=order))
        prior = set(b.selected())
        draws = 3 + len(prior) + 1  # instance, genesis, CURRENT; leader fresh set + CURRENT
        for start in range(0, n, width):
            group = order[start:start+width]
            b.oracle.ids = tape(draws+1, len(group)); b.oracle.position = 0
            wanted = b.commit([commands[str(i)] for i in group])
            for i, result in zip(group, wanted["results"], strict=True):
                equal(answers[i], settled(result, b.state.generation), f"N3 serial caller {i}")
            fresh = set(b.selected())
            draws += len(group) + len(fresh-prior) + 1
            prior = fresh
            roots.append(view(b)); pages.append(changes(b))
        for i in range(4):
            v = h.call("join", key=str(i))
            check(v in (pages if i % 2 else roots), f"reader {i} is a whole serial root")
        equal(h.call("status")["serial"], draws, "O9 one draw per semantic id and fresh file")
        equal(h.call("view"), view(b), "exact CURRENT, not generation alone")
        equal(h.call(**readers[1]), changes(b), "entire ordered stream")
        alive(h, b)
        h.close(); alive(h, b, closing=True)
        b.proves(disk(h.root))
    reopen(t, h.root, b, profile, deep=True)


def controls(t: Trial) -> None:
    with Host(t) as h:
        for settings in (dict(batch_commands=0), dict(queue_commands=1, batch_commands=2), dict(cursor_handles=0),
                         dict(tail_operations=0), dict(queue_retained_bytes=1)):
            h.start("init", RENAME, want={"error": error("invalid")}, **settings)
            equal(h.call("status")["log"], [], "invalid settings before any Outside call")
        check(not h.root.exists(), "no provisioning under invalid limits")
        h.start()
        h.start("open", want={"error": error("store_locked")})
        b = Book()
        alive(h, b)
        h.close()
        equal(h.call("view"), CLOSED, "no post-close pin")
        equal(h.call(**page()), CLOSED, "no post-close page")
        equal(h.call("submit", id="late", command=NOOP), CLOSED, "no post-close submission")


def inbox(t: Trial, by_bytes: bool) -> None:
    with Host(t) as h:
        b = Book()
        c = b.descriptor(1)
        charge = h.call("status")["serial"]
        equal(charge, 0, "no early allocation")
        # Engine.chargeOf is the public owner-defined metric; equality must fit.
        with Host(t) as meter:
            meter.start()
            charge = meter.call("charge", command=c, sources=b.sources())
            meter.close()
        check(charge > 1, "nontrivial retained input")
        h.start(entries=16 if by_bytes else 1, capacity=charge if by_bytes else 1<<25)
        h.gate("write")
        h.submit("held", c, b.sources(), alone=True, now=0, generation=0, current=b.selector().decode())
        h.reached()
        alive(h, b, waiting=1)
        equal(h.call("submit", id="overflow", command=NOOP), INBOX, "alone owns charge through run")
        h.release()
        equal(h.answer("held"), settled(b.commit([c])["results"][0], 1))
        h.wait(lambda: h.call("health")["waiting"] == 0, "alone release")
        alive(h, b)
        one(h, b, "fits", c)
        if by_bytes:
            with Host(t) as below:
                below.start(capacity=charge-1)
                equal(below.call("submit", id="one-less", command=c, sources=b.sources()), INBOX, "inbox charge-1")
                alive(below, Book()); below.close()
        h.close()


def sources(t: Trial) -> None:
    with Host(t) as h:
        h.start(batch_commands=3)
        b = Book()
        lead = b.descriptor(101)
        h.gate("write"); h.submit("a", lead, b.sources()); h.reached()
        # A provisional source cannot satisfy its neighbour, even on the same turn.
        w = Book(); c = w.descriptor(102)
        b.oracle.objects.update(w.oracle.objects)
        h.submit("whole", c, w.sources())
        h.submit("missing", c, [])
        h.submit("partial", c, [s for s in w.sources() if s["kind"] != "blob"])
        h.submit("malformed", {"type": "noop"}, [])
        h.submit("cancel", c, w.sources())
        equal(h.call("cancel", id="cancel"), True, "waiting cancel succeeds")
        h.release()
        for key, cmd in (("a", lead), ("whole", c)):
            equal(h.answer(key), settled(b.commit([cmd])["results"][0], b.state.generation))
        for key in ("missing", "partial", "malformed"):
            equal(h.answer(key), dict(refused=error("invalid" if key == "malformed" else "caller_reference")),
                  "whole submission, transport checked before acceptance")
            equal(h.call("cancel", id=key), False, "refusal cannot turn into cancellation")
        equal(h.answer("cancel"), {"cancelled": True})
        one(h, b, "inherited", c, sources=[])
        # Retained records are exact (kind+length); same hash alone is insufficient.
        ref = c["record"]
        for key, bad in (("length", dict(ref, bytes=ref["bytes"]+1)), ("kind", dict(ref, kind="verification-profile"))):
            h.submit(key, dict(c, record=bad), [])
            equal(h.answer(key), {"refused": error("caller_reference")}, "reference identity includes " + key)
        alive(h, b)
        h.close()
        b.proves(disk(h.root))


def singleton(t: Trial) -> None:
    with Host(t) as h:
        h.start(**BIG)
        b = Book()
        cand = Candidates(b)
        profile, challenge = cand.descriptors()
        one(h, b, "p", dict(type="provision", caller_id=FOUNDER, record=profile))
        provision = dict(type="provision", caller_id=FOUNDER, record=challenge)
        h.gate("write"); h.submit("before", provision, b.sources()); h.reached()
        b_expected = b.commit([provision])
        admit = cand.admit(cand.draft())
        h.submit("admit", admit, b.sources(), alone=True, generation=2, now=0, current=b.selector().decode())
        after = b.descriptor(68)
        h.submit("after", after, b.sources())
        h.release()
        equal(h.answer("before"), settled(b_expected["results"][0], 2))
        for key, cmd in (("admit", admit), ("after", after)):
            result = b.commit([cmd])["results"][0]
            equal(h.answer(key), settled(result, b.state.generation), "alone preparation binds actual prior generation")
        h.submit("under", NOOP, [], alone=True, charge=1)
        equal(h.answer("under"), {"refused": INBOX["error"]}, "over declared charge")
        h.submit("prepare", NOOP, [], alone=True, fail=error("stale_basis"))
        equal(h.answer("prepare"), {"refused": error("stale_basis")}, "builder refusal")
        one(h, b, "fence", NOOP, sources=[])
        alive(h, b); h.close(); b.proves(disk(h.root))


def clocks(t: Trial) -> None:
    with Host(t) as h:
        h.call("set", wall=70); h.start()
        high = 70
        rng = random.Random(SEED)
        for now in [0, 71, 1, *[rng.randrange(200) for _ in range(20)]]:
            h.call("set", wall=now)
            high = max(now, high)
            equal(h.call("now"), high, "wall floor at prior answer")
        b = Book(clock=70)
        b.clock = high
        one(h, b, "later", b.descriptor(43), alone=True, now=high, generation=0)
        h.close()
    with Host(t, h.root) as h2:
        h2.call("set", wall=1); h2.start("open")
        equal(h2.call("now"), high, "adopted created_ms floor")
        alive(h2, b); h2.close()


def tail(t: Trial) -> None:
    with Host(t) as h:
        h.start()
        b = Book()
        for i in range(3):
            one(h, b, str(i), b.descriptor(i))
        h.close()
    with Host(t, h.root) as h2:
        h2.start("open", tail_operations=1)
        old = disk(h.root)
        one(h2, b, "inert", NOOP, sources=[], threshold=1)
        equal(disk(h.root), old, "E-A70 no checkpoint on read or noop")
        one(h2, b, "cross", b.descriptor(8), threshold=1)
        alive(h2, b); h2.close(); b.proves(disk(h.root))


def kinds(t: Trial, *, include: bool = False) -> None:
    # Every C-tag, including the caller's own audit exception (E-A80/E-A81).
    # All candidates are fixture bytes, not a claim about a real admission.
    with Host(t) as h:
        h.start(**BIG)
        b = Book(ids=tape(501, 5)); cand = Candidates(b)
        profile, challenge = cand.descriptors()
        for ref in (profile, challenge):
            one(h, b, ref["kind"], dict(type="provision", caller_id=FOUNDER, record=ref))
        h.call("set", tape=[501])
        request = b.request("request", idempotency_key="key")
        one(h, b, "request", request)
        retained = reference("request-record", b.state.audits[-1])
        row = id128(501)
        one(h, b, "claim", b.update(row, action="claim", state="being_proved"))
        one(h, b, "replay", request)
        draft = cand.draft()
        one(h, b, "admit", cand.admit(draft), alone=True, now=0, generation=b.state.generation,
            current=b.selector().decode())
        issue = dict(type="issue-reference", caller_id=FOUNDER, receipt=delivery(b, retained, draft.entry, profile))
        one(h, b, "issue", issue)
        equal(one(h, b, "duplicate", issue), {"error": error("duplicate")})
        for i, prepare in enumerate((cand.lookup, cand.check_answer), 502):
            h.call("set", tape=[i])
            cmd = prepare(draft.entry)
            # E-A80: the pre-entropy receipt names the exact audit that this
            # command creates. It is not an explicit or previously stored source.
            receipt = b.oracle.supplied(cmd["issuance"])
            del cmd["basis"]["decision_operation"]
            src = [x for x in b.sources() if include or x["kind"] != "request-record"]
            check(receipt["request"] not in [audit["record"] for audit in b.audits], "new own audit")
            one(h, b, f"answer{i}", cmd, sources=src)
        h.call("set", tape=[504, 505])
        one(h, b, "miss", b.miss({"spec_id": "fresh"}))
        failure = dict(type="semantic-failure", context=b.context("check", b"", route_captures={"id": "missing"}),
                       route="check", status=404, outcome="unknown_entry")
        one(h, b, "semantic", failure)
        one(h, b, "noop", NOOP, sources=[])
        alive(h, b); h.close(); b.proves(disk(h.root))
    reopen(t, h.root, b, RENAME, deep=True)


def own_audit(t: Trial, *, check_answer: bool, omitted_basis: bool, include: bool) -> None:
    with Host(t) as h:
        h.start(**BIG)
        b = Book(ids=tape(502, 2))
        cand = Candidates(b)
        for item in cand.descriptors():
            one(h, b, item["kind"], dict(type="provision", caller_id=FOUNDER, record=item))
        draft = cand.draft()
        one(h, b, "admit", cand.admit(draft), alone=True)
        h.call("set", tape=[502])
        start = len(b.sources())
        cmd = (cand.check_answer if check_answer else cand.lookup)(draft.entry)
        if omitted_basis:
            del cmd["basis"]["decision_operation"]
        src = [x for x in b.sources()[start:] if x["kind"] != "request-record" or include]
        h.submit("trial", cmd, src)
        received = h.answer("trial")
        actual = h.call("health")
        expected = b.commit([cmd])
        receipt = b.oracle.supplied(cmd["issuance"])
        equal(receipt["request"], expected["effects"][0]["request"], "P17 names exactly this operation's audit")
        check("answer" not in receipt, "not E-A81's deferred U10 answer-bound path")
        t.probes.append(dict(basis=cmd["basis"], request=receipt["request"], supplied=include,
                             sources=[s["kind"] for s in src], health=actual, answer=received))
        h.close()
        equal(received, settled(expected["results"][0], 4), "R8 own P11 under P17")
        b.proves(disk(h.root))


def cases() -> list[Case]:
    out = [Case(f"engine/wave-{n}-{width}", "N3,R8,O9,E-A77", "nonserial answers, torn page or stale CURRENT",
                partial(wave, n=n, width=width, profile=profile))
           for n, width, profile in ((1, 1, RENAME), (3, 2, LINK), (8, 8, RENAME), (17, 6, LINK), (64, 8, RENAME))]
    for check_answer, tag in ((False, "C02"), (True, "C04")):
        for omitted, basis in ((False, "full"), (True, "open")):
            for include, src in ((True, "staged"), (False, "own")):
                out.append(Case(f"engine/audit/{tag}/{basis}/{src}", f"R8,E-A80,{tag},P17",
                                "own generated audit treated as required external source",
                                partial(own_audit, check_answer=check_answer, omitted_basis=omitted, include=include)))
    out.extend([
        Case("engine/full-sources", "R8,C01-C10,E-A80", "wrong serial effects with explicit audit sources", partial(kinds, include=True)),
        Case("engine/all-kinds", "R8,C01-C10,E-A80", "incomplete domain, own-audit source or serial receipt drift", kinds),
        Case("engine/config", "R8,C20,C25", "invalid profile touched storage, same-process duplicate acquired LOCK", controls),
        Case("engine/inbox-entries", "R8,E-A77", "singleton releases its entry too early", partial(inbox, by_bytes=False)),
        Case("engine/inbox-bytes", "R8,E-A77", "inbox ignores bytes, rejects equality or leaks charge", partial(inbox, by_bytes=True)),
        Case("engine/sources", "R8,E-A77", "cross-ticket loan, alias, reviving cancellation or refusal", sources),
        Case("engine/alone", "R8,E-A81,C06", "preparing admission on wrong root or overtaking prior work", singleton),
        Case("engine/time", "R8", "time regression or lost persisted floor", clocks),
        Case("engine/tail", "R9,E-A70", "write limit used at startup, or checkpoint on no-op", tail),
    ])
    return out
