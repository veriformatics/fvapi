"""E-A66b. One prepared transcript on native, model and pure; independent V11 oracle."""
from __future__ import annotations

import random
from collections import Counter
from copy import deepcopy
from functools import partial

from TestsU4.candidates import Candidates
from TestsU4.model import summary
from TestsU4.oracle import FOUNDER, SCHEMAS, Record, canonical, id128, rec, schema_bound
from TestsU4.transport import Harness, Session, check, equal
from TestsU4N.binding import INIT, NOOP, SEED, Case, J, Trial, config, disk, tape
from TestsU4N.reference import Book

CAP = 1 << 24
ROW = {"request", "lookup-miss", "row-update", "admit"}


def transcript(kind: str, rng: random.Random, extended: bool) -> tuple[Book, list[J]]:
    b = Book()
    req = b.request("serial", idempotency_key="repeated")
    if kind in {"replay", "close", "batch", "tight"}:
        n = {"replay": 81, "close": 81, "batch": 40, "tight": 8}[kind]
        # Distinct commands straddling the splits expose a skipped id or repeated trial.
        items = [b.request(f"fresh-{i}") if i in {38, 39, 77, 78} else req for i in range(n)]
        return b, items
    if kind == "count":
        return b, [NOOP]*(1025 if extended else 41)
    miss = b.miss({"spec_id": "same"})
    if kind == "wide39":
        del miss["basis"]["decision_operation"]
        return b, [miss]*39
    missing = b.update(id128(999), action="claim", state="being_proved")
    provision = b.descriptor(151)
    fail = dict(type="semantic-failure", context=b.context("check", b"", route_captures={"id": "missing"}),
                route="check", status=404, outcome="unknown_entry")
    if kind == "kinds39":
        # C01-C10, including locally refused commands. No challenge provisioning
        # for this draft, so it cannot add an entry or perturb the catalog.
        cand = Candidates(b)
        draft = cand.draft()
        hit = cand.lookup(draft.entry)
        issued = dict(type="issue-reference", caller_id=FOUNDER, receipt=hit["issuance"])
        group = [req, hit, miss, cand.check_answer(draft.entry), missing, cand.admit(draft), issued, fail, provision, NOOP]
        return b, group*3 + group[:9]
    check(kind == "mixed", "declared queue shape")
    # Stale miss and missing-row tickets still carry the row-class ceiling.
    # A cut after 39 *tickets* rather than 39 row-capable items would be early.
    commands = []
    for i in range(79):
        commands.append(req if i in {0, 39, 78} else rng.choice([req, missing, miss]))
        if i % 5 == 0:
            commands.append(rng.choice([NOOP, provision, fail]))
    return b, commands


def partition(commands: list[J], count: int, *, native: bool) -> list[int]:
    # P00f on V04b bounds the row snapshot itself, and the largest item
    # (row + answer + ticket and punctuation) is below 427,000. These probes
    # need no assumption about which V04c error attains the exact maximum:
    # even 8 KiB per smaller item plus 4 KiB for the envelope fits before
    # the first excluded row. Frame length, never number of tickets alone.
    row = schema_bound(Record(dict(record=rec("row-revision"), payload=SCHEMAS["row-revision"])))
    answer = schema_bound(Record(dict(record=rec("answer"), payload=SCHEMAS["answer"])))
    check(40*row > CAP and row+answer+1024 < 427000, "independent 40-row overflow witness")
    widths = []
    at = 0
    while at < len(commands):
        n = large = 0
        for cmd in commands[at:at+min(count, 1024)]:
            wide = cmd["type"] in ROW
            if native and large == 39 and wide:
                break
            large += int(wide); n += 1
        if native:
            check(large*427000 + (n-large)*8192 + 4096 <= CAP, "selected prefix upper bound")
        check(n > 0, "positive partition")
        widths.append(n)
        at += n
    return widths


def profile(kind: str, count: int, total: int) -> J:
    # E-A20 reserves each waiting ticket. For eight requests, 4 MiB leaves
    # less than a second copy: no double counting a selected prefix.
    return config(ids=tape(1, 128), temporaries=tape(1001, 320), batch_commands=count,
                  queue_commands=max(total, count), queue_retained_bytes=1<<32, batch_retained_bytes=1<<32,
                  queue_reply_bytes=1<<31, reply_bytes=(4<<20) if kind == "tight" else (1<<31))


def queue(s: Session, commands: list[J], ids: list[str]) -> None:
    for c, ticket in zip(commands, ids, strict=True):
        reply = s.send(dict(op="enqueue", command=c, ticket=ticket))
        equal(reply.header, dict(op="enqueue", decision="pending", ticket=ticket, blobs=[]), "all tickets admitted")
    for i in (1, len(ids)-1):
        equal(s.send(dict(op="cancel", ticket=ids[i])).ok(), {"state": "detached_accepted"},
              "accepted detachment preserves FIFO position")


def drain(t: Trial, s: Session, b: Book, commands: list[J], ids: list[str], widths: list[int]) -> list[J]:
    received: list[J] = []
    for width in widths:
        at = len(received)
        reply = s.send(dict(op="drain"))
        want = b.commit(commands[at:at+width])
        equal(reply.header["decision"], "ok", "accepted prefix never busy")
        got = reply.ok()
        check(0 < len(got["settled"]) <= 1024, "nonempty bounded progress")
        length = len(canonical(reply.header))
        equal(length, s.response_frames[-1]["header_bytes"], "V01 canonical complete header")
        check(length <= CAP, "header inside one frame")
        if t.plant and s.backend == "native" and not at:
            got["settled"][0]["ticket"] = ids[1]
        rows = [dict(ticket=key, result=r) for key, r in zip(ids[at:at+width], want["results"], strict=True)]
        equal([item["ticket"] for item in got["settled"]], ids[at:at+width], "longest FIFO prefix identities")
        equal(got, dict(settled=rows, snapshot=want["snapshot"]), "serial outcomes and split-dependent snapshot")
        received.extend(got["settled"])
        if len(received) < len(ids):
            waiting = ids[len(received)]
            equal(s.send(dict(op="completion", ticket=waiting)).header,
                  dict(op="completion", decision="pending", ticket=waiting, blobs=[]), "first excluded ticket untouched")
    equal(len(received), len(ids), "no ticket dropped")
    equal(s.send(dict(op="drain")).ok(), dict(settled=[], snapshot=summary(b.state)), "no duplicate settlement")
    # Hold everything through the final drain. Old terminal charges and values
    # remain those of settlement, not the last generation (E-A43).
    for row in received:
        equal(s.send(dict(op="completion", ticket=row["ticket"])).ok(), row, "retained exact completion")
    for row in (received[0], received[-1]):
        equal(s.send(dict(op="completion", ticket=row["ticket"])).ok(), row, "repeated terminal read")
        s.send({"op": "release-completion", "ticket": row["ticket"]}).ok()
        s.send(dict(op="completion", ticket=row["ticket"])).err("invalid")
    return received


def closing(t: Trial, s: Session, b: Book, commands: list[J], ids: list[str], widths: list[int]) -> list[J]:
    s.send(dict(op="close")).ok()
    wanted = []
    received = []
    for width in widths:
        at = len(received)
        result = b.commit(commands[at:at+width])
        for ticket, answer in zip(ids[at:at+width], result["results"], strict=True):
            check("result" in answer, "close fixture has all-success acknowledgments")
            wanted.append((ticket, b.state.generation, "ok"))
            received.append(dict(ticket=ticket, result=answer))
    # Close itself returns no results. Check the independently predicted queue
    # groups against every released completion, then the actual adopted store.
    if s.backend != "pure":
        events = s.send(dict(op="observe")).ok()["events"]
        observed = [(e["ticket"], e["generation"], e["status"]) for e in events if e["kind"] == "completion"]
        if t.plant and s.backend == "native":
            observed.pop()
        equal(observed, wanted, "close drains identical FIFO boundaries")
        equal(s.send(dict(op="open")).ok(), summary(b.state), "close adopted final group")
        b.served(s)
        s.send(dict(op="close")).ok()
    return received


def explicit(t: Trial, s: Session, b: Book, commands: list[J]) -> list[J]:
    if s.backend == "native":
        offered = commands[:-1] if t.plant else commands
        got = s.send(dict(op="batch", commands=offered))
        equal(got.header.get("error"), {"tag": "busy", "resource": "driver_reply"}, "explicit batch never split")
        commands = commands[:-1]
    actual = s.send(dict(op="batch", commands=commands)).ok()
    equal(actual, b.commit(commands), "explicit batch exact H on pure/model, Ubatch on native")
    return actual["results"]


def run(t: Trial, kind: str) -> None:
    rng = random.Random(SEED)
    original, commands = transcript(kind, rng, t.exhaustive)
    ids = [id128(i) for i in rng.sample(range(2000, 10000), len(commands))]
    count = 3 if kind == "tight" else 13 if kind == "count" and not t.exhaustive else 1025
    cfg = profile(kind, count, len(commands))
    harness = Harness(t.driver, t.timeout, t.evidence)
    root = t.root()
    answers = {}
    for backend in ("native", "model", "pure"):
        b = deepcopy(original)
        widths = partition(commands, count, native=backend == "native")
        t.probes.append(dict(backend=backend, widths=widths if kind != "batch" else [], seed=SEED,
                             commands=dict(Counter(c["type"] for c in commands))))
        with (t.session(root) if backend == "native" else harness.session(backend)) as s:
            s.send(cfg).ok(); equal(s.send(INIT).ok(), summary(b.state))
            b.stage_in(s)
            if kind == "batch":
                rows = explicit(t, s, b, commands)
            else:
                queue(s, commands, ids)
                handle = closing if kind == "close" else drain
                rows = handle(t, s, b, commands, ids, widths)
            if kind != "close":
                s.send(dict(op="close")).ok()
            if backend == "native":
                b.proves(disk(root))
            answers[backend] = rows
    equal(answers["pure"], answers["model"], "pure and model unchanged")
    if kind != "close":
        equal(answers["native"], answers["model"][:len(answers["native"])], "same results apart from snapshots")


SHAPES = {"replay": "reply ceiling ignored or detached suffix lost", "mixed": "count shortcut instead of type ceilings",
          "wide39": "39 widest tickets split", "kinds39": "early cut across ten command types",
          "tight": "small admitted reply arena charged twice", "count": "count bound ignored",
          "close": "close uses another prefix rule", "batch": "explicit batch split or changed E-A60 guards"}


def cases() -> list[Case]:
    return [Case("drain/"+kind, "E-A66b,E-A60,E-A43,V11", defect, partial(run, kind=kind))
            for kind, defect in SHAPES.items()]


def controls() -> dict[str, tuple[str, str, str]]:
    changes = {"close": ("lose last recorded release", "close drains identical FIFO"),
               "batch": ("send one fewer command", "explicit batch never split")}
    return {"drain/"+k: ("drain/"+k, *changes.get(k, ("duplicate a delivered ticket", "longest FIFO prefix")))
            for k in SHAPES}
