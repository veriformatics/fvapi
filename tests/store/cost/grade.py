#!/usr/bin/env python3
"""The growth grade of the store (contract docs/contracts/U4B-cost.md § 4): does a frame cost more once an old history lies behind it?
One play = one store that grows along PATH, commits of one fixed mix of commands; after each stretch its streams are brought to one place
of their directory leaves (the authority before each try), then every kind of frame runs on rows, entries + objects older than all of it:
what walks a history from its newest end walks all of it.
  work    the driver's user-mode instructions from a frame to its rest (perf_event_open: sudo); neither load nor a cold cache moves them
  memory  the most a frame holds beyond its input ("peak") + what it leaves behind ("kept"), in requested bytes (fresh-observe.py: sudo)
          Of a place's tries the cheaper half counts (its mean): right after growth an allocator searches longer; "all" = the grade of the
          mean of all tries, beside it, for what the settled half hides. A child of a directory node that a frame writes costs what the two
          places of a stop tell, where only the leaves differ (the engine's own figure = bars.py's K-child): in the work at most CHILD, a grade
          of its own; the memory is read with its children, so a generation of a frame that writes nodes may add twice the bar there + in the
          work. What is left at the second place is fitted over the stops of all seeds, for each position of a round on its own (a label with
          many positions prints its worst one):
            a + d·log2(operations) + e·log2(generations) + b·operations + g·generations, none of the four below zero
          d, e = the depth of ordered maps; b + g = what a walk or a copy adds for each operation, each generation of history. b, and g, may
          go as far from the best fit as SURE lets the squares left over grow: that range under the bar = pass, above it = FAIL, else OPEN.
          A screen, no bound: the range is an engineering tolerance (few seeds, stops of one seed depend on each other), and logs can take up
          a part of a line that a saturating cost runs beside. So each last stretch is also read raw, all tries, no fit: "look" = in every
          seed the cost rose there by more than children + bars explain; that needs a cause (the log part is still in it), or it is a walk.
  many    batches of 64, 128, 256 equal commands, then as many tickets: the share of the largest one's work that grows with the square; also
          one command each with so many targets ("wide") | on a request with twice so many attempts ("tall").
Every reply must be the registered one, in number + order. rc 1 = a FAIL or an OPEN.
usage: grade.py PROBE BLIND work | memory | many [--seeds N] [--tries N] [--jobs N] [--kinds REGEX] [--path NxM,..] [--mix KIND,..] [--record FILE]
                [--all]
       grade.py PROBE BLIND work | memory | many --again FILE [--all]   (the grades of a record)
--kinds: the KINDS that REGEX finds; those of MORE by their whole name alone. --mix: the history's commits of many commands consist of these kinds
instead: a walk of the entries, one operation in 16 of the usual mix, lies under the bar there and far above it in a history of admissions; "deep" =
one row's attempts. The pages are left out of such a run: their members are what grows.
--over FILE (work): FILE = the record of another program over the same seeds, path + kinds; what is graded is what each frame costs beyond it.
PROBE = fvapi-store-active-probe; FVAPI_PROBE_BARE=1 leaves of it the shipped serve loop, a refill of its id tape + the engine's rest; the
allocator runs as in the service (bars.py: SERVICE). The defaults = the graded run of `work`: ≈ 40 GB, 2 h."""

from __future__ import annotations

import argparse
import copy
import ctypes
import hashlib
import importlib
import itertools
import json
import math
import multiprocessing
import os
import re
import statistics
import struct
import subprocess
import sys
import tempfile
import time
import traceback
from collections import Counter, deque
from collections.abc import Callable
from concurrent.futures import ProcessPoolExecutor
from functools import partial
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent / "model")]
work = importlib.import_module("active-work")
SERVICE = importlib.import_module("bars").SERVICE

# Commits, commands in each: first as much as fills every index part, then generations alone + operations alone in turn (`route`). Before
# each place of a stop come some 400 commits of one command more, before each try some 90: they bring the streams, then the authority, to
# that place of the last directory leaf.
PATH = ((520, 64), (4000, 1), (800, 64), (8000, 1), (1600, 64), (16000, 1), (1600, 64), (16000, 1), (1600, 64), (16000, 1), (2400, 64), (24000, 1))
WIDTH = 128  # children that a directory node lists
PLACES = (80, 8)  # blocks in that leaf (a try adds 36): what a child costs is the difference; the rest is read at the second, where the heap has settled
WARM = 10  # rounds before the first stop that nobody reads: they fill the pages with rows of the measured kind
BARS = {"work": 4.0, "peak": 1.0, "kept": 1.0}  # for one operation or generation more: 4 instructions = 1 ms of CPU at the contract's 730,000
NAMES = {"work": 600.0, "peak": 64.0, "kept": 64.0}  # a collection's first page finds its members once (C7)
ENTRY = 32  # an entry of the catalog is one operation in 16; its first page sorts them: so many times a name's bar
LETS = 6  # the tick that ends a round's cursors lets go what six first pages found (`read`), a cell for each member: one frame's bar for each
SQUARE = 0.05
CHILD = 16_000  # instructions for a child of a directory node that a frame writes: 13,890 to 14,153 as built, in every frame that writes one
SURE = 2.12  # of the noise that the fit leaves: Student's t at 16 degrees of freedom lent the number, no coverage is claimed with it
BATCHES = (64, 128, 256)
KINDS = {
    "request": "created", "keyed": "created", "same": "replay", "miss": "answer", "coal": "answer", "claim": "updated", "decline": "updated",
    "release": "updated", "resolve": "updated", "closing": "admitted", "admit": "admitted", "revise": "admitted", "hit": "answer",
    "check": "answer", "issue": "issued", "provision": "provisioned", "kept": "provisioned", "semantic": "recorded_failure", "noop": "noop",
    "absent": "!corrupt", "stale": "!stale_basis", "conflict": "!revision_conflict", "nobody": "!missing_row", "unknown": "!missing_entry",
    "twice": "!duplicate"}
MORE = {  # refusals of four depths (form, the row's attempts, what the command names, what it would make); an answer whose basis lies ever
    # further back (a history without admissions: they end a basis); one admission of ever more targets, one claim over ever more attempts
    "badform": "!invalid", "refuse": "!invalid", "badref": "!caller_reference", "mismatch": "!caller_reference", "behind": "answer",
    "wide": "admitted", "tall": "updated"}
ONES = ("wide", "tall")  # kinds of `many`: the size = that of one command, not their number
UPDATES = ("claim", "decline", "release", "closing", "resolve")  # each takes a row of its own
MIX = ("request", "miss", "claim", "hit", "keyed", "coal", "issue", "admit",
       "request", "miss", "release", "check", "keyed", "hit", "semantic", "provision")
SPARE = 16  # rows the first commits claim
TAPE = 64  # cursors that one round of pages may draw
LIFETIME = 1000  # theirs, in ms
UPPER = 1.08  # leaf children that a child of a higher node counts for: its text is as much longer (kind, counts, bytes)
Command = tuple[dict[str, Any], dict[str, Any]]


# ---- the counter (its own process, as root)

def count(pid: int) -> int:
    """Answers each line on stdin with the user-mode instructions of the process so far, over all its threads."""
    libc = ctypes.CDLL(None, use_errno=True)
    # perf_event_attr, first version: hardware instructions, read with the times enabled + running; inherited, pinned, user mode.
    attr = struct.pack("<IIQQQQQIIQ", 0, 64, 1, 0, 0, 3, 1 << 1 | 1 << 2 | 1 << 5 | 1 << 6, 0, 0, 0)
    counters = []
    for thread in os.listdir(f"/proc/{pid}/task"):
        fd = libc.syscall(298, attr, int(thread), -1, -1, 8)
        if fd < 0:
            print(f"perf_event_open: {os.strerror(ctypes.get_errno())}", file=sys.stderr)
            return 1
        counters.append(fd)
    for _ in sys.stdin:
        total = 0
        for fd in counters:
            value, enabled, running = struct.unpack("<QQQ", os.read(fd, 24))
            if enabled != running:
                return 1
            total += value
        print(total, flush=True)
    return 0


def written(blocks: int) -> float:
    """The children of the nodes that the append of a stream's last block wrote: its leaf, the last node of each level above."""
    said, nodes = float((blocks - 1) % WIDTH + 1), math.ceil(blocks / WIDTH)
    while nodes > 1:
        said, nodes = said + UPPER * ((nodes - 1) % WIDTH + 1), math.ceil(nodes / WIDTH)
    return said


class Meter:
    def __init__(self, pid: int) -> None:
        self.pid = pid
        self.process = subprocess.Popen(["sudo", "-n", sys.executable, "-I", __file__, "--count", str(pid)],
                                        stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)

    def read(self) -> int:
        assert self.process.stdin is not None and self.process.stdout is not None
        self.process.stdin.write("\n")
        self.process.stdin.flush()
        return int(self.process.stdout.readline())

    def rest(self) -> int:
        """The count once the driver waits for its next frame."""
        last, end = -1, time.monotonic() + 600
        while time.monotonic() < end:
            now = self.read()
            state = Path(f"/proc/{self.pid}/stat").read_text().rpartition(")")[2].split()[0]
            if now == last and state == "S":
                return now
            last = now
            time.sleep(0.001)
        raise SystemExit("grade: the driver does not come to rest")

    def close(self) -> None:
        assert self.process.stdin is not None
        self.process.stdin.close()
        if self.process.wait(timeout=60):
            raise SystemExit("grade: a counter was not on its processor all the time")


# ---- one store

class Grown(work.Scene):
    """Where a key lies in its index part (a list of up to 1,024 items) costs more than the whole tree above it. So that it costs the same
    after every stretch, the keys ascend first part < measured frames < history; each measured one lies before the ones measured earlier."""

    def __init__(self, ctx: Any, exe: Path, seed: int, uses: int, mix: tuple[str, ...] = MIX) -> None:
        self.mix, self.past = MIX, dict[str, Any]()
        self.history, self.known, self.low, self.uses = False, dict[str, dict[str, Any]](), 1 << 60, uses
        self.blocks, self.frames, self.noting, self.shared, self.age = Counter[str](), list[list[Any]](), False, False, 0
        super().__init__(ctx, exe, False, False, {"cursor_lifetime_ms": LIFETIME, **dict.fromkeys(
            ("tail_operations", "pinned_bytes", "cursor_bytes", "cursor_handles"), ctx.oracle.MAX)}, "pure", seed)
        self.label = ""
        self.taken, self.tall = deque[dict[str, Any]](), dict[int, dict[str, Any]]()
        self.first()
        self.mix = mix

    def config(self) -> dict[str, Any]:
        cfg = super().config()
        cfg["entropy"]["ids"] = [{"bytes": format(self.epoch << 11 | i, "032x")} for i in range(1024)]
        cfg["entropy"]["cursors"] = cfg["entropy"]["cursors"][:TAPE]
        return cfg

    def key(self) -> str:
        """64 digits: a measured frame's own, or the history's, in no order."""
        self.serial += 1
        if self.cheap:
            return "f" + hashlib.sha256(str(self.serial).encode()).hexdigest()[1:]
        self.low -= 1
        return format(self.low, "064x")

    def first(self) -> None:
        """What the measured frames ask for: rows, entries, a retained request, keys."""
        w, uses = self.w, self.uses
        facts, digest = self.catalog(), lambda i: {"statement_digest": "sd1:" + format(i, "064x")}
        self.batch([self.entry_of("e0", 1), self.entry_of("e1", 1)])
        makes = [lambda: self.make("same"), *(partial(self.said, f"old {i}") for i in range(4 * uses + 1 + SPARE)),
                 *(partial(self.again, digest(i)) for i in range(uses + 1))]
        for i in range(0, len(makes), 256):
            self.refill()
            self.batch([make() for make in makes[i:i + 256]])
        lost, rows = [row for row in self.rows if row["miss"]], [row for row in self.rows if not row["miss"]][-4 * uses - 1 - SPARE:]
        self.old, self.lost, self.plain = rows[4 * uses], digest(0), deque(rows[-SPARE:])
        self.targets = {kind: deque(rows[i:4 * uses:4]) for i, kind in enumerate(UPDATES[:4])} | {"resolve": deque(lost[1:])}
        self.batch([self.claim(row) for row in (self.old, *self.targets["release"])])
        self.entry, self.revised = self.entries
        self.entries = [self.entry]
        self.issued = self.make("issue")
        self.batch([self.issued])
        self.known = {row["id"]: row for row in self.rows}
        self.challenge = w.oracle.objects[("challenge", facts.challenge_ref["sha256"])]
        self.models = {"hit": facts.lookup(self.entry), "check": facts.check_answer(self.entry), "semantic": self.semantic()[0]}
        for route in ("request", "lookup", "claim", "release"):
            self.context(route)
        self.line, self.history = self.fresh(), True
        self.grow_by(1, len(MIX))
        self.shared = True  # what the history's commands share is in the store from here on
        self.past = self.line.basis(self.w.state.store_id)

    def tell(self, header: dict[str, Any]) -> None:
        """A frame of the probe itself: no answer."""
        self.session.process.stdin.write(self.ctx.transport.frame(header))

    def rest(self) -> None:
        """What the engine does between two turns: it keeps the live closure alone. What is staged + not stored goes too."""
        self.tell({"op": "rest"})

    def refill(self, number: int = 1024) -> None:
        """New tapes of ids + cursors: every command checks what is left of them (the pure backend; a service draws an id when it needs it)."""
        if self.shared:
            self.rest()
        self.epoch, self.ids = self.epoch + 1, number
        self.low -= number
        start = self.epoch << 11 if not self.history else 15 << 124 | self.random.getrandbits(80) << 40 | self.epoch << 11 if self.cheap else self.low
        ids = [format(start + i, "032x") for i in range(number)]
        if self.cheap:  # a history's rows in no order
            ids = [value[0] + hashlib.sha256(value.encode()).hexdigest()[:31] for value in ids]
        self.tell({"op": "refill", "ids": ids, "cursors": [format(13 << 124 | self.epoch << 11 | i, "032x") for i in range(TAPE)]})

    def follow(self, snapshot: dict[str, Any], ran: list[dict[str, Any]], outcomes: list[dict[str, Any]]) -> None:
        state, touched = self.w.state, 0.0
        for stream, before, after in (("authority", state.operation, "last_operation"), ("requests", state.request, "last_request"),
                                      ("answers", state.answer, "last_answer"), ("changes", state.change, "last_change_seq")):
            if snapshot[after] > before:
                self.blocks[stream] += 1
                touched += written(self.blocks[stream])
        if self.noting:
            self.frames[-1][5] = touched
        if not self.history:
            super().follow(snapshot, ran, outcomes)
            return
        super().follow(snapshot, [], [])
        for result in (item.get("result", {}) for item in outcomes):
            payload = result.get("row", {}).get("payload", {"id": ""})
            if (row := self.known.get(payload["id"])) is not None:
                row.update(revision=payload["revision"], next=payload["revision"], state=payload["state"])
            elif result.get("tag") == "created" and self.cheap:
                self.plain.append({"id": payload["id"], "miss": False, "next": 1, "events": 0, "number": 0, "state": "queued"})

    # ---- commands

    def provided(self, new: bool) -> Command:
        record = self.w.stage_record("challenge", {**self.challenge, "provisioned_ms": self.serial} if new else self.challenge)
        self.line.ran(new)
        return {"type": "provision", "caller_id": self.w.founder, "record": record}, {}

    def based(self, command: dict[str, Any]) -> Command:
        """The command on the basis of its place."""
        command = {**command, "basis": self.line.basis(self.w.state.store_id)}
        if "expected_catalog_revision" in command:
            command["expected_catalog_revision"] = self.line.catalog
        self.line.ran(True)
        return command, {}

    def entry_of(self, identity: str, revision: int, row: dict[str, Any] | None = None) -> Command:
        """An admission of one target, all its index keys of this place."""
        facts, state = self.catalog(), self.w.state
        fixture: Any = importlib.import_module("TestsU4.candidates")
        target = {**fixture.target("s" + self.key()[:16]), "statement_digest": "sd1:" + self.key()}
        subject, hashed, now, state.generation = self.key(), fixture.sha, state.generation, self.line.generation
        fixture.sha = lambda _: subject  # the one digest that a draft computes: of its artifact, which no blob holds
        try:
            draft = facts.draft(identity, revision, targets=[target])
        finally:
            fixture.sha, state.generation = hashed, now
        self.line.ran(True, True)
        return facts.admit(draft, row=row), {"draft": draft.entry}

    def light(self, kind: str) -> Command:
        """A command of the history: the contexts are shared, keys + rows its own."""
        self.serial += 1
        if kind == "deep":
            return self.claim(self.old)
        if kind == "claim":
            self.taken.append(self.plain.popleft())
            return self.claim(self.taken[-1])
        if kind == "release":
            return self.update(self.taken.popleft(), "release", "queued")
        if kind == "admit":
            return self.entry_of("e" + self.key()[:16], 1)
        if kind == "provision":
            return self.provided(True)
        if kind in self.models:
            return self.based(self.models[kind])
        if kind in ("miss", "coal"):
            keys = self.lost if kind == "coal" else {"statement_digest": "sd1:" + self.key()}
            return self.based({"type": "lookup-miss", "context": self.context("lookup"), "keys": keys, "expected_catalog_revision": 0})
        if kind in ("request", "keyed"):
            self.line.ran(True)
            key = {"idempotency_key": self.key()} if kind == "keyed" else {}
            return {"type": "request", "context": self.context("request"), "statement": "s", **key}, {}
        return self.make(kind)

    def whole(self, kind: str) -> Command:
        """A command on the first part; what it names besides is its own."""
        w, facts = self.w, self.catalog()
        self.serial += 1
        row = self.targets[kind].popleft() if kind in UPDATES else self.old
        if kind in ("request", "keyed"):
            return self.said(f"new {self.serial}", **({"idempotency_key": self.key()} if kind == "keyed" else {}))
        if kind in ("miss", "coal"):
            return self.again(self.lost if kind == "coal" else {"statement_digest": "sd1:" + self.key()})
        if kind == "claim":
            return self.claim(row)
        if kind == "decline":
            return self.update(row, "decline", "declined", reason="r")
        if kind == "release":
            return self.update(row, "release", "queued")
        if kind == "resolve":
            return self.resolution(row, "r")
        if kind == "admit":
            return self.entry_of("e" + self.key()[-16:], 1)
        if kind == "closing":
            return self.entry_of("e" + self.key()[-16:], 1, {"id": row["id"], "expected_revision": row["next"]})
        if kind == "revise":
            command, note = self.entry_of(self.revised["id"], self.revised["revision"] + 1)
            self.revised = note["draft"]
            return command, note
        if kind == "check":
            return self.based(facts.check_answer(self.entry))
        if kind == "semantic":
            return self.semantic()
        if kind in ("provision", "kept"):
            return self.provided(kind == "provision")
        if kind in ("hit", "stale", "unknown"):
            command, note = self.based(facts.lookup({**self.entry, "id": "nobody"} if kind == "unknown" else self.entry))
            command["basis"]["decision_operation"] += kind == "stale"
            return command, note
        if kind == "twice":
            return self.issued
        if kind == "conflict":
            return w.update(self.old["id"], action="release", state="queued", expected_revision=10**9), {}
        if kind == "nobody":
            return w.update(format(5 << 100, "032x"), action="claim", state="being_proved", expected_revision=1), {}
        if kind == "badform":
            return w.request(statement="no text holds \x00"), {}
        if kind == "refuse":  # its attempt's number leaves a gap
            fact = {"caller_id": w.founder, "row": row["id"], "number": row["number"] + 2, "version": 1, "event": row["events"] + 1,
                    "state": "active", "claimed_ms": 0, "expires_ms": 100}
            return w.update(row["id"], action="claim", state="being_proved", expected_revision=row["next"], attempt=w.stage_record("row-attempt", fact)), {}
        if kind in ("badref", "mismatch"):
            known, line = facts.challenge_ref, copy.copy(self.line)
            if kind == "badref":  # it rests on a challenge that no command provided
                facts.challenge_ref = w.stage_record("challenge", {**self.challenge, "provisioned_ms": 1 << 50 | self.serial})
            command, note = self.entry_of("e" + self.key()[-16:], 1)
            facts.challenge_ref, self.line = known, line
            return ({**command, "receipt": self.twin(command["receipt"])} if kind == "mismatch" else command), note
        if kind == "behind":  # what it read lies behind, where it is decided does not
            command, note = self.based(facts.lookup(self.entry))
            return {**command, "basis": {**self.past, "decision_operation": command["basis"]["decision_operation"]}}, note
        return self.make(kind)

    def twin(self, reference: dict[str, Any]) -> dict[str, Any]:
        """Another receipt of the same admission, sound by itself: only what the command would make shows that its entry names the first one."""
        objects = self.w.oracle.objects
        receipt = objects["admission-receipt", reference["sha256"]]
        node = objects["history-node", receipt["evidence"]["root"]["sha256"]]
        first = objects["segment", node["children"][0]["object"]["sha256"]]["items"][0]
        evidence = copy.deepcopy(objects["evidence", first["sha256"]])
        evidence["kernels"][0]["wall_ms"] += 1
        head = self.catalog().head({"name": "evidence", "entry": receipt["entry"]}, [self.w.stage_record("evidence", evidence)])
        return self.w.stage_record("admission-receipt", {**receipt, "evidence": head})

    # ---- the history

    def commit(self, kinds: list[str]) -> None:
        """One commit of the history. What it stages is forgotten here."""
        objects, self.cheap = self.w.oracle.objects, True
        kept = len(objects)
        self.refill(2 * len(kinds))
        self.batch([self.light(kind) for kind in kinds])
        while len(objects) > kept:
            objects.popitem()
        self.cheap = False

    def grow_by(self, commits: int, size: int) -> None:
        """Each of these commits is one block in every stream: one miss, or whole rounds of the mix."""
        for _ in range(commits):
            self.commit(["miss"] if size == 1 else [self.mix[i % len(self.mix)] for i in range(size)])

    def align(self) -> None:
        """A provision leaves three streams behind, a recorded failure the changes, a request the answers: until each is whole leaves behind."""
        for kind, stream in (("provision", "requests"), ("semantic", "changes"), ("request", "answers")):
            while (self.blocks["authority"] - self.blocks[stream]) % WIDTH:
                self.commit([kind])

    def reach(self, place: int) -> None:
        while (self.blocks["authority"] - place) % WIDTH:
            self.commit(["miss"])

    # ---- the measured frames

    def noted(self, spent: Callable[[Callable[[], Any]], tuple[Any, int]], play: Callable[[], None], rests: bool) -> None:
        """Every frame that the play sends: label, outcome, what was counted, operations + generations before it, children it wrote."""
        send, rest = self.session.send, self.rest

        def sent(header: dict[str, Any], *rest: Any, **kw: Any) -> Any:
            label = "stage/" + header["class"] if header["op"] == "stage" else f"{self.label}/{header['op']}"
            reply, found = spent(lambda: send(header, *rest, **kw))
            self.frames.append([label, work.outcome(reply.header), found, self.w.state.operation, self.w.state.generation, 0])
            return reply

        def rested() -> None:
            self.frames.append(["turn/rest", "ok", spent(rest)[1], self.w.state.operation, self.w.state.generation, 0])
        self.session.send, self.noting = sent, True
        if rests:
            self.rest = rested
        try:
            play()
        finally:
            del self.session.send
            self.__dict__.pop("rest", None)
            self.noting = False

    def each(self, kinds: list[str]) -> None:
        """Each kind as a batch of its own, then as a ticket enqueued + drained; then the readers."""
        for kind in kinds:
            self.label = kind
            self.refill(2)
            self.batch([self.whole(kind)])
            if kind not in ("absent", "badform"):  # no ticket for a record without bytes, for a frame of no form
                self.refill(2)
                self.enqueue(*self.whole(kind))
                self.drained()
                self.label = "queue"
                self.every("release-completion")
        if self.mix == MIX:
            self.read()

    def read(self) -> None:
        w, payload = self.w, self.old["payload"]
        self.refill(2)
        self.label = "read"
        pin = w.pin()
        w.object(pin, self.old["record"])
        for word, collection, filter in (  # those a service answers with; the others list an index for a test, which sorts it anew
                ("rows", "rows", {}), ("queued", "rows", {"state": "queued"}), ("answers", "answers", {}), ("requests", "requests", {}),
                ("changes", "changes", {"since": 0}), ("catalog", "catalog", {}), ("latest", "changes", {"since": w.state.change - 10}),
                ("attempts", "attempts", {"row": payload["id"], "revision": payload["revision"]})):
            page = {"op": "page", "collection": collection, "caller": w.founder, "filter": filter, "limit": 10, "byte_budget": 1 << 20}
            self.label = "first " + word
            first = self.session.send({**page, "pin": pin}).header
            if cursor := first.get("result", {}).get("next_cursor"):
                self.label = "next " + word
                self.session.send({**page, "cursor": cursor})
        self.label = "read"
        self.session.send({"op": "release", "pin": pin}).ok()
        self.age += LIFETIME  # a page's work grows with the live cursors: every round finds as many, those of the one before it
        self.session.send({"op": "clock", "clock_ms": w.clock, "monotonic_ms": self.age}).ok()

    def raised(self) -> None:
        """For each size a request with twice so many attempts (at 512 a search of a list for each is seen beside what reading them costs).
        Every try adds two to each: that shifts no square."""
        self.cheap = True
        for size in BATCHES:
            self.tall[size] = self.plain.popleft()
            for _ in range(size // 8):
                self.refill(2)
                self.batch([self.claim(self.tall[size]) for _ in range(16)])
        self.cheap = False

    def batches(self, kinds: list[str]) -> None:
        """Every kind in ever larger batches, then as so many tickets; the tape's rest, which each command checks, is as long on average."""
        self.cheap = True
        for kind in kinds:
            for size in BATCHES:
                for queued in (False, True):
                    self.refill(max(1, self.spends(kind)) * BATCHES[-1] // 2 + self.spends(kind) * size // 2)
                    commands = ([self.wide(size)] if kind == "wide" else [self.claim(self.tall[size])] if kind == "tall" else
                                [self.light(kind) for _ in range(size)])
                    self.label = f"{kind} {size}"
                    if queued:
                        self.queued(commands)
                        self.drained()
                        self.label = f"queue {size}"
                        self.every("release-completion")
                    else:
                        self.batch(commands)
        self.cheap = False


# ---- plays

Task = tuple[str, str, str, int, tuple[tuple[int, int], ...], int, list[str], tuple[str, ...]]  # mode, probe, blind, seed, path, tries, kinds, mix


def route(seed: int, path: tuple[tuple[int, int], ...]) -> tuple[tuple[int, int], ...]:
    """A seed's own path: no two stop at the same place; the second half as written (seeds 1, 6), its stretches of many commands first (2, 5)
    or last (3, 4), so that operations + generations part, and what comes of their order shows."""
    own = [(commits * (7 + seed) // 8, size) for commits, size in path]
    head, tail, turn = own[:len(own) // 2], own[len(own) // 2:], min((seed - 1) % 6, 5 - (seed - 1) % 6)
    if turn:
        tail.sort(key=lambda stretch: (stretch[1] > 1) == (turn == 2))
    return (*head, *tail)


def played(task: Task) -> dict[str, Any]:
    try:
        return play(*task)
    except Exception as error:  # the fixture's own exceptions have no module in the parent process
        raise RuntimeError(f"seed {task[3]}: " + "".join(traceback.format_exception(error))[-3000:]) from None


def play(mode: str, exe: str, blind: str, seed: int, path: tuple[tuple[int, int], ...], tries: int, kinds: list[str], mix: tuple[str, ...]) -> dict[str, Any]:
    began, stops = time.monotonic(), list[dict[str, Any]]()
    places = PLACES[1:] if mode == "many" else PLACES
    s = Grown(work.m4.hp.Ctx(blind), Path(exe), seed, 2 * (tries * len(path) * len(places) + WARM), mix)
    pid = s.session.process.pid
    try:
        for i, stretch in enumerate(path):
            s.grow_by(*stretch)
            if mode != "many":
                for _ in range(0 if i else WARM):
                    s.each(kinds)
            told = {"operations": s.w.state.operation, "generations": s.w.state.generation, "blocks": dict(s.blocks), "s": round(time.monotonic() - began)}
            frames = list[list[list[list[Any]]]]()  # place, try, frame
            for place in places:
                frames.append([])
                if mode != "many":
                    s.align()
                if "tall" in kinds:
                    s.raised()
                for _ in range(tries):
                    s.reach(place)
                    s.frames = []
                    measure = (lambda: s.batches(kinds)) if mode == "many" else (lambda: s.each(kinds))
                    if mode == "memory":
                        observed(s, exe, measure)
                    else:
                        metered(s, measure)
                    frames[-1].append(s.frames)
            rss = int(re.findall(r"VmRSS:\s+(\d+)", Path(f"/proc/{pid}/status").read_text())[0]) // 1024
            stops.append({**told, "rss_mb": rss, "frames": frames})
            print(json.dumps({"seed": seed, **told, "rss_mb": rss}), flush=True)
    finally:
        s.close()
    return {"seed": seed, "path": path, "mix": mix, "stops": stops}


def metered(s: Grown, measure: Callable[[], None]) -> None:
    """The frames under the instruction counter."""
    meter = Meter(s.session.process.pid)

    def counted(act: Callable[[], Any]) -> tuple[Any, int]:
        before = meter.rest()
        reply = act()
        return reply, meter.rest() - before
    try:
        s.noted(counted, measure, True)
    finally:
        meter.close()


def observed(s: Grown, exe: str, measure: Callable[[], None]) -> None:
    """The frames under the allocation observer: [peak, kept] in place of the count."""
    with tempfile.TemporaryDirectory(prefix="grade.") as place:
        out = str(Path(place) / "out")
        proc, probes = work.observe.attach(s.session.process.pid, exe, [("serve", work.step(Path(exe), False))], out)
        s.noted(lambda act: (act(), 0), measure, False)
        text, problems = work.observe.detach(proc, out, probes)
    rows, _ = work.observe.rows(text)
    problems = [*problems, *work.observe.findings(text)]
    if problems or len(rows) != len(s.frames):
        raise SystemExit(f"grade: {len(rows)} measured calls for {len(s.frames)} frames {problems[:3]}")
    for frame, row in zip(s.frames, rows, strict=True):
        frame[2] = [row[3], row[2]]


# ---- grades

def wanted(label: str) -> str:
    """The registered reply of a frame."""
    kind, op = label.rsplit("/", 1)
    kind, _, size = kind.partition(" ")
    if op == "enqueue":
        return "pending"
    said = {**KINDS, **MORE}.get(kind, "ok") if not label.startswith(("first ", "next ")) else "ok"
    return f"{said}*{size}" if size and said != "ok" and kind not in ONES else said


def replies(plays: list[dict[str, Any]]) -> list[str]:
    """What is wrong with the replies: each round of every play sends the same frames, each answered as registered."""
    rounds = [(f"seed {play['seed']} stop {i} place {j} try {k}", frames) for play in plays for i, stop in enumerate(play["stops"])
              for j, tries in enumerate(stop["frames"]) for k, frames in enumerate(tries)]
    order, wrong = [frame[0] for frame in rounds[0][1]], list[str]()
    for where, frames in rounds:
        for i, (label, first) in enumerate(itertools.zip_longest([frame[0] for frame in frames], order)):
            if label != first:
                wrong.append(f"{where}: another sequence: {len(frames)} frames, {len(order)} in the first round; {label} for {first} at {i}")
                break
    return wrong + [f"{where} {frame[0]}: {frame[1]}" for where, frames in rounds for frame in frames if frame[1] != wanted(frame[0])]


def cheaper(tries: list[list[float]], child: float = 0.0, among: int = 2) -> list[float]:
    """The mean of the cheaper half (of all: among = 1) of some tries, each of them [cost, children written, ..]."""
    kept = sorted(tries, key=lambda t: t[0] - child * t[1])[:(len(tries) + among - 1) // among]
    return [statistics.fmean(column) for column in zip(*kept, strict=True)]


def solved(columns: list[list[float]], values: list[float]) -> list[float]:
    """Least squares by the normal equations (Gauss + Jordan)."""
    k = len(columns)
    scale = [max(map(abs, column)) or 1.0 for column in columns]
    table = [[sum(x * y for x, y in zip(columns[i], columns[j], strict=True)) / scale[i] / scale[j] for j in range(k)]
             + [sum(x * y for x, y in zip(columns[i], values, strict=True)) / scale[i]] for i in range(k)]
    for i in range(k):
        pivot = max(range(i, k), key=lambda r: abs(table[r][i]))
        table[i], table[pivot] = table[pivot], table[i]
        table[i] = [value / table[i][i] for value in table[i]]
        for r in range(k):
            if r != i:
                table[r] = [value - table[r][i] * lead for value, lead in zip(table[r], table[i], strict=True)]
    return [row[k] / scale[i] for i, row in enumerate(table)]


def least(columns: list[list[float]], values: list[float]) -> tuple[float, list[float]]:
    """The best fit by a constant + the columns, none of their coefficients below zero: its squares left over, the coefficients."""
    best = (math.inf, list[float]())
    for chosen in (chosen for size in range(len(columns) + 1) for chosen in itertools.combinations(range(len(columns)), size)):
        found = solved([[1.0] * len(values), *(columns[j] for j in chosen)], values)
        if min(found[1:], default=0.0) >= 0:
            left = sum((value - found[0] - sum(c * columns[j][i] for c, j in zip(found[1:], chosen, strict=True))) ** 2 for i, value in enumerate(values))
            if left < best[0]:
                best = left, [found[1 + chosen.index(j)] if j in chosen else 0.0 for j in range(len(columns))]
    return best


def between(columns: list[list[float]], values: list[float], j: int) -> tuple[float, float]:
    """The least + the greatest coefficient of column j that the values leave open: a fit with it is not worse than the best one by chance."""
    left, found = least(columns, values)
    room = left * (1 + SURE**2 / (len(values) - len(columns) - 1)) + 1e-12 * sum(value * value for value in values)
    others = [column for i, column in enumerate(columns) if i != j]

    def open_(at: float) -> bool:
        return least(others, [value - at * x for value, x in zip(values, columns[j], strict=True)])[0] <= room
    ends = []
    for sign in (-1, 1):
        near, step = found[j], (max(values) - min(values) + 1) / (max(columns[j]) - min(columns[j]))
        while near + sign * step >= 0 and open_(near + sign * step):
            near += sign * step
            step *= 2
        for _ in range(40):
            step /= 2
            if near + sign * step >= 0 and open_(near + sign * step):
                near += sign * step
        ends.append(near)
    return ends[0], ends[1]


def beyond(plays: list[dict[str, Any]], base: list[dict[str, Any]]) -> None:
    """Takes off each frame what the same frame cost in `base`: what stays = what one program does more than the other, its noise all but gone."""
    for play, other in zip(plays, base, strict=True):
        for stop, old in zip(play["stops"], other["stops"], strict=True):
            for tries, olds in zip(stop["frames"], old["frames"], strict=True):
                for frames, was in zip(tries, olds, strict=True):
                    for frame, plain in zip(frames, was, strict=True):
                        if (frame[0], *frame[3:6]) != (plain[0], *plain[3:6]):
                            sys.exit(f"--over: another frame stands there: {frame} | {plain}")
                        frame[2] -= plain[2]


def verdict(low: float, high: float, most: float) -> str:
    return "pass" if high <= most else "FAIL" if low > most else "OPEN"


Spans = dict[str, list[tuple[int, int]]]  # a stretch by name: of each play the stops before + after it, counted through all plays


def spans(plays: list[dict[str, Any]]) -> Spans:
    """The last stretch of commits of many commands, the last one of commits of one, and all that comes after a third of the stops."""
    told, first = Spans(), 0
    for play in plays:
        sizes = [size for _, size in play["path"]]
        for name, ends in (("many a commit", [i for i in range(1, len(sizes)) if sizes[i] > 1]), ("one a commit", [i for i in range(1, len(sizes)) if sizes[i] == 1])):
            if ends:
                told.setdefault(name, []).append((first + ends[-1] - 1, first + ends[-1]))
        if len(sizes) > 2:
            told.setdefault("two thirds", []).append((first + len(sizes) // 3, first + len(sizes) - 1))
        first += len(sizes)
    return told


def judged(measure: str, stretches: Spans, task: tuple[str, list[list[list[list[float]]]]]) -> dict[str, Any]:
    """One position of a round: its label, then of each stop, place, try what it cost, the children it wrote, operations + generations before it."""
    label, read = task
    said = dict[str, Any]()
    for among in (1, 2):  # all tries; then the cheaper half, whose grade counts
        child, writes = 0.0, any(t[1] for stop in read for tries in stop for t in tries)
        for _ in range(3):  # which tries are the cheaper ones depends on what a child costs
            one, two = ([cheaper(stop[place], child, among) for stop in read] for place in (0, 1))
            wide = sum(a[1] - b[1] for a, b in zip(one, two, strict=True))
            if measure == "work" and wide:  # the most bytes at once follow the longest node, not all children: they stay as read
                child = sum(a[0] - b[0] for a, b in zip(one, two, strict=True)) / wide
        most = [BARS[measure], BARS[measure] * (2 if writes else 1)]
        if label.startswith("first ") and not re.search("latest|attempts", label):
            most = [NAMES[measure] * (ENTRY if "catalog" in label else 1)] * 2
        elif label == "read/clock":
            most = [LETS * BARS[measure]] * 2
        if among == 1:
            said["looks"] = looks = dict[str, list[list[float]]]()
            for name, ends in stretches.items():
                rose = [[b - a for a, b in zip(two[start], two[end], strict=True)] for start, end in ends]
                beyond = [[d[0], child * d[1], d[0] - child * d[1] - most[0] * d[2] - most[1] * d[3]] for d in rose]
                if 2 * sum(d[2] > 0 for d in beyond) > len(beyond):
                    looks[name] = beyond
        values = [t[0] - child * t[1] for t in two]
        columns = [[f(t[j]) for t in two] for j in (2, 3) for f in (math.log2, float)]
        left, found = least(columns, values)
        ranges = [between(columns, values, j) for j in (1, 3)]
        grades = [verdict(*ends, bar) for ends, bar in zip(ranges, most, strict=True)]
        dear = measure == "work" and child > CHILD
        grade = "FAIL" if dear or "FAIL" in grades else "OPEN" if "OPEN" in grades else "pass"
        if among == 1:
            said["all"] = grade
    return {**said, "grade": grade, "dear": dear, "ranges": ranges, "of": max(high / bar for (_, high), bar in zip(ranges, most, strict=True)), "child": child,
            "logs": (found[0], found[2]), "noise": math.sqrt(left / (len(values) - 5)), "values": values}


def growth(plays: list[dict[str, Any]], measures: tuple[str, ...], everything: bool, jobs: int) -> int:
    stops = [stop["frames"] for play in plays for stop in play["stops"]]
    failed, order = 0, [frame[0] for frame in stops[0][0][0]]
    print(f"{'':36}{'':6}{'an operation':>18}{'a generation':>18}{'a child':>9}{'x2 ops':>9}{'x2 gens':>9}{'noise':>8}  all   first .. last")
    with ProcessPoolExecutor(jobs, multiprocessing.get_context("fork")) as pool:
        for measure in measures:
            tasks = [(label, [[[[frame[2] if measure == "work" else frame[2][measure == "kept"], frame[5], frame[3], frame[4]]
                                for frame in (frames[i] for frames in tries)] for tries in stop] for stop in stops]) for i, label in enumerate(order)]
            rows = list(pool.map(partial(judged, measure, spans(plays)), tasks, chunksize=4))
            for label in dict.fromkeys(order):
                mine = [row for row, name in zip(rows, order, strict=True) if name == label]
                bad, row = sum(row["grade"] != "pass" for row in mine), max(mine, key=lambda row: (("pass", "OPEN", "FAIL").index(row["grade"]), row["of"]))
                failed += bad
                name = f"{measure} {label}" + (f" x{len(mine)}" if len(mine) > 1 else "")
                if everything or bad:
                    print(f"{name:36}{row['grade']:6}" + "".join(f"{low:9.2f} {high:8.2f}" for low, high in row["ranges"])
                          + f"{row['child']:9.0f}{row['logs'][0]:9.0f}{row['logs'][1]:9.0f}{row['noise']:8.0f}  {row['all']:6}"
                          f"{row['values'][0]:.0f} .. {row['values'][len(plays[0]['stops']) - 1]:.0f}" + (f"  a child over {CHILD}" if row["dear"] else "")
                          + (f"  ({bad} of them)" if bad and len(mine) > 1 else ""), flush=True)
                for at, looks in enumerate(row["looks"] for row in mine):
                    for stretch, beyond in looks.items():
                        print(f"  look {name} {at}, {stretch}: rose by, children, beyond the bars: " + " | ".join(" ".join(f"{d:.0f}" for d in ds) for ds in beyond))
    return failed


def many(plays: list[dict[str, Any]], everything: bool) -> int:
    failed, totals = 0, dict[tuple[str, int], list[float]]()
    for tries in (tries for play in plays for stop in play["stops"] for tries in stop["frames"]):
        mine = [Counter[tuple[str, int]]() for _ in tries]
        for spent, frames in zip(mine, tries, strict=True):
            for label, _, work, *_ in frames:
                if found := re.fullmatch(r"(\S+) (\d+)(/.*)", label):
                    spent[found[1] + found[3], int(found[2])] += work
        for key in mine[0]:
            totals.setdefault(key, []).append(cheaper([[float(spent[key]), 0.0] for spent in mine])[0])
    for label in dict.fromkeys(label for label, _ in totals):
        one, two, four = (statistics.fmean(totals[label, size]) for size in BATCHES)
        share = 8 / 3 * (four - 3 * two + 2 * one) / four
        ruled = label.endswith(("/enqueue", "/release-completion"))  # X8: each looks at those that wait
        grade = "ruled" if ruled else "pass" if share <= SQUARE else "FAIL"
        failed += grade == "FAIL"
        if everything or grade == "FAIL":
            each = " ".join(f"{value / size:.0f}" for value, size in zip((one, two, four), BATCHES, strict=True))
            print(f"{label:32}{grade:6}{share:8.3f}  a command: {each}", flush=True)
    return failed


def main(argv: list[str]) -> int:
    if argv[:1] == ["--count"]:
        return count(int(argv[1]))
    parser = argparse.ArgumentParser(usage=__doc__)
    parser.add_argument("probe", type=Path)
    parser.add_argument("blind", type=Path)
    parser.add_argument("mode", choices=("work", "memory", "many"))
    parser.add_argument("--seeds", type=int, default=6)
    parser.add_argument("--tries", type=int, default=8)
    parser.add_argument("--jobs", type=int, default=6)
    parser.add_argument("--kinds", default=".")
    parser.add_argument("--path")
    parser.add_argument("--mix")
    parser.add_argument("--record", type=Path)
    parser.add_argument("--again", type=Path)
    parser.add_argument("--over", type=Path)
    parser.add_argument("--all", action="store_true", help="print what passes too")
    args = parser.parse_args(argv)
    if args.over and args.mode != "work":
        parser.error("--over: work alone")
    os.environ["FVAPI_PROBE_BARE"] = "1"
    for name, value in SERVICE.items():
        os.environ.setdefault(name, value)
    kinds = [kind for kind in KINDS if re.search(args.kinds, kind) and (args.mode != "many" or kind in (*MIX, "noop", "same"))]
    kinds += [kind for kind in MORE if kind in re.split(r"[^a-z]+", args.kinds) and (kind in ONES) == (args.mode == "many")]
    mix = tuple(args.mix.split(",")) if args.mix else MIX
    path = tuple((int(n), int(m)) for n, _, m in (stretch.partition("x") for stretch in args.path.split(","))) if args.path else (
        ((256, 16),) if args.mode == "many" else PATH)
    began, plays = time.monotonic(), [json.loads(line) for line in args.again.open()] if args.again else list[dict[str, Any]]()
    tasks: list[Task] = [] if plays else [(args.mode, str(args.probe.resolve()), str(args.blind.resolve()), seed, route(seed, path), args.tries, kinds, mix)
                                          for seed in range(1, args.seeds + 1)]
    with ProcessPoolExecutor(args.jobs, multiprocessing.get_context("fork")) as pool:
        for told in pool.map(played, tasks):
            plays.append(told)
            if args.record:
                with args.record.open("a") as out:
                    out.write(json.dumps(told) + "\n")
    wrong = replies(plays)
    for line in wrong[:10]:
        print("FAIL " + line[:300], flush=True)
    if args.over and not wrong:
        beyond(plays, [json.loads(line) for line in args.over.open()])
    failed = len(wrong) or (many(plays, args.all) if args.mode == "many" else growth(plays, ("work",) if args.mode == "work" else ("peak", "kept"), args.all, args.jobs))
    frames = sum(len(frames) for play in plays for stop in play["stops"] for tries in stop["frames"] for frames in tries)
    print(f"grade {args.mode}: seeds={len(plays)} frames={frames} failed={failed} s={time.monotonic() - began:.0f}")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
