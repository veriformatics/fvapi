#!/usr/bin/env python3
"""E-A40 T1 (contract docs/contracts/U4A-ea40.md § 7): the envelope against the exact native peak of the shipped driver.
Each cell = one fixed history, played twice: on the probe executable, which prints every writer frame's envelope before it
runs (ActiveProbe.lean), and on the shipped driver under the allocation observer (fresh-observe.py), which measures
DevRuntime.serve for each watched frame. Both plays must give the same replies. A watched frame passes iff
  its outcome is the registered one;
  it ran or was accepted: input + peak <= bound;
  the active bound refused it: peak <= limit + the peak of its cancelled twin (no analysis) + BOOT.
A missing, doubled or foreign line, an unmeasured frame, another number of frames = a failure.
Usage: active-work.py PROBE DRIVER BLIND [--told] [--native] [CELL | GROUP ...]   (default: every registered cell)
       active-work.py PROBE DRIVER BLIND --list
--told = the probe's play alone, its outcomes held to the registered ones, nothing measured (never evidence).
--native = the cells on real directories (below FVAPI_NATIVE_DIR), without the test driver's event log, as a service runs: every
kernel call of a run lies inside its frame's peak;
the cells that ask for a simulated store (cuts, faults on request) are left out, those of `native/` played here alone.
One JSON line per watched frame; per cell its smallest bound / (input + peak); the last line
'active-work: cells=.. frames=.. failed=..'. rc 1 = a failure."""

from __future__ import annotations

import argparse
import copy
import hashlib
import importlib
import importlib.util
import itertools
import json
import os
import sys
import tempfile
import time
from collections.abc import Callable, Iterable
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
SERVE = "lp_fvapi_Fvapi_Store_DevRuntime_"  # + the backend's step, + what the compiler specialized it for
WRITERS = ("apply", "batch", "enqueue", "drain", "close", "continue")
BUSY = {"tag": "busy", "resource": "batch_retained_bytes"}
REFUSED = "busy:batch_retained_bytes"
BOOT = 4096  # what an analysis builds before its first check
REPLACED = 160  # the state + queue records an enqueue writes anew
MIB = 1 << 20
Commands = list[tuple[dict[str, Any], dict[str, Any]]]


def load(name: str, path: Path) -> Any:
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


terms = load("active_terms", HERE / "active-terms.py")
m4 = load("m4_probe", HERE.parent / "tierb" / "m4-probe.py")
observe = m4.observe


def canon(value: Any) -> bytes:
    return json.dumps(value, separators=(",", ":"), sort_keys=True, ensure_ascii=False).encode()


def runs(tags: Iterable[str]) -> list[tuple[str, int]]:
    return [(tag, len(list(run))) for tag, run in itertools.groupby(tags)]


def outcome(reply: dict[str, Any]) -> str:
    """A reply in one line: its error, or the tags of its commands in runs; a resumed operation's own reply."""
    if "stopped" in reply:
        return "stopped"
    if "response" in reply.get("result", {}):
        return outcome(reply["result"]["response"])
    if reply.get("decision") != "ok":
        error = reply.get("error")
        return ":".join([error["tag"], *(str(value) for key, value in error.items() if key != "tag")]) if error else str(reply.get("decision"))
    result = reply["result"]
    items = [result["outcome"]] if "outcome" in result else result.get("results") or [x["result"] for x in result.get("settled", [])]
    tags = [x["result"]["tag"] if "result" in x else "!" + x["error"]["tag"] for x in items]
    return " ".join(tag if n == 1 else f"{tag}*{n}" for tag, n in runs(tags)) or "ok"


def step(exe: Path, native: bool) -> str:
    """The function that answers one frame of the backend."""
    return observe.compiled(str(exe), SERVE + ("Native_serve" if native else "serve"))


class Stage:
    """The watched frames of one play."""

    def __init__(self, session: Any, exe: Path, probe: bool, measured: bool) -> None:
        self.session, self.exe, self.probe, self.measured, self.offset = session, str(exe), probe, measured, 0
        self.step = step(exe, session.backend == "native") if measured else ""
        self.frames: list[dict[str, Any]] = []
        self.want: list[str] = []
        self.problems: list[str] = []
        self.sent: list[dict[str, Any]] = []
        self.medium = self.grown = 0

    def note(self, header: dict[str, Any], said: str, reply: dict[str, Any]) -> None:
        lines = self.lines(self.session.backend == "model") if self.probe else []
        self.sent.append({"op": header["op"], "size": len(canon(header)), "outcome": said, "reply": hashlib.sha256(canon(reply)).hexdigest(),
                          "cancelled": "cancelled" in header, "lines": lines, "medium": self.grown})

    def lines(self, ends: bool) -> list[dict[str, Any]]:
        """The probe's new lines; pread: the child shares this file's offset. On the model backend a `medium` line `ends`
        each frame, after its reply: the bytes the simulated files hold; `grown` = this frame's part of them."""
        fd, text, end = self.session.stderr.fileno(), "", time.monotonic() + 60
        while True:
            data = os.pread(fd, os.fstat(fd).st_size - self.offset, self.offset)
            self.offset += len(data)
            text += data.decode()
            if not ends or (text.endswith("\n") and "medium " in text) or self.session.process.poll() is not None or time.monotonic() > end:
                break
            time.sleep(0.001)
        held = [int(line[7:]) for line in text.splitlines() if line.startswith("medium ")]
        self.grown = held[-1] - self.medium if held else 0
        self.medium += self.grown
        return [json.loads(line[7:]) for line in text.splitlines() if line.startswith("active ")]

    def watch(self, play: Callable[[], Any], *want: str) -> None:
        """Runs `play`; `want` = the registered outcomes of the writer frames it sends."""
        self.want += want
        self.sent = sent = []
        send = self.session.send
        if self.probe:
            time.sleep(0.3 if self.session.backend == "model" else 0)  # the last frame's line follows its reply
            self.lines(False)

        def logged(header: dict[str, Any], *rest: Any, **kw: Any) -> Any:
            reply = send(header, *rest, **kw)
            self.note(header, outcome(reply.header), reply.header)
            return reply

        with tempfile.TemporaryDirectory(prefix="active.") as work:
            out = str(Path(work) / "w.out")
            proc, probes = observe.attach(self.session.process.pid, self.exe, [("serve", self.step)], out) if self.measured else (None, 0)
            self.session.send = logged
            try:
                play()
            finally:
                del self.session.send
            if self.measured:
                text, problems = observe.detach(proc, out, probes)
                rows, _ = observe.rows(text)
                self.problems += [*problems, *observe.findings(text)][:3]
                if len(rows) != len(sent):
                    self.problems.append(f"{len(rows)} measured calls for {len(sent)} frames")
                for frame, row in zip(sent, rows, strict=False):
                    frame["kept"], frame["peak"] = row[2], row[3]
        self.frames += [frame for frame in sent if frame["op"] in WRITERS]


class Scene(terms.Fleet):
    """A cell's session: active-terms.py's seeded commands, its replies followed, ids to come read off the tape."""

    def __init__(self, ctx: Any, exe: Path, probe: bool, measured: bool, limits: dict[str, int], backend: str = "pure", seed: int = 7) -> None:
        self.tickets: list[str] = []
        super().__init__(ctx, exe, backend, seed, limits)
        self.exe, self.stage = exe, Stage(self.session, exe, probe, measured)

    def config(self) -> dict[str, Any]:
        cfg = super().config()
        self.tape, self.spent = [event["bytes"] for event in cfg["entropy"]["ids"]], 0
        return cfg

    def frame(self, header: dict[str, Any]) -> tuple[dict[str, Any], dict[str, Any], dict[str, Any] | None]:
        self.next = self.tape[self.spent:self.spent + 2]
        if header["op"] == "enqueue":
            self.tickets.append(header["ticket"])
        if self.backend != "pure" and header["op"] in ("batch", "drain"):  # a temporary name per new file
            self.names -= 24 + (3 if self.cheap else 10) * len(header.get("commands", self.waiting))
        return self.session.send(header).header, {}, None

    def admitted(self, active: dict[str, Any], header: dict[str, Any]) -> bool:
        return header.get("error") != BUSY

    def follow(self, snapshot: dict[str, Any], ran: list[dict[str, Any]], outcomes: list[dict[str, Any]]) -> None:
        super().follow(snapshot, ran, outcomes)
        for result in (item.get("result", {}) for item in outcomes):
            self.spent += result.get("tag") == "created"
            if result.get("tag") == "answer":
                self.spent += 1 + (result.get("row", {}).get("payload", {}).get("revision") == 1)

    def drain(self) -> None:
        reply = self.frame({"op": "drain"})[0]
        settled = reply["result"]["settled"]
        ran, self.waiting = self.waiting[:len(settled)], self.waiting[len(settled):]
        self.follow(reply["result"]["snapshot"], [note for note, _ in ran], [item["result"] for item in settled])
        if not self.waiting:
            self.line = self.fresh()

    # ---- graded parts

    def watch(self, play: Callable[[], Any], *want: str) -> None:
        if self.backend == "native" and self.names < 700 and not self.waiting:
            self.refill()
        self.fixed = True
        self.stage.watch(play, *want)
        self.fixed = False

    def restart(self) -> None:
        super().restart()
        self.stage.session, self.stage.offset = self.session, 0

    def singles(self, commands: Commands) -> None:
        for command in commands:
            self.batch([command])

    def queued(self, commands: Commands) -> None:
        for command, note in commands:
            self.enqueue(command, note)

    def drained(self) -> None:
        while self.waiting:
            self.drain()

    def every(self, operation: str) -> None:
        """The operation on each ticket enqueued since the last such call."""
        for ticket in self.tickets:
            self.session.send({"op": operation, "ticket": ticket})
        self.tickets.clear()

    def refuse(self, command: dict[str, Any]) -> None:
        """The command cancelled before it is accepted (its frame is parsed + checked, not analyzed), then in earnest."""
        self.serial += 1
        header = {"op": "enqueue", "ticket": format(1 << 91 | self.serial, "032x"), "command": command}
        self.frame({**header, "cancelled": True})
        self.frame(header)

    # ---- the model backend

    def tried(self, call: str, role: str) -> int:
        """How often this machine has made the call so far: faults + cuts count from the first."""
        counts = self.session.send({"op": "observe"}).ok()["counts"]
        return sum(item["attempts"] for item in counts if (item["call"], item["role"]) == (call, role))

    def fault(self, call: str, role: str, later: int, result: dict[str, int]) -> None:
        self.session.send({"op": "faults", "script": [
            {"call": call, "role": role, "occurrence": self.tried(call, role) + later, "result": result}]}).ok()

    def cut(self, hook: str, occurrence: int, header: dict[str, Any], notes: list[dict[str, Any]]) -> None:
        """One operation paused at the hook, then continued."""
        self.session.send({"op": "cut", "hook": hook, "occurrence": occurrence}).ok()
        stop = self.frame(header)[0]["stopped"]["stop_id"]
        result = self.frame({"op": "continue", "stop_id": stop})[0]["result"]["response"]["result"]
        self.follow(result["snapshot"], notes, result.get("results") or [item["result"] for item in result["settled"]])

    def ended(self, header: dict[str, Any]) -> None:
        """A frame that ends the driver as a misuse (rc 2; the probe names no trap): it answers nothing."""
        process = self.session.process
        assert process.stdin is not None
        process.stdin.write(self.ctx.transport.frame(header))
        process.stdin.close()
        rc, process.stdin = process.wait(timeout=7200), None
        self.stage.note(header, "ended" if rc == 2 or rc and self.stage.probe else f"rc {rc}", {})

    def close(self) -> None:
        if self.session.process.stdin is None:
            self.session.finish(assert_rc=False)
            self.work.cleanup()
        else:
            super().close()

    def refilled(self) -> None:
        """Tapes a native store cannot run out of before the watched part ends."""
        if self.backend == "native":
            self.refill()

    def drains(self, tag: str, number: int) -> list[str]:
        """The outcomes of so many equal tickets, drained to the last."""
        return [f"{tag}*{min(self.group, number - low)}" for low in range(0, number, self.group)]

    def imported(self, image: Any, orphan: Callable[[], dict[str, bytes]] = dict) -> None:
        """A new process over the image + the files `orphan` names once the ids to come are known."""
        self.place = self.place.with_name("imported")
        self.restart()
        self.session.send(self.config()).ok()
        image.files |= orphan()
        image.import_into(self.session)
        self.session.send({"op": "open"}).ok()
        for blob in (b"synthetic scope snapshot", b"synthetic policy snapshot"):
            self.w.stage_blob(blob)

    # ---- commands with chosen sizes

    def said(self, statement: str, **optionals: Any) -> tuple[dict[str, Any], dict[str, Any]]:
        self.line.ran(True)
        return self.w.request(statement=statement, **optionals), {}

    def bodied(self, statement: str, body: bytes) -> tuple[dict[str, Any], dict[str, Any]]:
        """A request whose content names another body; the body's bytes are not staged."""
        command, note = self.said(statement)
        content = {**self.w.oracle.objects[("request-content", command["context"]["content"]["sha256"])], "body": self.ctx.oracle.blob(body)}
        command["context"]["content"] = self.w.stage_record("request-content", content)
        return command, note

    def semantic(self) -> tuple[dict[str, Any], dict[str, Any]]:
        """A retained failure: one operation, no index edit."""
        basis = self.line.basis(self.w.state.store_id)
        self.line.ran(True)
        return {"type": "semantic-failure", "context": self.w.context("check", b"\x00"), "route": "check", "status": 404,
                "outcome": "unknown_entry", "basis": basis}, {}

    def wide(self, targets: int) -> tuple[dict[str, Any], dict[str, Any]]:
        facts = self.catalog()
        self.serial += 1
        draft = self.draft(f"e{self.serial}", 1, targets)
        self.line.ran(True, True)
        return facts.admit(draft), {"draft": draft.entry}

    def resolution(self, row: dict[str, Any], statement: str) -> tuple[dict[str, Any], dict[str, Any]]:
        command, note = self.update(row, "resolve", "queued", resolved={"statement": statement})
        command["resolved"]["request"] = self.ctx.oracle.reference("request-record", self.w.oracle.audit(command, "resolve", 200, "row_updated"))
        row["resolved"] = True
        return command, note

    def again(self, keys: dict[str, str]) -> tuple[dict[str, Any], dict[str, Any]]:
        command = self.w.miss(keys, basis=self.line.basis(self.w.state.store_id))
        command["expected_catalog_revision"] = self.line.catalog
        self.line.ran(True)
        return command, {"miss": True}

    def claim(self, row: dict[str, Any]) -> tuple[dict[str, Any], dict[str, Any]]:
        return self.update(row, "claim", "being_proved", attempt=self.attempt(row))

    def missed(self) -> tuple[dict[str, str], dict[str, Any]]:
        """A new miss row + its keys."""
        command, note = self.make("miss")
        self.batch([(command, note)])
        return command["keys"], self.rows[-1]

    def evidence(self, root: dict[str, Any]) -> tuple[dict[str, Any], dict[str, Any]]:
        """An admission whose evidence hangs under `root`."""
        command = self.wide(1)[0]
        receipt = {**self.w.oracle.objects[("admission-receipt", command["receipt"]["sha256"])],
                   "evidence": {"count": 1, "blocks": 1, "level": 0, "root": root}}
        command["receipt"] = self.w.stage_record("admission-receipt", receipt)
        return command, {}

    def leaf(self, segments: list[list[dict[str, Any]]], stream: dict[str, Any] | None = None) -> dict[str, Any]:
        """A directory leaf over segments, evidence unless another stream is named."""
        stream, first, children = stream or {"name": "evidence", "entry": {"id": "x", "revision": 1}}, 1, []
        for items in segments:
            span = {"first": first, "last": first + len(items) - 1, "count": len(items)}
            ref = self.w.stage_record("segment", {"caller_id": self.w.founder, "stream": stream, "generation": 1, **span, "items": items})
            children.append({**span, "blocks": 1, "object": ref})
            first += len(items)
        return self.w.stage_record("history-node", {
            "caller_id": self.w.founder, "stream": stream, "level": 0, "first": 1, "last": first - 1, "count": first - 1,
            "blocks": len(children), "children": children})


# ---- cells: registered histories + outcomes

KINDS = {"request": "created", "keyed": "created", "same": "created", "miss": "answer", "coal": "answer", "claim": "updated", "release": "updated",
         "decline": "updated", "resolve": "updated", "admit": "admitted", "wide": "admitted", "closing": "admitted", "hit": "answer",
         "check": "answer", "issue": "issued", "absent": "!corrupt", "noop": "noop", "semantic": "recorded_failure"}


def base(s: Scene) -> None:
    """A store with each kind of row + one entry."""
    s.catalog()
    s.batch(s.mix(["admit"], 1))
    for kind in ("request", "request", "miss", "miss", "miss", "claim"):
        s.batch([s.make(kind)])


def one(s: Scene, kind: str) -> tuple[dict[str, Any], dict[str, Any]]:
    return s.wide(30) if kind == "wide" else s.semantic() if kind == "semantic" else s.make(kind)


def kinds_batch(s: Scene) -> None:
    base(s)
    commands = [one(s, kind) for kind in KINDS]
    s.watch(lambda: s.singles(commands), *KINDS.values())


def kinds_apply(s: Scene) -> None:
    base(s)
    commands = []
    for kind in KINDS:
        rows, s.line = copy.deepcopy(s.rows), s.fresh()
        commands.append(one(s, kind)[0])
        s.rows = rows
    s.watch(lambda: [s.frame({"op": "apply", "command": command}) for command in commands], *KINDS.values())


def kinds_queue(s: Scene) -> None:
    """Each behind the others; no ticket for the record without bytes."""
    base(s)
    commands = {kind: one(s, kind) for kind in KINDS}
    absent = commands.pop("absent")[0]
    s.watch(lambda: (s.queued(list(commands.values())), s.refuse(absent), s.drained()),
            *["pending"] * len(commands), "ok", REFUSED, *(KINDS[kind] for kind in commands))


def kinds_one(s: Scene) -> None:
    """All of them in one batch."""
    base(s)
    commands = [one(s, kind) for kind in KINDS]
    s.watch(lambda: s.batch(commands), " ".join(tag if n == 1 else f"{tag}*{n}" for tag, n in runs(KINDS.values())))


def refused_records(s: Scene) -> None:
    """Records + blobs their references give another length or kind; a caller + a text no field admits."""
    s.catalog()
    w, long = s.w, "\x01" * 65536
    text = s.said(long, note=long)[0]
    origin = {"caller_id": w.founder, "id": format(1, "032x"), "origin": "request", "keys": {}, "created_ms": 0, "statement": long, "note": long,
              "request": s.ctx.oracle.reference("request-record", w.oracle.audit(text, "request", 202, "queued"))}
    ref = w.stage_record("row-origin", origin)
    wrong = [{"type": "provision", "caller_id": w.founder, "record": {**ref, "kind": "challenge", **size}} for size in ({"bytes": 1}, {})]
    for more in (1, 10**9):
        command = w.request(statement="x" * 65536)
        content = copy.deepcopy(w.oracle.objects[("request-content", command["context"]["content"]["sha256"])])
        content["body"]["bytes"] += more
        command["context"]["content"] = w.stage_record("request-content", content)
        wrong.append(command)
    wrong += [{"type": "noop", "caller_id": "c" * 65536}, w.request(statement="x" * 65535 + "\x00")]
    s.watch(lambda: s.singles([(command, {}) for command in wrong]), "!corrupt", "!corrupt", "!corrupt", "!corrupt", "!invalid", "!invalid")


def refused_absent(s: Scene) -> None:
    count = min(42, s.group)
    s.watch(lambda: s.batch([s.make("absent")] * count), f"!corrupt*{count}")


def refused_basis(s: Scene) -> None:
    """Each guard's own refusal."""
    base(s)
    w, row = s.w, s.rows[0]
    stale = s.again({"statement_digest": "sd1:" + "a" * 64})[0]
    stale["basis"]["decision_operation"] += 1
    missing = w.update(format(5, "032x"), action="claim", state="being_proved", expected_revision=1)
    conflict = w.update(row["id"], action="claim", state="being_proved", expected_revision=9)
    unknown = s.catalog().lookup({**s.entries[0], "id": "nobody"})
    issue = s.make("issue")[0]
    commands = [(command, {}) for command in (stale, missing, conflict, unknown, issue, issue)]
    s.watch(lambda: s.singles(commands), "!stale_basis", "!missing_row", "!revision_conflict", "!missing_entry", "issued", "!duplicate")


def text_requests(s: Scene) -> None:
    long = "x" * 65536
    commands = [s.said(text) for text in ("x", "x" * 700, "x" * 4096, "x" * 32768, long)] + [
        s.said(long, note=long), s.said("水" * 21845, note="水" * 21845), s.said("\x01" * 4096), s.said("\x01" * 65536, note="\x01" * 65536)]
    s.watch(lambda: s.singles(commands), *["created"] * 9)


def text_bodies(s: Scene) -> None:
    """The longest texts under a body of two bytes: their records alone carry them."""
    commands = [(s.w.request(statement=text * 65536, raw_body=b"{}", note=text * 65536), {}) for text in ("x", "\x01")]
    s.watch(lambda: s.singles(commands), "created", "created")


def text_rows(s: Scene) -> None:
    """A resolution carried by every later revision; a reopened row missed again."""
    commands: Commands = []
    missed = [s.missed() for _ in range(3)]
    for statement, (keys, row) in zip(("x" * 65536, "\x01" * 65536, "水" * 21845), missed, strict=True):
        commands += [s.resolution(row, statement), s.claim(row), s.again(keys), s.update(row, "decline", "declined", reason="\x01" * 4096)]
        row["next"] += 1  # the coalescing miss
        commands[-1][0]["expected_revision"] += 1
        commands += [s.update(row, "release", "queued"), s.again(keys)]
    s.watch(lambda: s.singles(commands), *["updated", "updated", "answer", "updated", "updated", "answer"] * 3)


def text_reopened(s: Scene) -> None:
    keys, row = s.missed()
    s.singles([s.resolution(row, "x" * 4096), *(s.claim(row) for _ in range(40)), s.update(row, "decline", "declined", reason="r")])
    commands = [s.update(row, "release", "queued"), s.again(keys)]
    s.watch(lambda: s.batch(commands), "updated answer")


def text_blobs(s: Scene) -> None:
    """Large blobs: an archive, a checked input, a body staged behind the enqueue."""
    base(s)
    w, facts, stage = s.w, s.catalog(), s.w.stage_blob
    w.stage_blob = lambda data: stage(data.ljust(4 * MIB, b"\x01") if data.startswith(b"synthetic public archive") else data)
    bulky = s.wide(1)
    del w.stage_blob
    check = facts.check_answer(s.entries[0], data=b"\x00" * 65536)
    check.update(basis=s.line.basis(w.state.store_id), expected_catalog_revision=s.line.catalog)
    s.line.ran(True)
    body = b"y" * 4 * MIB
    late = s.bodied("late", body)[0]

    def play() -> None:
        s.singles([bulky, (check, {})])
        s.enqueue(late, {})
        w.stage_blob(body)
        s.drain()

    s.watch(play, "admitted", "answer", "pending", "created")


def batches(kind: str, *sizes: int) -> Callable[[Scene], None]:
    """One batch per size; a replay costs its walk, a request its records, a noop its reply."""
    said = {"noop": "noop", "request": "created", "same": "replay"}[kind]

    def play(s: Scene) -> None:
        s.cheap = True
        s.batch(s.mix(["same"], 1))
        s.group = 1024 if kind == "noop" else s.group
        fitting = list(dict.fromkeys(min(size, s.group) for size in sizes))
        s.watch(lambda: [s.batch(s.mix([kind], size)) for size in fitting], *(said if size == 1 else f"{said}*{size}" for size in fitting))
    return play


def grown_leaf(blocks: int) -> Callable[[Scene], None]:
    def play(s: Scene) -> None:
        s.grow("same", blocks, 1)
        commands = [s.said(f"n{i}") for i in range(4)]
        more = [s.said(f"q{i}") for i in range(3)]
        s.watch(lambda: (s.singles(commands), s.queued(more), s.drained()), *["created"] * 4, *["pending"] * 3, *["created"] * 3)
    return play


def leaf_full(s: Scene) -> None:
    """Three streams across 128 blocks; then T2: what the default profile admits at a full leaf."""
    s.batch([s.make("request")])
    row, s.cheap = s.rows[0], True
    moves = [("claim", "being_proved"), ("release", "queued")]
    s.singles([s.update(row, *moves[i % 2]) for i in range(121)])
    s.cheap = False
    long, singles = "x" * 65536, [s.update(row, *moves[(i + 1) % 2]) for i in range(5)]
    small = [s.said(f"q{i}") for i in range(64)]
    s.watch(lambda: s.singles(singles[:3]), *["updated"] * 3)
    s.watch(lambda: (s.queued(small), s.drained()), *["pending"] * 64, *s.drains("created", 64))
    s.watch(lambda: s.singles(singles[3:]), *["updated"] * 2)
    more = [s.said(long, note=long), s.wide(8)]  # its evidence names the generation it is admitted in
    s.watch(lambda: (s.queued(more), s.drained()), "pending", "pending", "created admitted")


def due_first(s: Scene) -> None:
    """The first checkpoint: every part changed, crossed by operations without an edit."""
    s.grow("keyed", 896, 128)
    s.grow("same", 122, 122)
    s.group, s.line = 1, terms.Line(s.w.state.generation, s.w.state.operation, s.w.state.catalog, 1)
    commands = [s.semantic() for _ in range(10)]
    s.watch(lambda: s.singles(commands), *["recorded_failure"] * 10)


def due_later(s: Scene) -> None:
    """A later checkpoint: a few parts changed beside the unchanged ones."""
    s.grow("keyed", 640, 40)
    s.cheap = True
    commands = s.mix(["claim"], 60)
    s.watch(lambda: [s.batch(commands[i:i + 10]) for i in range(0, 60, 10)], *["updated*10"] * 6)


def due_split(s: Scene) -> None:
    """Posting parts past 1,024 items, at the checkpoint one in three operations brings."""
    s.singles([s.wide(256) for _ in range(5)])
    commands = [s.wide(1) for _ in range(3)]
    s.watch(lambda: s.singles(commands), *["admitted"] * 3)


def due_merge(s: Scene) -> None:
    """Open-miss parts that shrink below 512 items."""
    s.grow("miss", 1100, 100)
    s.grow("decline", 560, 80)
    s.cheap = True
    commands = s.mix(["decline"], 24)
    s.watch(lambda: [s.batch(commands[i:i + 4]) for i in range(0, 24, 4)], *["updated*4"] * 6)


def attempts(*counts: int) -> Callable[[Scene], None]:
    """Claims of one row that has had so many attempts."""
    def play(s: Scene) -> None:
        s.batch([s.make("request")])
        row, done = s.rows[0], 0
        for count in counts:
            for low in range(done, count, 64):
                s.batch([s.claim(row) for _ in range(min(64, count - low))])
            commands = [s.claim(row) for _ in range(3)]
            s.watch(lambda c=commands: s.singles(c), *["updated"] * 3)
            done = count + 3
    return play


def closure_wide(s: Scene) -> None:
    """64 targets: an admission's own checks allocate with their square, past what the observer follows at 256 (T3 goes there)."""
    wide = s.wide(64)
    s.watch(lambda: s.batch([wide]), "admitted")
    more = [s.make("hit"), s.make("check"), s.make("issue")]
    s.watch(lambda: s.singles(more), "answer", "answer", "issued")


def closure_deep(same: bool) -> Callable[[Scene], None]:
    """10,240 references below one receipt: each its own evidence record, or all of them one."""
    def play(s: Scene) -> None:
        w, one = s.w, s.catalog().draft("deep", targets=[importlib.import_module("TestsU4.candidates").target("deep", 1)]).evidence[0]
        payload = w.oracle.objects[("evidence", one["sha256"])]
        staged = [w.stage_record("evidence", {**payload, "at_ms": i}) for i in range(10240)]
        refs = [one] * 10240 if same else staged
        receipt = s.evidence(s.leaf([refs[i:i + 1024] for i in range(0, 10240, 1024)]))
        s.watch(lambda: s.singles([receipt]), "!caller_reference")
    return play


def closure_profile(s: Scene) -> None:
    """A profile whose three documents are dense JSON."""
    facts = s.catalog()
    payload = copy.deepcopy(s.w.oracle.objects[("verification-profile", facts.profile_ref["sha256"])])
    payload["profile"]["blob"] = s.w.stage_blob(b"[" + b"0," * (MIB // 2) + b"0]")
    payload["execution"]["blob"] = s.w.stage_blob(b"[" + b'"",' * (MIB // 3) + b"0]")
    payload["comparator"]["targets"]["blob"] = s.w.stage_blob(b"[" + b"[]," * (MIB // 3) + b"0]")
    command = {"type": "provision", "caller_id": s.w.founder, "record": s.w.stage_record("verification-profile", payload)}
    s.watch(lambda: s.batch([(command, {})]), "!caller_reference")


def closure_documents(s: Scene) -> None:
    """Profiles whose documents are read to the end, the three of them held at once: the texts dearest to decode, to sort or to check, byte for byte."""
    w, oracle, long = s.w, s.ctx.oracle, 1 << 18
    real = copy.deepcopy(w.oracle.objects[("verification-profile", s.catalog().profile_ref["sha256"])])
    raw, execution, targets = (json.loads(w.oracle.objects[("blob", item["blob"]["sha256"])]) for item in (real["profile"], real["execution"], real["comparator"]["targets"]))
    names = ["".join(name) for name in itertools.islice(itertools.product("0123456789abcdefghijklmnopqrstuvwxyz", repeat=3), long // 8)]

    def profile(more: Any, execution: Any, targets: Any, sort: bool = True) -> dict[str, Any]:
        """`more` = a member of the first document, whose id covers it; its text out of order where not `sort`."""
        body = {**raw, "zz": more}
        body["id"] = "sha256:" + hashlib.sha256(oracle.canonical({key: value for key, value in body.items() if key != "id"})).hexdigest()
        text = oracle.canonical(body) if sort else json.dumps(body, separators=(",", ":")).encode()
        payload: dict[str, Any] = {**copy.deepcopy(real), "profile_id": body["id"]}
        for item, data in ((payload["profile"], text), (payload["execution"], oracle.canonical(execution)), (payload["comparator"]["targets"], oracle.canonical(targets))):
            item["blob"] = w.stage_blob(data)
        return {"type": "provision", "caller_id": w.founder, "record": w.stage_record("verification-profile", payload)}

    commands = [profile([0] * (long // 2), {**execution, "zz": [0] * (long // 2)}, {**targets, "zz": [0] * (long // 2)}),
                profile(["a"] * (long // 4), {**execution, "zz": [[]] * (long // 3)}, {**targets, "zz": dict.fromkeys(names, 0)}),
                profile(dict.fromkeys(reversed(names), 0), execution, targets, sort=False),
                profile(0, {**execution, "profile_id": ":" * 65536}, targets)]
    s.watch(lambda: s.singles([(command, {}) for command in commands]), *["!caller_reference"] * len(commands))


def supplied_rows(s: Scene) -> None:
    """16 admissions name four row revisions (520 keys below them) that commands between them write."""
    s.catalog()
    s.batch(s.mix(["request"], 4))
    rows = s.rows[-4:]
    for row in rows:
        s.batch([s.claim(row) for _ in range(64)])
    coming = [s.ctx.oracle.reference("row-revision", {
        **row["payload"], "state": "queued", "revision": row["next"] + 1, "seq": s.w.state.change + 1 + i}) for i, row in enumerate(rows)]
    named = s.naming(coming, 16)
    commands = [*named[:8], *(s.update(row, "release", "queued") for row in rows), *named[8:]]
    s.watch(lambda: s.batch(commands), "!corrupt*8 updated*4 !caller_reference*8")
    if [row["record"] for row in rows] != coming:
        s.stage.problems.append("the revisions named are not those written")


def supplied_answer(s: Scene) -> None:
    base(s)
    s.refilled()
    command = s.answered()
    s.watch(lambda: s.batch([(command, {})]), "answer")


def queue_chase(text: str) -> Callable[[Scene], None]:
    """A creator with two long texts, then changes of its row, drained apart."""
    def play(s: Scene) -> None:
        s.batch([s.make("request")])
        creator = s.said(text, note=text)
        row = {"id": s.tape[s.spent], "miss": False, "revision": 1, "next": 1, "events": 0, "number": 0, "state": "queued", "resolved": False}
        commands = [creator, s.claim(row), s.claim(row), s.update(row, "release", "queued")]
        s.watch(lambda: (s.queued(commands), s.drained()), *["pending"] * 4, "created", *["updated"] * 3)
    return play


def queue_noops(s: Scene) -> None:
    s.queued([({"type": "noop", "caller_id": s.w.founder}, {})] * 1025)
    s.watch(s.drained, "noop*1024", "noop")


def queue_resolves(s: Scene) -> None:
    """Resolutions that name their own audits, the last behind 256 others (100 on a native store: 1,024 temporary names)."""
    s.batch(s.mix(["miss"], 101 if s.backend == "native" else 257))
    s.refilled()
    commands = [s.resolution(row, "r") for row in s.rows]
    s.queued(commands[:-1])
    s.watch(lambda: (s.queued(commands[-1:]), s.drained()), "pending", *s.drains("updated", len(commands)))


def queue_completions(s: Scene) -> None:
    """A drain beside 1,000 answers nobody has taken, then beside none; no reopening between them (it forgets the answers), none of the
    two the first after one (it writes the directories anew)."""
    s.cheap = True
    s.refilled()
    s.batch([s.said("warm")])
    names = s.names
    s.queued([({"type": "noop", "caller_id": s.w.founder}, {})] * 1000)
    s.drained()
    s.names = names  # a noop writes no file
    for word in ("one", "two"):
        commands = [s.said(word), s.said(word + word)]
        s.watch(lambda c=commands: (s.queued(c), s.drained()), "pending", "pending", "created*2")
        s.every("release-completion")


def queue_suffix(s: Scene) -> None:
    """A drain of one ticket before 1,000 others, then before none."""
    s.cheap = True
    for others in (1000, 0):
        s.queued([*s.mix(["request"], 1), *s.mix(["same"], others)])
        s.watch(s.drain, "created")
        s.every("cancel")
        s.waiting, s.line = [], s.fresh()


def queue_close(s: Scene) -> None:
    """A close that settles the queue in three passes."""
    s.queued(s.mix(["request"], 5))
    s.watch(lambda: s.frame({"op": "close"}), "ok")


def queue_tickets(s: Scene) -> None:
    """What each ticket leaves, once every kind has built the constants its first analysis keeps for good."""
    base(s)
    s.refilled()  # those constants are a process's own
    kinds = ("request", "keyed", "miss", "claim", "admit", "hit", "issue", "noop")
    s.queued([s.make(kind) for kind in kinds])
    s.drained()
    commands = [s.make(kind) for kind in kinds]
    s.watch(lambda: s.queued(commands), *["pending"] * 8)


def pinned(s: Scene) -> None:
    """Batches while a pin holds the root before them."""
    base(s)
    s.w.pin()
    commands = [s.make(kind) for kind in ("request", "claim", "miss")]
    s.watch(lambda: s.singles(commands), "created", "updated", "answer")


def limit_byte(s: Scene) -> None:
    """Refused before the analysis reads anything."""
    row = {"id": format(3, "032x"), "next": 1, "state": "queued"}
    commands = [s.said("x" * 65536)[0], s.resolution(row, "x" * 65536)[0], s.said("x")[0]]
    s.watch(lambda: [s.refuse(command) for command in commands], *["ok", REFUSED] * 3)


def limit_long(s: Scene) -> None:
    """The longest texts, refused by their size; an admission's closure cut on the way."""
    commands = [s.said(text * 65536, note=text * 65536)[0] for text in ("x", "\x01")] + [s.wide(256)[0]]
    s.watch(lambda: [s.refuse(command) for command in commands], *["ok", REFUSED] * 3)


def limit_audit(s: Scene) -> None:
    """The first command's lookup finds the second's own audit, 65,536 bytes of principal: encoded once its command fits."""
    row, key = {"id": format(3, "032x"), "next": 1, "state": "queued"}, "d" * 64
    early = s.make("absent")[0]
    early["record"] = {"kind": "challenge", "sha256": key, "bytes": 400}
    late = s.resolution(row, "r")[0]
    late["context"]["actor"]["principal"] = "x" * 65536
    late["resolved"]["request"] = {"kind": "request-record", "sha256": key, "bytes": 400}
    s.watch(lambda: s.batch([(early, {}), (late, {})]), REFUSED)


def limit_exact(s: Scene) -> None:
    base(s)
    command = s.said("x" * 65536)[0]
    s.watch(lambda: s.refuse(command), "ok", "pending")


def model_kinds(s: Scene) -> None:
    """Every command type by itself over a store just opened."""
    base(s)
    s.refill()
    commands = [one(s, kind) for kind in KINDS]
    s.watch(lambda: s.singles(commands), *KINDS.values())


def model_cold(s: Scene) -> None:
    """The first batches after an open: every stream's last leaf, at 200 blocks, is written whole. The store = its live objects alone: for each file, a
    dead one too, the simulation keeps some 800 B more a commit, which is no part of the envelope."""
    s.grow("same", 200, 1)
    fixtures = importlib.import_module("TestsU4.image")
    image = fixtures.Image.from_export(s.session.send({"op": "export"}))
    live = {f"{space}s/{digest[:2]}/{digest[2:]}" for space, digest in image.closure()}
    s.imported(fixtures.Image(files={path: data for path, data in image.files.items() if path in live or "/" not in path}))
    commands = [s.said("one"), s.said("two")]
    s.watch(lambda: s.singles(commands), "created", "created")


def model_batch(s: Scene) -> None:
    commands = s.mix(["request"], 16)
    s.watch(lambda: s.batch(commands), "created*16")


def model_queue(s: Scene) -> None:
    commands = s.mix(["request"], 5)
    s.watch(lambda: (s.queued(commands), s.drained()), *["pending"] * 5, "created*2", "created*2", "created")


def model_cut(s: Scene) -> None:
    """A batch paused with its objects staged, a drain once its root is current."""
    note = s.said("one")
    queued = s.said("x" * 65536)

    def play() -> None:
        s.cut("batch.staged", 1, {"op": "batch", "commands": [note[0]]}, [note[1]])
        s.queued([queued])
        s.waiting = []
        s.cut("current.replaced", 2, {"op": "drain"}, [queued[1]])

    s.watch(play, "stopped", "created", "pending", "stopped", "created")


def model_failed(s: Scene) -> None:
    """The fifth object's write fails: the run ends, its temporary files are removed."""
    command = s.said("x" * 65536)
    s.fault("write", "object_temp", 5, {"errno": 5})
    s.watch(lambda: s.batch([command]), "!stopped")


def model_orphan(s: Scene) -> None:
    """At the path of an object the batch writes lies a file of 4 MiB."""
    image = importlib.import_module("TestsU4.image").genesis_image()
    content = s.said("orphan")[0]["context"]["content"]
    image.files[image.path(s.w.oracle.objects[("request-content", content["sha256"])]["body"])] = b"\xff" * 4 * MIB
    s.imported(image)
    command = s.said("orphan")
    s.watch(lambda: s.batch([command]), "!stopped")


def model_bodies(s: Scene) -> None:
    """Two long texts under a body of two bytes: a record of 786,772 bytes, written to its file."""
    command = s.w.request(statement="\x01" * 65536, raw_body=b"{}", note="\x01" * 65536)
    s.watch(lambda: s.batch([(command, {})]), "created")


def model_origin(s: Scene) -> None:
    """A longer file lies at the path of the new row's origin, two long texts under a body of two bytes."""
    image = importlib.import_module("TestsU4.image").genesis_image()

    def make() -> dict[str, Any]:
        return s.w.request(statement="\x01" * 65536, raw_body=b"{}", note="\x01" * 65536)
    command = make()
    s.imported(image, lambda: {image.path(s.origin(command, s.tape[0])): b"\xff" * MIB})
    command = make()
    s.watch(lambda: s.batch([(command, {})]), "!stopped")


def model_blob(present: bool) -> Callable[[Scene], None]:
    """A body of 1 MiB, the batch's longest object: written to its file, or `present` there + compared with it."""
    def play(s: Scene) -> None:
        body = b"y" * MIB
        if present:
            image = importlib.import_module("TestsU4.image").genesis_image()
            image.put_blob(body)
            s.imported(image)
        command = s.bodied("blob", body)
        s.w.stage_blob(body)
        s.watch(lambda: s.batch([command]), "created")
    return play


def model_ended(s: Scene) -> None:
    """A run whose forecast ends in a driver diagnostic (E-A50): it answers nothing."""
    command = s.said("x" * 65536)[0]
    empty = s.config()
    empty["entropy"]["ids"] = []
    s.frame({"op": "close"})
    s.session.send(empty).ok()
    s.session.send({"op": "open"}).ok()
    command = s.said("x" * 65536)[0]
    s.fault("entropy", "store", 1, {"short": 1})
    s.watch(lambda: s.ended({"op": "batch", "commands": [command]}), "ended")


def native_failed(s: Scene) -> None:
    """The directory of an object of 65,536 bytes takes no new name: the run ends, its temporary files are removed."""
    command = s.said("x" * 65536)
    image = importlib.import_module("TestsU4.image").genesis_image()
    shard = s.place / Path(image.path(command[0]["context"]["content"])).parent
    shard.mkdir(mode=0o500, parents=True, exist_ok=True)
    shard.chmod(0o500)
    s.watch(lambda: s.batch([command]), "!stopped")


@dataclass
class Cell:
    play: Callable[[Scene], None]
    limits: dict[str, int] = field(default_factory=dict)
    refills: bool = False  # the history outlives one id tape: the probe itself is measured
    tickets: bool = False  # what an enqueue leaves is held to the queue's charge
    exact: bool = False  # the last frame again at a limit of its bound, then at one byte less
    flat: bool = False  # two drains, beside 1,000 others, then beside none: the first peaks no higher, though the history grew
    slow: bool = False  # an hour or more under the observer: played when named
    model: bool = False  # on the model backend, its simulated files + events inside the peak (`medium` = what those files gained)
    only: str = ""  # the one backend that plays it ("pure": `apply`, or a history whose reopening passes a run's observation limits, V15)


ONE = {"batch_commands": 1}
CELLS: dict[str, Cell] = {
    "kinds/batch": Cell(kinds_batch, ONE), "kinds/apply": Cell(kinds_apply, only="pure"), "kinds/queue": Cell(kinds_queue, ONE), "kinds/one": Cell(kinds_one),
    "refused/records": Cell(refused_records, ONE), "refused/absent": Cell(refused_absent), "refused/basis": Cell(refused_basis, ONE),
    "text/requests": Cell(text_requests, ONE), "text/bodies": Cell(text_bodies, ONE), "text/rows": Cell(text_rows, ONE), "text/reopened": Cell(text_reopened), "text/blobs": Cell(text_blobs, ONE),
    "batches/noops": Cell(batches("noop", 1, 16, 1024)), "batches/requests": Cell(batches("request", 2, 16, 64, 256)),
    "batches/replays": Cell(batches("same", 1, 64, 512)),
    "leaf/first": Cell(grown_leaf(1), ONE), "leaf/half": Cell(grown_leaf(62), ONE), "leaf/full": Cell(leaf_full, {"batch_retained_bytes": 64 * MIB}, only="pure"),
    "due/first": Cell(due_first, {"tail_operations": 1024}), "due/later": Cell(due_later, {"tail_operations": 40}),
    "due/split": Cell(due_split, {"tail_operations": 2, **ONE}), "due/merge": Cell(due_merge, {"tail_operations": 3}, refills=True, only="pure"),
    "attempts/some": Cell(attempts(0, 63, 510)), "attempts/leaf": Cell(attempts(126)),
    "closure/wide": Cell(closure_wide, ONE), "closure/profile": Cell(closure_profile), "closure/documents": Cell(closure_documents, ONE),
    "closure/deep": Cell(closure_deep(False), ONE, slow=True), "closure/same": Cell(closure_deep(True), ONE, slow=True),
    "supplied/rows": Cell(supplied_rows), "supplied/answer": Cell(supplied_answer),
    "queue/chase": Cell(queue_chase("x" * 65536), ONE), "queue/chase-escaped": Cell(queue_chase("\x01" * 65536), ONE),
    "queue/noops": Cell(queue_noops, {"queue_commands": 1100}), "queue/resolves": Cell(queue_resolves), "queue/completions": Cell(queue_completions, flat=True),
    "queue/suffix": Cell(queue_suffix, {"queue_commands": 1100, **ONE}, flat=True), "queue/close": Cell(queue_close, {"batch_commands": 2}),
    "queue/tickets": Cell(queue_tickets, tickets=True),
    "pinned": Cell(pinned, ONE),
    "limit/byte": Cell(limit_byte, {"batch_retained_bytes": 1}), "limit/audit": Cell(limit_audit, {"batch_retained_bytes": MIB}), "limit/long": Cell(limit_long, {"batch_retained_bytes": 8 * MIB}),
    "limit/exact": Cell(limit_exact, exact=True),
    "model/kinds": Cell(model_kinds, ONE, model=True), "model/cold": Cell(model_cold, model=True), "model/batch": Cell(model_batch, model=True),
    "model/queue": Cell(model_queue, {"batch_commands": 2}, model=True), "model/cut": Cell(model_cut, model=True, only="model"),
    "model/failed": Cell(model_failed, model=True, only="model"), "model/bodies": Cell(model_bodies, model=True), "model/orphan": Cell(model_orphan, model=True), "model/origin": Cell(model_origin, model=True), "model/blob": Cell(model_blob(False), model=True), "model/reused": Cell(model_blob(True), model=True), "model/ended": Cell(model_ended, model=True, only="model"),
    "native/failed": Cell(native_failed, only="native"),
}


def shapes() -> dict[str, tuple[str, int]]:
    """The M4 cohorts, one name per builder."""
    found: dict[str, tuple[str, int]] = {}
    seen = set[Any]()
    for name, shape in m4.SHAPES.items():
        if shape.build in seen or name in ("T1-opN", "T1-opC"):  # the numbers those overflow need no history
            continue
        seen.add(shape.build)
        found["m4/" + name] = (name, 200 if name == "W3" else 32)
    return found


SHAPES = shapes()
LARGER = ("m4/W3", "m4/T1-op")  # their set-up = batches of 100: past what one native run takes (E-A66)


# ---- plays + grades

def played(name: str, ctx: Any, exe: Path, probe: bool, measured: bool, native: bool, limits: dict[str, int]) -> Stage:
    if name in SHAPES:
        shape, x = m4.SHAPES[SHAPES[name][0]], SHAPES[name][1]
        with (tempfile.TemporaryDirectory(prefix="fvapi-active-", dir=os.environ.get("FVAPI_NATIVE_DIR")) as work,
              ctx.transport.Harness(terms.launcher(exe, Path(work) / "store") if native else exe, timeout=7200.0).session("native" if native else "pure") as session):
            stage, fx = Stage(session, exe, probe, measured), m4.Fx(ctx, session, shape.config(x))
            commands = shape.build(fx, x)
            want: list[str] = []

            def play() -> None:
                header = session.send({"op": "batch", "commands": commands}).header
                want.extend(m4.tags(header) if header.get("decision") == "ok" else [str(header.get("error"))])

            stage.watch(play)
            if want != (shape.want(x) if callable(shape.want) else shape.want):
                stage.problems.append(f"tags {want}")
            stage.want = [frame["outcome"] for frame in stage.frames]
            return stage
    cell = CELLS[name]
    backend = "native" if native else "model" if cell.model else "pure"
    scene = Scene(ctx, exe, probe, measured, {"tail_operations": 1024, **cell.limits, **limits}, backend)
    try:
        cell.play(scene)
    finally:
        scene.close()
    return scene.stage


def grade(name: str, told: Stage, seen: Stage, limit: int | None, tickets: bool = False, flat: bool = False) -> tuple[int, float]:
    """Prints each frame's line → (failures, smallest bound / (input + peak))."""
    problems, tight, failed = told.problems + seen.problems, 1e9, 0
    if not len(told.frames) == len(seen.frames) == len(told.want) == len(seen.want):
        problems.append(f"{len(told.frames)} + {len(seen.frames)} frames, {len(told.want)} registered")
    for i, (one, two, want) in enumerate(zip(told.frames, seen.frames, told.want, strict=False)):
        faults = [f"outcome {two['outcome'][:200]!r}, registered {want[:200]!r}"] if two["outcome"] != want else []
        if (one["op"], one["reply"]) != (two["op"], two["reply"]):
            faults.append("the two plays differ")
        line = one["lines"][0] if len(one["lines"]) == 1 and one["lines"][0]["op"] == one["op"] else None
        peak, medium = two.get("peak"), one["medium"]
        if two["op"] == "continue" and not one["lines"] and peak is not None:  # beside all its pause kept, under that frame's bound
            line, peak, medium = told.frames[i - 1]["lines"][0], peak + seen.frames[i - 1]["kept"], medium + told.frames[i - 1]["medium"]
        row: dict[str, Any] = {"cell": name, "i": i, "op": two["op"], "size": two["size"], "outcome": two["outcome"][:80], "peak": peak}
        if peak is None:
            faults.append("not measured")
        elif two["outcome"] == REFUSED:
            # An explicit frame checks nothing deeper than its shape before the analysis: no twin.
            twin = seen.frames[i - 1] if two["op"] == "enqueue" else {"cancelled": True}
            allowed = (limit or 0) + twin.get("peak", 0) + BOOT
            row["allowed"] = allowed
            if not twin["cancelled"] or peak > allowed:
                faults.append("past the limit")
        elif two["cancelled"]:
            pass
        elif line is None or line.get("bound") is None:
            faults.append("no envelope")
        else:
            row |= {"kept": two["kept"], **{key: line[key] for key in ("bound", "input", "k", "waiting", "terms", "work", "met")}}
            used = max(1, line["input"] + peak)
            tight = min(tight, line["bound"] / used)
            row |= {"medium": medium, "ratio": round(line["bound"] / used, 2)}
            if used > line["bound"]:
                faults.append("over its bound")
            if tickets and two["kept"] > 24 * (line["waiting"] + 1) + line["cells"] + REPLACED:
                faults.append("more kept than charged")
        failed += bool(faults)
        print(json.dumps({**row, **({"FAIL": faults} if faults else {})}), flush=True)
    drains = [frame.get("peak", 0) for frame in seen.frames if frame["op"] == "drain"]
    if flat and (len(drains) != 2 or drains[0] > drains[1]):
        problems.append(f"the queue counts: drains {drains}")
    for problem in problems:
        print(json.dumps({"cell": name, "FAIL": problem[:400]}), flush=True)
    return failed + len(problems), tight


def run(name: str, ctx: Any, probe: Path, driver: Path, native: bool) -> tuple[int, int]:
    """One cell → (watched frames, failures)."""
    cell, began = CELLS.get(name, Cell(kinds_batch)), time.monotonic()
    limit = {**cell.limits}.get("batch_retained_bytes")
    itself = cell.refills and not native
    told = played(name, ctx, probe, True, False, native, {})
    failed, tight = grade(name, told, played(name, ctx, probe if itself else driver, itself, True, native, {}), limit, cell.tickets, cell.flat)
    frames = len(told.frames)
    if cell.exact and told.frames[-1]["lines"]:
        bound = told.frames[-1]["lines"][0]["bound"]
        for less, wanted in ((0, told.want[-1]), (1, REFUSED)):
            again = {"batch_retained_bytes": bound - less}
            first, second = played(name, ctx, probe, True, False, native, again), played(name, ctx, driver, False, True, native, again)
            first.want[-1] = wanted
            more, _ = grade(f"{name}-{less}", first, second, bound - less)
            failed, frames = failed + more, frames + len(first.frames)
    print(f"{name}: frames={frames} failed={failed} tightest={tight:.2f} s={time.monotonic() - began:.0f}", flush=True)
    return frames, failed


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(usage=__doc__)
    parser.add_argument("probe", type=Path)
    parser.add_argument("driver", type=Path)
    parser.add_argument("blind", type=Path)
    parser.add_argument("--list", action="store_true")
    parser.add_argument("--told", action="store_true")
    parser.add_argument("--native", action="store_true")
    parser.add_argument("names", nargs="*")
    args = parser.parse_args(argv)
    known = [*CELLS, *SHAPES]
    if args.list:
        print("\n".join(known))
        return 0
    playable = [cell for cell in known if (cell in SHAPES and not (args.native and cell in LARGER))
                or cell in CELLS and (not CELLS[cell].only or (CELLS[cell].only == "native") == args.native)]
    chosen = [cell for cell in playable if any(cell == name or cell.startswith(name + "/") for name in args.names)
              or not args.names and not (cell in CELLS and CELLS[cell].slow)]
    if not chosen or any(not any(cell == name or cell.startswith(name + "/") for cell in known) for name in args.names):
        print(f"active-work: unknown cells {args.names}", file=sys.stderr)
        return 2
    ctx, frames, failed = m4.hp.Ctx(str(args.blind)), 0, 0
    if args.native:
        m4.hp.BATCH = m4.STEP = 39  # as many commands with a row as one native batch takes (E-A66)
        os.environ["FVAPI_STORE_QUIET"] = "1"  # no event log: its pool is another one (E-A59), a service keeps none
    for name in chosen:
        try:
            if args.told:
                began, stage = time.monotonic(), played(name, ctx, args.probe.resolve(), True, False, args.native, {})
                got = [frame["outcome"] for frame in stage.frames]
                more, bad = len(got), int(got != stage.want or bool(stage.problems))
                print(json.dumps({"cell": name, "s": round(time.monotonic() - began), "problems": stage.problems, "outcomes": runs(got),
                                  "bounds": [line.get("bound") for frame in stage.frames for line in frame["lines"]][:12],
                                  **({"FAIL": runs(stage.want)} if bad else {})}), flush=True)
            else:
                more, bad = run(name, ctx, args.probe.resolve(), args.driver.resolve(), args.native)
        except (Exception, SystemExit) as error:  # noqa: BLE001 — one cell that cannot be played fails; the others still run
            print(json.dumps({"cell": name, "FAIL": repr(error)[:600]}), flush=True)
            more, bad = 0, 1
        frames, failed = frames + more, failed + bad
    print(f"active-work: cells={len(chosen)} frames={frames} failed={failed}")
    return 1 if failed or not frames else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
