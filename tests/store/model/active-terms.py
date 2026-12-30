#!/usr/bin/env python3
"""E-A40 T3 (contract docs/contracts/U4A-ea40.md § 7): the envelope's own claims on seeded driver histories, no memory measured.
Every writer frame of the probe executable (tests/store/model/ActiveProbe.lean) is graded:
  decision    admitted iff the printed bound + input charge fit the active limit
  load        the loads kept by the tickets a drain runs >= those of the same commands analyzed at the drain, part by part
  certificate each term kept at a ticket's enqueue >= the same term of its exact envelope when it heads a drain
  later       a checkpoint priced for a ticket behind any frame >= the same one priced after that frame, index by index
  selection   the drained count = the longest prefix a linear search finds
  produced    what the writer added (records by kind, bytes, references, objects) <= the terms that pay for it
  reached     the closures the guard walks behind the writer, over all the frame left <= the parts that pay for them
  refusal     a refused frame leaves queue, blocks, objects as they were
  directory   the priced chunk-directory shapes = the production builder's, up to 1,048,577 chunks
Usage: active-terms.py PROBE BLIND [--native] [--seed N] [--rounds N] [SCENARIO ...]   (default: every scenario, seed 1, 1 round)
--native = the same histories on real directories (below FVAPI_NATIVE_DIR).
       active-terms.py PROBE BLIND --list
Prints per scenario its counts + each check's smallest allowed / actual, then the last line 'active-terms: frames=.. drains=.. refused=.. failed=..'; rc 1 = a failure."""

from __future__ import annotations

import argparse
import copy
import importlib
import importlib.util
import json
import os
import random
import subprocess
import sys
import tempfile
import time
from collections import Counter
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
TERMS = ("load", "nodes", "due", "widest", "paths", "live", "rebuilt", "objects", "items")  # the last two: counts, before any rounding
LOAD = ("held", "peak", "written", "inserts", "rebuilds", "objects", "links", "events", "requests", "answers", "changes", "open", "keyed",
        "entries", "postings", "itemBytes", "unmet", "audit")
CHUNKS = (1, 2, 127, 128, 129, 255, 256, 257, 5000, 16384, 16385, 1048576)
RECORDS = ("request-record", "row-origin", "row-revision", "row-attempt", "answer", "segment", "history-node/attempts")
STREAMS = tuple("history-node/" + name for name in ("authority", "requests", "answers", "changes"))
WRITERS = ("apply", "batch", "enqueue", "drain", "close")


def part_cost(size: int) -> int:
    """`ActiveWork.partCost`: the bytes of index chunks + the references they can hold."""
    return size + 384 * (size // 84)


def load(name: str, path: Path) -> Any:
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


hp = load("hist_probe", HERE / "hist-probe.py")


def launcher(driver: Path, root: Path) -> Path:
    """The driver on the store directory `root`, whatever its arguments; `exec`: the session's process = the driver."""
    script = root.with_suffix(".sh")
    script.write_text(f'#!/bin/bash\nexec "{driver}" dev store run --backend native --root "{root}"\n')
    script.chmod(0o755)
    return script


class Line:
    """The basis a command must name, `generation` = the last one committed before it: a group = one commit; its commands see
    the group's earlier ones as staged."""

    def __init__(self, generation: int, operation: int, catalog: int, group: int) -> None:
        self.generation, self.operation, self.catalog, self.group = generation, operation, catalog, group
        self.position, self.dirty = 0, False

    def basis(self, store: str) -> dict[str, Any]:
        return {"store_id": store, "generation": self.generation + self.dirty, "operation": self.operation,
                "decision_operation": self.operation, "catalog_revision": self.catalog}

    def source(self, store: str, placed: bool) -> dict[str, Any]:
        """An answer's basis; one not PLACED leaves its position to the store ⇒ its record outgrows its command (E-A80b)."""
        basis = self.basis(store)
        return basis if placed else {name: value for name, value in basis.items() if name != "decision_operation"}

    def ran(self, commits: bool, admits: bool = False) -> None:
        self.position += 1
        self.operation += commits
        self.catalog += admits
        self.dirty |= commits
        if self.position % self.group == 0 and self.dirty:
            self.generation, self.dirty = self.generation + 1, False


class Fleet:
    """One driver session, its commands built from TestsU4's world, its rows + entries followed from the replies."""

    def __init__(self, ctx: Any, driver: Path, backend: str, seed: int, limits: dict[str, int]) -> None:
        self.ctx, self.random, self.backend, self.driver = ctx, random.Random(seed), backend, driver
        self.work = tempfile.TemporaryDirectory(prefix="fvapi-active-", dir=os.environ.get("FVAPI_NATIVE_DIR"))
        self.place, self.sources = Path(self.work.name) / "store", dict[tuple[Any, ...], None]()
        self.limits = {name: ctx.oracle.MAX for name in ("queue_retained_bytes", "batch_retained_bytes", "queue_reply_bytes",
                                                         "reply_bytes", "tail_bytes")}
        self.limits |= {"batch_commands": 1024, "queue_commands": 1024, **limits}
        # A native drain or batch takes as many commands as their widest replies fit one frame: 39 with a row each (E-A66).
        self.group = min(self.limits["batch_commands"], 39 if backend == "native" else 1024)
        self.epoch, self.offset, self.count = 0, 0, Counter[str]()
        self.failures: list[str] = []
        self.tight: dict[str, float] = {}
        self.start()
        self.w = ctx.model.World(self.session, configuration=self.config())
        self.rows: list[dict[str, Any]] = []
        self.entries: list[dict[str, Any]] = []
        self.waiting: list[tuple[dict[str, Any], dict[str, Any]]] = []
        self.serial, self.facts, self.request, self.fixed = 0, None, None, False
        self.cheap, self.contexts = False, dict[str, Any]()
        self.last: dict[str, int] = {}
        self.next: list[str] = []  # the tape's next ids before the last frame
        self.owed: list[bytes] = []  # blobs a waiting command names, still without bytes
        self.line = self.fresh()

    def start(self) -> None:
        driver = launcher(self.driver, self.place) if self.backend == "native" else self.driver
        self.scope = self.ctx.transport.Harness(driver, timeout=7200.0).session(self.backend)
        self.session = self.scope.__enter__()
        if self.backend == "native":
            stage = self.session.stage

            def kept(*source: Any) -> Any:
                self.sources[source] = None
                return stage(*source)
            self.session.stage = kept

    def stop(self) -> None:
        assert self.session.process.stdin is not None
        self.session.process.stdin.close()
        self.session.process.wait(timeout=600)  # a large heap outlives the transport's 3 s
        self.scope.__exit__(None, None, None)

    def config(self) -> dict[str, Any]:
        cfg = self.ctx.oracle.configure(**self.limits)
        self.epoch += 1
        hexed = lambda n: format(n, "032x")  # noqa: E731
        cfg["entropy"]["ids"] = [{"bytes": hexed(self.random.getrandbits(100) << 20 | self.epoch << 11 | i)} for i in range(1024)]
        cfg["entropy"]["temporaries"] = [{"bytes": hexed(10**12 + self.epoch * 4096 + i)} for i in range(1024)]
        cfg["observation_limits"] = {"bytes": 2**24, "events": 65536, "windows": 65536}
        self.ids, self.names = 1024, 1024
        return cfg

    def restart(self) -> None:
        """A new process in the old one's place."""
        self.stop()
        self.start()
        self.w.session, self.offset = self.session, 0

    def close(self) -> None:
        self.stop()
        self.work.cleanup()

    def refill(self) -> None:
        """New entropy: the pure backend's own tape (a probe frame), the others' by a close + open, which reads the store
        back from its objects. A native driver's run has at most 65,536 events (V15) ⇒ a new process, its sources staged again."""
        if self.backend == "pure":
            ids, self.ids = self.config()["entropy"]["ids"], 1024
            assert self.session.process.stdin is not None
            self.session.process.stdin.write(self.ctx.transport.frame({"op": "refill", "ids": [e["bytes"] for e in ids]}))
            return
        self.frame({"op": "close"})
        if self.backend == "native":
            self.restart()
        self.session.send(self.config()).ok()
        self.session.send({"op": "open"}).ok()
        for source in list(self.sources):
            self.session.stage(*source)
        self.last = {}
        self.line = self.fresh()

    # ---- frames

    def lines(self, made: bool) -> tuple[list[dict[str, Any]], list[dict[str, Any]]]:
        """This frame's lines; a `made` line is written after the reply, so it is waited for."""
        fd, text, end = self.session.stderr.fileno(), "", time.monotonic() + 600
        while True:
            data = os.pread(fd, os.fstat(fd).st_size - self.offset, self.offset)
            self.offset += len(data)
            text += data.decode()
            if not made or (text.endswith("\n") and "made " in text) or time.monotonic() > end:
                break
            time.sleep(0.0005)
        rows = text.splitlines()
        return ([json.loads(x[7:]) for x in rows if x.startswith("active ")],
                [json.loads(x[5:]) for x in rows if x.startswith("made ")])

    def fail(self, what: str, detail: Any) -> None:
        if len(self.failures) < 20:
            print(f"  FAIL {what}: {json.dumps(detail)[:1200]}", flush=True)
        self.failures.append(what)

    def covers(self, what: str, allowed: int, actual: int, detail: list[Any]) -> None:
        if actual > allowed:
            self.fail(what, [actual, allowed, *detail])
        if actual:
            self.tight[what] = min(self.tight.get(what, 1e9), round(allowed / actual, 3))

    def frame(self, header: dict[str, Any]) -> tuple[dict[str, Any], dict[str, Any], dict[str, Any] | None]:
        reply = self.session.send(header).header
        installs = header["op"] in ("batch", "drain")
        if self.cheap:
            self.names -= installs * (24 + 3 * len(header.get("commands", "")))
        else:  # a temporary name per new file
            self.names -= installs * (24 + 10 * len(header.get("commands", self.waiting)))
        actives, mades = self.lines(installs)
        if len(actives) != 1 or len(mades) != installs or actives[0]["op"] != header["op"]:
            self.fail("lines", [header["op"], len(actives), len(mades)])
            raise SystemExit("active-terms: the probe did not print one line per writer frame")
        active, made = actives[0], mades[0] if mades else None
        self.next = active.get("next", [])
        self.count["frames"] += 1
        self.count[header["op"]] += 1
        now = {key: active[key] for key in ("waiting", "blocks", "live") if key in active}
        for key, value in self.last.items():
            if key in now and now[key] != value:
                self.fail("refusal", [header["op"], key, value, now[key]])
        self.last = {}
        if made and "made" in made:
            self.produced(active, made)
        if made and "later" in made:
            allowed, actual = made["later"]
            self.covers("later checkpoint", allowed, actual, [active, made])
        if made and "reached" in made and "met" in active:
            keys, edges, cost = made["reached"]
            self.covers("reached closures", 512 * active["keys"] + 256 * active["edges"] + active["met"], 512 * keys + 256 * edges,
                        [active, made])
            self.covers("reached peak", active["work"] + active["met"], cost, [active, made])
        return reply, active, made

    def produced(self, active: dict[str, Any], made: dict[str, Any]) -> None:
        kinds, terms = made["made"], dict(zip(TERMS, active["terms"], strict=True))
        total = lambda names, column: sum(kinds[name][column] for name in names if name in kinds)  # noqa: E731
        index = ("index-chunk", "index-checkpoint", "history-node/checkpoint")
        checks = {
            "records": (total(RECORDS, 1), active["written"] + 4 * 640),
            "nodes": (total(STREAMS, 1) + 384 * total(STREAMS, 3) + 2048 * total(STREAMS, 0), terms["nodes"]),
            "due": (part_cost(total(index[:1], 1)) + total(index[1:], 1) + 384 * total(index[2:], 3) + 2048 * total(index[1:], 0), terms["due"]),
            "widest": (24 * max([kinds[name][2] for name in kinds if name.startswith("history-node") or name in index
                                 or name == "segment"], default=0), max(terms["widest"], 48 * active["record"])),
            "live": (made["live"], active["grown"] + 64 + total(index, 0)),
            "staged": (made["staged"], active["grown"] + 64 + total(index, 0)),
            "generation": (total(("generation",), 1), 4608),
        }
        unknown = set(kinds) - set(RECORDS) - set(STREAMS) - set(index) - {"generation"}
        if unknown:
            self.fail("kinds", sorted(unknown))
        for name, (actual, allowed) in checks.items():
            self.covers("produced " + name, allowed, actual, [active, made])
        self.count["crossings"] += "index-chunk" in kinds

    def admitted(self, active: dict[str, Any], header: dict[str, Any]) -> bool:
        limit = self.limits["batch_retained_bytes"]
        bound, charge = active.get("bound"), active.get("charge")
        fits = bound is not None and bound <= limit and charge is not None and charge <= limit
        busy = header.get("error") == {"tag": "busy", "resource": "batch_retained_bytes"}
        if fits == busy:
            self.fail("decision", [active, header.get("decision"), header.get("error"), limit])
        if header.get("decision") == "error":
            self.count["refused"] += 1
            self.last = {key: active[key] for key in ("waiting", "blocks", "live") if key in active}
        return not busy

    # ---- replies

    def fresh(self) -> Line:
        state = self.w.state
        return Line(state.generation, state.operation, state.catalog, self.group)

    def follow(self, snapshot: dict[str, Any], ran: list[dict[str, Any]], outcomes: list[dict[str, Any]]) -> None:
        state = self.w.state
        state.generation, state.operation = snapshot["generation"], snapshot["last_operation"]
        state.request, state.answer = snapshot["last_request"], snapshot["last_answer"]
        state.change, state.catalog = snapshot["last_change_seq"], snapshot["catalog_revision"]
        for note, outcome in zip(ran, outcomes, strict=True):
            result = outcome.get("result", {})
            self.count["done " + (result.get("tag") or f"error:{note.get('kind', '')}:" + outcome["error"]["tag"])] += 1
            if "row" in result:
                payload = result["row"]["payload"]
                row = next((r for r in self.rows if r["id"] == payload["id"]), None)
                if row is None:
                    row = {"id": payload["id"], "miss": note.get("miss")}
                    self.rows.append(row)
                row.update(revision=payload["revision"], next=payload["revision"], events=payload["attempt_events"],
                           number=payload["attempt_count"], state=payload["state"], resolved="resolved" in payload,
                           payload=payload, record=result["row"]["record"])
            if result.get("tag") == "admitted" and "draft" in note:
                self.entries.append(note["draft"])

    def room(self, commands: list[tuple[dict[str, Any], dict[str, Any]]]) -> None:
        """A native store has a temporary name for each file these commands write; the drivers of a watched part stay."""
        targets = [len(note.get("draft", {}).get("targets", ())) for _, note in commands]
        need = 24 + 10 * len(commands) + 2 * sum(targets)
        if self.backend == "native" and self.names < need and not self.waiting and not self.fixed:
            self.refill()
        self.names -= 2 * sum(targets)

    def batch(self, commands: list[tuple[dict[str, Any], dict[str, Any]]]) -> None:
        for low in range(0, len(commands), self.group):
            part = commands[low:low + self.group]
            self.room(part)
            reply, active, _ = self.frame({"op": "batch", "commands": [command for command, _ in part]})
            if self.admitted(active, reply) and reply["decision"] == "ok":
                self.follow(reply["result"]["snapshot"], [note for _, note in part], reply["result"]["results"])
        self.line = self.fresh()

    def enqueue(self, command: dict[str, Any], note: dict[str, Any]) -> None:
        self.serial += 1
        reply, active, _ = self.frame({"op": "enqueue", "ticket": format(1 << 90 | self.serial, "032x"), "command": command})
        if self.admitted(active, reply) and reply["decision"] == "pending":
            self.waiting.append((note, active))

    def drain(self) -> None:
        reply, active, _ = self.frame({"op": "drain"})
        k = active["k"]
        if not self.waiting:
            return
        if k < 1 or active.get("linear", k) != k:
            self.fail("selection", [k, active.get("linear")])
        for name, kept, now in zip(LOAD, active["kept"], active["now"], strict=True):
            self.covers("load " + name, kept, now, [k, active])
        certificate = self.waiting[0][1]
        for name, kept, exact in zip(TERMS, certificate["terms"], active["head"], strict=True):
            self.covers("certificate " + name, kept, exact, [certificate, active])
        if k > 1 and active["bound"] > self.limits["batch_retained_bytes"]:
            self.fail("prefix", active)
        settled = reply["result"]["settled"]
        if len(settled) != k:
            self.fail("settled", [k, len(settled)])
        ran, self.waiting = self.waiting[:k], self.waiting[k:]
        self.follow(reply["result"]["snapshot"], [note for note, _ in ran], [item["result"] for item in settled])
        if not self.waiting:
            self.line = self.fresh()

    # ---- commands (each with a note: what a success adds to the followed state)

    def context(self, route: str) -> Any:
        """One context per route for growth: its content + audit are the same objects every time."""
        if route not in self.contexts:
            self.contexts[route] = self.w.context(route, b"{}")
        return self.contexts[route]

    def text(self) -> str:
        n = 0 if self.cheap else self.random.choice([0, 1, 40, 700, 3000, 30000, 65536])
        return ("x" if self.random.random() < 0.8 else "\x01") * n

    def catalog(self) -> Any:
        """Profile, challenge + one retained request, once."""
        if self.facts is None:
            self.facts = importlib.import_module("TestsU4.candidates").Candidates(self.w)
            refs = self.facts.descriptors()
            self.batch([({"type": "provision", "caller_id": self.w.founder, "record": ref}, {}) for ref in refs])
            command = self.w.request(statement="retained original request")
            audit = self.w.oracle.audit(command, "request", 202, "queued")
            self.request = self.ctx.oracle.reference("request-record", audit)
            self.w.oracle.objects[("request-record", self.request["sha256"])] = audit
            self.ids -= 1
            self.batch([(command, {})])
        return self.facts

    def live_rows(self, test: Any) -> dict[str, Any] | None:
        rows = [row for row in self.rows if test(row)]
        return self.random.choice(rows) if rows else None

    def draft(self, identity: str, revision: int, targets: int) -> Any:
        """An entry; its evidence names the generation that is to admit it."""
        facts, state = self.catalog(), self.w.state
        module = importlib.import_module("TestsU4.candidates")
        now, state.generation = state.generation, self.line.generation
        try:
            return facts.draft(identity, revision, targets=[module.target(f"s{self.serial}.{j:03d}", j + 1) for j in range(targets)])
        finally:
            state.generation = now

    def attempt(self, row: dict[str, Any]) -> dict[str, Any]:
        row["events"], row["number"] = row["events"] + 1, row["number"] + 1
        return self.w.stage_record("row-attempt", {
            "caller_id": self.w.founder, "row": row["id"], "number": row["number"], "version": 1, "event": row["events"],
            "state": "active", "claimed_ms": 0, "expires_ms": 100})

    def update(self, row: dict[str, Any], action: str, state: str, **fields: Any) -> tuple[dict[str, Any], dict[str, Any]]:
        command = {"type": "row-update", "context": self.context(action), "row": row["id"], "action": action, "state": state,
                   "expected_revision": row["next"], **fields} if self.cheap else self.w.update(
                       row["id"], action=action, state=state, expected_revision=row["next"], **fields)
        row["next"], row["state"] = row["next"] + 1, state
        self.line.ran(True)
        return command, {}

    def make(self, kind: str) -> tuple[dict[str, Any], dict[str, Any]]:
        w, pick, line = self.w, self.random, self.line
        self.serial += 1
        i = self.serial
        if kind in ("request", "keyed", "same"):
            fields: dict[str, Any] = {} if kind == "request" else {"idempotency_key": f"k{i if kind == 'keyed' else 0}"}
            if kind == "request" and pick.random() < 0.3:
                fields["note"] = self.text()
            self.ids -= kind != "same"
            line.ran(True)
            if self.cheap and kind != "same":
                return {"type": "request", "context": self.context("request"), "statement": "s", **fields}, {}
            return w.request(statement=(self.text() or f"s{i}") if kind != "same" else "same", **fields), {}
        if kind in ("miss", "coal"):
            key = {"statement_digest": "sd1:" + format(i if kind == "miss" else pick.randrange(4), "064x")}
            basis = line.source(w.state.store_id, i % 2 == 0)
            command = {"type": "lookup-miss", "context": self.context("lookup"), "keys": key, "basis": basis} if self.cheap \
                else w.miss(key, basis=basis)
            command["expected_catalog_revision"] = line.catalog
            self.ids -= self.spends(kind)
            line.ran(True)
            return command, {"miss": True}
        if kind == "claim" and (row := self.live_rows(lambda r: r["state"] in ("queued", "being_proved"))):
            return self.update(row, "claim", "being_proved", attempt=self.attempt(row))
        if kind == "decline" and (row := self.live_rows(lambda r: r["state"] == "queued")):
            return self.update(row, "decline", "declined", reason=self.text()[:4096] or "r")
        if kind == "release" and (row := self.live_rows(lambda r: r["state"] in ("declined", "being_proved"))):
            return self.update(row, "release", "queued")
        if kind == "resolve" and (row := self.live_rows(lambda r: r["miss"] and not r["resolved"] and r["state"] == "queued")):
            command, note = self.update(row, "resolve", "queued", resolved={"statement": self.text() or "r"})
            audit = w.oracle.audit(command, "resolve", 200, "row_updated")
            command["resolved"]["request"] = self.ctx.oracle.reference("request-record", audit)
            if pick.random() < 0.5:
                w.stage_record("request-record", audit)
            row["resolved"] = True
            return command, note
        if kind in ("admit", "wide", "closing"):
            facts = self.catalog()
            line = self.line
            n = pick.choice([1, 2, 30, 200, 256][:3 if self.backend == "native" else 5]) if kind == "wide" else 1
            old = pick.choice(self.entries) if self.entries and kind == "admit" and pick.random() < 0.4 else None
            identity, revision = (old["id"], old["revision"] + 1) if old else (f"e{i}", 1)
            draft = self.draft(identity, revision, n)
            row = self.live_rows(lambda r: r["state"] in ("queued", "being_proved")) if kind == "closing" else None
            command = facts.admit(draft, row={"id": row["id"], "expected_revision": row["next"]} if row else None)
            if row:
                row["next"], row["state"] = row["next"] + 1, "added"
            line.ran(True, True)
            return command, {"draft": draft.entry}
        if kind in ("hit", "check", "issue") and self.entries:
            facts, entry = self.catalog(), pick.choice(self.entries)
            line = self.line
            if kind == "issue":
                issue = importlib.import_module("TestsU4.issue_fixture")
                receipt = issue.delivery(w, self.request, entry, facts.profile_ref, at_ms=i)
                line.ran(True)
                return {"type": "issue-reference", "caller_id": w.founder, "receipt": receipt}, {}
            basis = line.source(w.state.store_id, i % 2 == 0)
            command = facts.lookup(entry) if kind == "hit" else facts.check_answer(entry, data=self.text().encode() or b"\x00")
            command.update(basis=basis, expected_catalog_revision=line.catalog)
            self.ids -= 1
            line.ran(True)
            return command, {}
        if kind == "late":  # its body has no bytes until a later stage
            command = w.request(statement=self.text() or "l")
            data = pick.randbytes(pick.choice([1, 5000, 65536]))
            content = {**w.oracle.objects[("request-content", command["context"]["content"]["sha256"])], "body": self.ctx.oracle.blob(data)}
            command["context"]["content"] = w.stage_record("request-content", content)
            self.owed.append(data)
            self.ids -= 1
            line.ran(True)
            return command, {}
        if kind == "conflict" and self.rows:  # accepted, then refused by its decision: it writes nothing
            line.ran(False)
            return w.update(self.rows[0]["id"], action="release", state="queued", expected_revision=10**9), {"kind": "conflict"}
        if kind == "absent":
            line.ran(False)
            return {"type": "provision", "caller_id": w.founder, "record": {
                "kind": "challenge", "bytes": 400, "sha256": format(pick.randrange(3), "064x")}}, {}
        if kind == "wrong":  # a record its reference gives another length, another kind; a blob likewise
            command = w.request(statement=self.text() or "w")
            origin = {"caller_id": w.founder, "id": format(i, "032x"), "origin": "request", "keys": {}, "created_ms": 0,
                      "request": self.ctx.oracle.reference("request-record", w.oracle.audit(command, "request", 202, "queued")),
                      "statement": command["statement"], "note": self.text()}
            ref = w.stage_record("row-origin", origin)
            if pick.random() < 0.5:
                ref = {**ref, "bytes": 1}
            content = copy.deepcopy(w.oracle.objects[("request-content", command["context"]["content"]["sha256"])])
            content["body"]["bytes"] += pick.choice([1, 10**9])
            line.ran(False)
            if pick.random() < 0.5:
                command["context"]["content"] = w.stage_record("request-content", content)
                return command, {}
            return {"type": "provision", "caller_id": w.founder, "record": {**ref, "kind": "challenge"}}, {}
        line.ran(False)
        return {"type": "noop", "caller_id": w.founder}, {}

    @staticmethod
    def spends(kind: str) -> int:
        """Ids one command can take: a row, an answer."""
        return {"miss": 2, "coal": 1, "request": 1, "keyed": 1, "hit": 1, "check": 1}.get(kind, 0)

    def supply(self) -> None:
        for data in self.owed:
            self.w.stage_blob(data)
        self.owed = []

    def settle(self, junk: bool = True) -> None:
        """Drains the queue, stage frames in between."""
        self.supply()
        while self.waiting:
            if junk and self.random.random() < 0.5:
                self.w.stage_blob(self.random.randbytes(self.random.choice([1, 50, 5000])))
            self.drain()

    def chase(self, number: int) -> None:
        """A creator, then commands on the row it will create, all of them waiting at once."""
        creator, note = self.make(self.random.choice(["request", "request", "miss"]))
        self.enqueue(creator, note)
        keys = creator.get("keys")
        row = {"id": self.next[0], "miss": keys is not None, "revision": 1, "next": 1, "events": 0, "number": 0, "state": "queued",
               "resolved": False}
        others, self.rows = self.rows, [row]
        for _ in range(number):
            moves = {"queued": ["claim", "claim", "decline", "closing"] + ["resolve"] * 2 * (row["miss"] and not row["resolved"]),
                     "being_proved": ["claim", "claim", "release", "closing"], "declined": ["release"]}.get(row["state"])
            if not moves:
                break
            if keys and self.random.random() < 0.3:
                again = self.w.miss(keys, basis=self.line.basis(self.w.state.store_id))
                again["expected_catalog_revision"] = self.line.catalog
                self.ids -= 1
                self.line.ran(True)
                row["next"] += row["state"] in ("queued", "being_proved")
                self.enqueue(again, {"miss": True, "kind": "again"})
            else:
                pick = self.random.choice(moves)
                command, note = self.make(pick)
                self.enqueue(command, {**note, "kind": pick})
        self.rows = [*others, row]
        self.settle()

    def naming(self, records: list[dict[str, Any]], number: int) -> list[tuple[dict[str, Any], dict[str, Any]]]:
        """Admissions whose evidence lists row revisions instead (refused once their closure is read)."""
        facts, self.serial = self.catalog(), self.serial + 1
        draft = self.draft(f"n{self.serial}", 1, 1)
        receipt = {**self.w.oracle.objects[("admission-receipt", draft.receipt["sha256"])],
                   "evidence": {**facts.head({"name": "changes"}, records), "count": 1}}
        command = facts.admit(draft)
        command["receipt"] = self.w.stage_record("admission-receipt", receipt)
        return [(command, {})] * number

    def answered(self) -> dict[str, Any]:
        """A certified check whose receipt names the audit + the answer the check itself writes, neither of them staged."""
        w, facts, real = self.w, self.catalog(), self.w.stage_record
        self.batch([({"type": "noop", "caller_id": w.founder}, {})])  # its line holds the ids to come
        w.oracle.ids, w.oracle.position = [{"bytes": self.next[0]}], 0
        w.stage_record = lambda kind, payload: (self.ctx.oracle.reference(kind, payload) if kind in ("answer", "request-record")
                                                else real(kind, payload))
        try:
            command = facts.check_answer(self.random.choice(self.entries), status="kernel_certificate")
        finally:
            del w.stage_record
        self.ids -= 1
        return command

    def origin(self, command: dict[str, Any], row: str) -> dict[str, Any]:
        """The origin record a request will write under this row id."""
        audit = self.w.oracle.audit(command, "request", 202, "queued")
        return self.ctx.oracle.reference("row-origin", {
            "caller_id": self.w.founder, "id": row, "origin": "request", "keys": {}, "created_ms": command["context"]["received_ms"],
            "request": self.ctx.oracle.reference("request-record", audit), **{key: command[key] for key in ("statement", "note") if key in command}})

    # ---- histories

    def mix(self, kinds: list[str], number: int) -> list[tuple[dict[str, Any], dict[str, Any]]]:
        return [self.make(self.random.choice(kinds)) for _ in range(number)]

    def grow(self, kind: str, number: int, step: int = 512) -> None:
        self.cheap = True
        while number:
            now = min(number, step, self.ids // self.spends(kind) if self.spends(kind) else number)
            if self.backend != "pure":
                now = min(now, (self.names - 24) // 3)
            if now <= 0:
                self.refill()
                continue
            self.batch(self.mix([kind], now))
            number -= now
        self.cheap = False

    def rounds(self, kinds: list[str], number: int, *, queue: int = 12, junk: bool = True) -> None:
        """Explicit batches, then a queue drained with stage frames between its drains."""
        for _ in range(number):
            if self.ids < 4 * queue or self.backend != "pure" and self.names < 24 + 24 * 2 * queue + 20 * queue:
                self.refill()
            self.batch(self.mix(kinds, self.random.choice([1, 1, 2, 5, queue])))
            behind = self.mix(kinds, self.random.randrange(1, queue + 1))
            self.room(behind)
            for command, note in behind:
                self.enqueue(command, note)
            if junk and self.random.random() < 0.4:
                self.enqueue(*self.make("late"))
            self.settle(junk)


COMMON = ["request", "request", "keyed", "same", "miss", "coal", "claim", "decline", "release", "resolve", "noop"]
ALL = [*COMMON, "claim", "admit", "wide", "closing", "hit", "check", "issue", "absent", "wrong"]
MIB = 1 << 20


def small(fleet: Fleet, rounds: int) -> None:
    fleet.rounds(ALL, 12 * rounds)


def streams(fleet: Fleet, rounds: int) -> None:
    """The authority + request streams across 128 blocks, some of them never written by the tickets that could have."""
    fleet.batch(fleet.mix(["request", "keyed"], 6))
    fleet.grow("same", 112, 1)
    for _ in range(8):
        for command, note in [*fleet.mix(["conflict"], 3), *fleet.mix(["same"], 2)]:
            fleet.enqueue(command, note)
        fleet.settle(junk=False)
    fleet.rounds(["same", "claim", "release", "noop"], 6 * rounds, queue=4)
    fleet.rounds(ALL, 4 * rounds, queue=6)


def attempts(fleet: Fleet, rounds: int) -> None:
    """One row across 128 attempts (each claim reads them all)."""
    fleet.batch(fleet.mix(["request"], 1))
    row = fleet.rows[0]
    for _ in range(122):
        fleet.batch([fleet.update(row, "claim", "being_proved", attempt=fleet.attempt(row))])
    fleet.rounds(["claim", "claim", "same", "noop"], 3 * rounds, queue=4)
    fleet.rounds(ALL, 2 * rounds, queue=6)


def answers(fleet: Fleet, rounds: int) -> None:
    """The answer + change streams across 128 blocks; misses coalescing onto four rows."""
    fleet.grow("coal", 104, 1)
    fleet.rounds(["coal", "miss", "decline", "release", "resolve", "claim"], 8 * rounds, queue=4)


def targets(fleet: Fleet, rounds: int) -> None:
    """Posting parts past 1,024 items: splits, both sides."""
    for _ in range(6):
        fleet.batch(fleet.mix(["wide"], 2))
    fleet.rounds(["wide", "admit", "hit", "check", "issue", "same"], 8 * rounds, queue=5)


def parts(fleet: Fleet, rounds: int) -> None:
    """Row, key + open-miss parts past 1,024 items, then closures that merge + borrow; stores reopened."""
    fleet.grow("keyed", 700)
    fleet.grow("miss", 900)
    fleet.rounds([*COMMON, "closing"], 2 * rounds, queue=6)
    for _ in range(4):
        fleet.grow("decline", 120)
        fleet.rounds(["decline", "decline", "miss", "keyed", "resolve"], 1 * rounds, queue=6)
    fleet.rounds(ALL, 3 * rounds, queue=6)


def behind(fleet: Fleet, rounds: int) -> None:
    """Rows changed while their creators wait: long texts, attempts, resolutions, a closing admission."""
    fleet.catalog()
    for _ in range(14 * rounds):
        if fleet.ids < 64:
            fleet.refill()
        fleet.chase(fleet.random.randrange(1, 9))


def equal(fleet: Fleet, rounds: int) -> None:
    """A budget that admits one ticket admits every later equal one (blind C20): the same bound behind any other ticket. The first
    one's is lower by the installed objects it may leave out while nothing waits (E-A55): at an empty store by nothing."""
    empty = True
    for turn in range(3 * rounds):
        for command in (fleet.make("same")[0], fleet.make("request")[0], {"type": "noop", "caller_id": fleet.w.founder}):
            for _ in range(24):
                fleet.enqueue(command, {})
            first, *later = [active["bound"] for _, active in fleet.waiting]
            if len(later) != 23 or len(set(later)) != 1 or first > later[0] or (empty and first != later[0]):
                fleet.fail("equal tickets", [turn, command["type"], first, sorted(set(later))])
            empty = False
            fleet.settle(junk=False)
            fleet.ids -= 24


def first(fleet: Fleet, rounds: int) -> None:
    """Tickets that wait at an empty store: those ahead begin the streams + the indexes."""
    for command, note in fleet.mix(["miss", "request", "same", "noop"], 24 * rounds):
        fleet.enqueue(command, note)
    fleet.settle(junk=False)


def share(fleet: Fleet, rounds: int) -> None:
    """Tickets of which a drain can take several, never all: each holds a body of its own."""
    for turn in range(2 * rounds):
        for i in range(8):
            fleet.ids -= 1
            fleet.enqueue(fleet.w.request(statement=f"{turn}.{i}", raw_body=f"{turn}.{i}".encode() + b"y" * 4_000_000), {})
        before = fleet.count["drain"]
        fleet.settle(junk=False)
        if not 1 < fleet.count["drain"] - before < 8:
            fleet.fail("shared", ["not several of the tickets in one drain", fleet.count["drain"] - before])


def again(fleet: Fleet, rounds: int) -> None:
    """The widest part of an index is dirty when a ticket is certified; a checkpoint of the tickets ahead turns it clean, so
    that ticket's own checkpoint can count it twice. One part of long keys, five of short ones; tickets too heavy to share."""
    def keyed(key: str) -> tuple[dict[str, Any], dict[str, Any]]:
        fleet.ids -= 1
        return {"type": "request", "context": fleet.context("request"), "statement": "s", "idempotency_key": key}, {}

    long, bulk, fleet.cheap = "\x01" * 65536, b"y" * 15_000_000, True
    # Appends split a part of 1,025 items at 512: five parts of short keys, then one of 1,000 long ones.
    keys = [f"a{i:05d}" for i in range(2560)] + [f"z{i:05d}" + "z" * 110 for i in range(1000)]
    for low in range(0, len(keys), 100):
        if fleet.ids < 200:
            fleet.refill()
        fleet.batch([keyed(key) for key in keys[low:low + 100]])
    for turn in range(3 * rounds):
        fleet.batch(fleet.mix(["same"], 2))  # crosses: every part is clean
        fleet.batch([keyed(f"z00500.{turn}" + "z" * 100)])
        for i, optional in enumerate(({}, {}, {"idempotency_key": f"z00501.{turn}" + "z" * 100})):
            fleet.ids -= 1
            command = fleet.w.request(statement=long, raw_body=b"{}", note=long, **optional)
            command["context"] = fleet.w.context("request", bulk + f"b{turn}.{i}".encode(), query=bulk + f"q{turn}.{i}".encode())
            fleet.enqueue(command, {})
        before = fleet.count["drain"]
        fleet.settle(junk=False)
        if fleet.count["drain"] - before != 3:
            fleet.fail("shared", ["tickets share a drain: no checkpoint of the ones ahead", fleet.count["drain"] - before])


def supplied(fleet: Fleet, rounds: int) -> None:
    """Explicit batches with references, through records staged ahead, to a record another command of the batch writes."""
    fleet.batch(fleet.mix(["admit"], 1))
    for turn in range(6 * rounds):
        fleet.batch(fleet.mix(["request"], 1))
        row = fleet.rows[-1]
        for _ in range((1, 6, 30)[turn % 3]):
            fleet.batch([fleet.update(row, "claim", "being_proved", attempt=fleet.attempt(row))])
        payload = {**row["payload"], "state": "queued", "revision": row["next"] + 1, "seq": fleet.w.state.change + 1}
        coming = fleet.ctx.oracle.reference("row-revision", payload)
        named = fleet.naming([coming], 6)
        cut = fleet.random.randrange(7)
        fleet.batch([*named[:cut], fleet.update(row, "release", "queued"), *named[cut:]])
        if row["record"] != coming:
            fleet.fail("supplied revision", [row["record"], coming])
    # A key named under another kind before the request that writes its record: the guard decodes what it finds there.
    fleet.batch([({"type": "noop", "caller_id": fleet.w.founder}, {})])  # its line holds the ids to come
    command = fleet.w.request(statement="\x01" * 65536, raw_body=b"{}", note="\x01" * 65536)
    coming = fleet.origin(command, fleet.next[0])
    early = {"type": "provision", "caller_id": fleet.w.founder, "record": {**coming, "kind": "challenge", "bytes": 1}}
    fleet.ids -= 1
    fleet.batch([*[(early, {})] * 3, (command, {})])
    if fleet.rows[-1]["payload"]["origin"] != coming:
        fleet.fail("supplied origin", [fleet.rows[-1]["payload"]["origin"], coming])
        command, answers, refused = fleet.answered(), fleet.count["done answer"], fleet.count["refused"]
        fleet.enqueue(command, {})  # no certificate over a record without bytes
        fleet.batch([(command, {})])
        if (fleet.count["done answer"], fleet.count["refused"]) != (answers + 1, refused + 1):
            fleet.fail("supplied answer", dict(fleet.count))


def reopened(fleet: Fleet, rounds: int) -> None:
    """Stores read back from their objects: no stream written in this lineage, every part clean."""
    fleet.grow("keyed", 60)
    for _ in range(4 * rounds):
        fleet.refill()
        fleet.rounds(COMMON, 1, queue=6)


SCENARIOS: dict[str, tuple[Any, str, dict[str, int]]] = {
    "small": (small, "pure", {"tail_operations": 1024}),
    "small-cross": (small, "pure", {"tail_operations": 1}),
    "small-tail": (small, "pure", {"tail_operations": 7, "batch_commands": 3}),
    "small-bytes": (small, "pure", {"tail_bytes": 9000, "batch_commands": 2}),
    "small-tight": (small, "pure", {"batch_retained_bytes": 16 * MIB, "tail_operations": 9}),
    "small-one": (small, "pure", {"batch_retained_bytes": 64 * MIB, "batch_commands": 1, "tail_operations": 4}),
    "streams": (streams, "pure", {"tail_operations": 1024}),
    "streams-one": (streams, "pure", {"tail_operations": 3, "batch_commands": 1}),
    "answers": (answers, "pure", {"tail_operations": 40, "batch_commands": 2}),
    "targets": (targets, "pure", {"tail_operations": 2}),
    "targets-one": (targets, "pure", {"tail_operations": 5, "batch_commands": 1}),
    "parts": (parts, "pure", {"tail_operations": 1}),
    "parts-some": (parts, "pure", {"tail_operations": 60}),
    "parts-one": (parts, "pure", {"tail_operations": 3, "batch_commands": 1}),
    "parts-tight": (parts, "pure", {"tail_operations": 1200, "batch_retained_bytes": 28 * MIB, "batch_commands": 90}),
    "behind": (behind, "pure", {"tail_operations": 1024, "batch_commands": 3}),
    "behind-one": (behind, "pure", {"tail_operations": 3, "batch_commands": 1}),
    "supplied": (supplied, "pure", {"tail_operations": 1024}),
    "equal": (equal, "pure", {"tail_operations": 1024}),
    "share": (share, "pure", {"tail_operations": 1024, "batch_retained_bytes": 36 * 10**6}),
    "again": (again, "pure", {"tail_operations": 1, "batch_retained_bytes": 120 * 10**6}),
    "first": (first, "pure", {"tail_operations": 1024, "batch_commands": 1}),
    "first-cross": (first, "pure", {"tail_operations": 2, "batch_commands": 1}),
    "reopened": (reopened, "model", {"tail_operations": 40, "batch_commands": 6}),
    "attempts": (attempts, "pure", {"tail_operations": 1024}),
    "attempts-one": (attempts, "pure", {"tail_operations": 5, "batch_commands": 1}),
}


# A native driver's run holds at most 65,536 events (V15): it cannot open the stores these build.
MODEL_ALONE = ("answers", "parts", "parts-some", "parts-one", "parts-tight", "again")


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(usage=__doc__)
    parser.add_argument("driver", type=Path)
    parser.add_argument("blind", type=Path)
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--rounds", type=int, default=1)
    parser.add_argument("--list", action="store_true")
    parser.add_argument("--native", action="store_true")
    parser.add_argument("names", nargs="*")
    args = parser.parse_args(argv)
    if args.list:
        print("\n".join(SCENARIOS))
        return 0
    unknown = set(args.names) - set(SCENARIOS)
    if unknown:
        print(f"active-terms: unknown scenarios {sorted(unknown)}", file=sys.stderr)
        return 2
    ctx, total = hp.Ctx(str(args.blind)), Counter[str]()
    shapes = subprocess.run([args.driver.resolve(), "directory", *map(str, CHUNKS)], capture_output=True, text=True, check=False)
    print(f"directory: {shapes.stdout.count('directory ')} shapes rc={shapes.returncode}", flush=True)
    failed = int(shapes.returncode != 0 or shapes.stdout.count("directory ") != len(CHUNKS))
    if failed:
        print(shapes.stdout + shapes.stderr, flush=True)
    os.environ["FVAPI_PROBE_MADE"] = "1"
    beyond = MODEL_ALONE if args.native and not args.names else ()
    if beyond:
        print(f"left out on native: {' '.join(beyond)}", flush=True)
    for name in args.names or [name for name in SCENARIOS if name not in beyond]:
        play, backend, limits = SCENARIOS[name]
        fleet = Fleet(ctx, args.driver.resolve(), "native" if args.native else backend, args.seed * 1000 + len(name), limits)
        play(fleet, args.rounds)
        fleet.close()
        total += fleet.count
        failed += len(fleet.failures)
        print(f"{name}: failed={len(fleet.failures)} {dict(sorted(fleet.count.items()))}", flush=True)
        print(f"  tightest {dict(sorted(fleet.tight.items()))}", flush=True)
    print(f"active-terms: frames={total['frames']} drains={total['drain']} crossings={total['crossings']} "
          f"refused={total['refused']} failed={failed}")
    return 1 if failed or not total["drain"] or not total["crossings"] else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
