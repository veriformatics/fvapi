#!/usr/bin/env python3
"""A store outlives the program that wrote it (contract docs/contracts/U4C-load.md § 5): a later build reads it, goes on with it + leaves it so that the
earlier one can go on too.
usage: compat.py OLD NEW BLIND          OLD, NEW = drivers, the same one while no release exists (SELF); BLIND = the tree whose TestsU4 says what a store
                                        must answer
       compat.py make DRIVER BLIND      writes the baseline v1/, once: it is never edited
On one directory, a cold process a hop: OLD writes a store; NEW, OLD, NEW go on. The same on a copy of each baseline store. At each hop the store answers as the
blind suite's serial model expects of the whole history; what was a file before is there, byte for byte; a handle of the process before is refused; a second process
finds the store locked. Then: copies that something changed are refused by the right name + left as they are. Then a plant for each check."""

from __future__ import annotations

import base64
import hashlib
import importlib
import io
import json
import lzma
import shutil
import sys
import tarfile
import tempfile
from collections import Counter
from collections.abc import Callable, Iterator
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
V1 = HERE / "v1"
sys.path.insert(0, str(HERE.parent / "cost"))
disk = importlib.import_module("disk")

Json = dict[str, Any]
ROOM = {"batch_retained_bytes": 1 << 29, "queue_retained_bytes": 1 << 30}  # an admission of 256 targets
STORES: dict[str, dict[str, int]] = {"plain": ROOM, "checkpoints": {**ROOM, "tail_operations": 40}}
# Steps of a baseline's tape, admissions of 256 targets. A step = a block for each stream of the store + for one row's attempts: past 128 a directory has two
# levels; past 1,024 targets an index has two chunks. One process can open some 4,000 objects (a run's 65,536 events, V15) => one store does not hold both.
TAPES = {"plain": (132, 0), "checkpoints": (40, 4)}
TAGS = {"created", "replay", "answer", "updated", "admitted", "issued", "recorded_failure", "provisioned", "noop", "error"}
CURSOR = {"collection": "answers", "caller": "founder", "filter": {}, "limit": 1, "byte_budget": 1048576}
WORLD = ("clock", "pin_number", "actual_rows", "actual_entries", "row_versions", "actual_answers", "actual_changes", "actual_audits", "effect_records",
         "scope", "policy")
FACTS = ("profile_ref", "challenge_ref", "kernel_order")
planted = ""  # the defect that this run is to find


# ---- what a world holds, as JSON: bytes, tuples, sets + maps with other keys marked

def packed(value: Any) -> Any:
    if isinstance(value, bytes):
        return {"$bytes": base64.b64encode(value).decode()}
    if isinstance(value, tuple):
        return {"$tuple": [packed(item) for item in value]}
    if isinstance(value, set):
        return {"$set": sorted(value)}
    if isinstance(value, list):
        return [packed(item) for item in value]
    if isinstance(value, dict) and all(isinstance(key, str) for key in value):
        return {key: packed(item) for key, item in value.items()}
    if isinstance(value, dict):
        return {"$map": [[packed(key), packed(item)] for key, item in value.items()]}
    return value


def unpacked(value: Any) -> Any:
    if isinstance(value, list):
        return [unpacked(item) for item in value]
    if not isinstance(value, dict):
        return value
    match value:
        case {"$bytes": text}:
            return base64.b64decode(text)
        case {"$tuple": items}:
            return tuple(unpacked(item) for item in items)
        case {"$set": items}:
            return set(items)
        case {"$map": pairs}:
            return {unpacked(key): unpacked(item) for key, item in pairs}
    return {key: unpacked(item) for key, item in value.items()}


# ---- one store

class Place:
    """A store's directory, the process that has it open, the world = the blind suite's: its serial model has followed every command, so it says what the
    store must answer, whichever program wrote it."""

    def __init__(self, ctx: Any, root: Path, limits: dict[str, int], saved: Json | None = None) -> None:
        self.ctx, self.root, self.limits, self.saved = ctx, root, limits, saved
        self.equal, self.epoch, self.reads = ctx.transport.equal, saved["epoch"] if saved else 0, 0
        self.world: Any = None
        self.facts: Any = None
        self.session: Any = None
        self.old: Json | None = None
        self.told = Counter[str]()

    def configuration(self) -> Json:
        """Tapes of its own for each process."""
        self.epoch += 1
        cfg = self.ctx.oracle.configure(**self.limits)
        cfg["entropy"] = {tape: [{"bytes": format(number << 96 | self.epoch << 16 | i, "032x")} for i in range(32 if tape == "instances" else 1024)]
                          for number, tape in enumerate(("ids", "cursors", "temporaries", "instances"), 1)}
        return cfg

    def start(self, driver: Path) -> Any:
        return self.ctx.transport.Harness(disk.work.terms.launcher(driver, self.root), timeout=900.0).session("native")

    @staticmethod
    def stop(session: Any) -> None:
        session.process.stdin.close()
        session.process.wait(timeout=600)
        session.finish()

    def recalled(self, saved: Json) -> Any:
        """The world of a store that is on disk alone: none of its own beginnings, which speak to a store."""
        w = object.__new__(self.ctx.model.World)
        w.founder, w.collection_epoch, w.oracle = "founder", 0, self.ctx.model.SerialOracle(ids=[])
        self.facts, kept = importlib.import_module("TestsU4.candidates").Candidates(w), unpacked(saved)
        for holder, values in ((w, kept["world"]), (w.oracle.state, kept["state"]), (self.facts, kept["facts"])):
            for name, value in values.items():
                setattr(holder, name, value)
        w.oracle.objects = kept["objects"]
        return w

    def open(self, driver: Path) -> None:
        cfg, self.session = self.configuration(), self.start(driver)
        if self.world is None and self.saved is None:
            self.world = self.ctx.model.World(self.session, configuration=cfg)
            self.facts = importlib.import_module("TestsU4.candidates").Candidates(self.world)
            return
        w = self.world = self.world or self.recalled(self.saved or {})
        w.session, w.configuration, w.collection_number = self.session, cfg, 0
        w.oracle.ids, w.oracle.position = cfg["entropy"]["ids"], 0
        self.session.send(cfg).ok()
        self.equal(self.session.send({"op": "open"}).ok(), self.ctx.model.summary(w.state), "the counters of the store that is opened")

    def held(self) -> Json:
        """A cursor + a pin."""
        w = self.world
        pin = w.pin()
        return {"cursor": w.page(pin, "answers", limit=1)["next_cursor"], "pin": pin, "reference": w.actual_answers[0]["record"]}

    def close(self) -> None:
        self.old = self.held()
        self.session.send({"op": "close"}).ok()
        self.stop(self.session)

    def memory(self) -> Json:
        w = self.world
        return packed({"epoch": self.epoch, "world": {name: getattr(w, name) for name in WORLD}, "state": vars(w.state), "objects": w.oracle.objects,
                       "facts": {name: getattr(self.facts, name) for name in FACTS}})

    # ---- what is asked of a store that another program wrote

    def says(self) -> None:
        """Every collection to its end, the bytes of every entry, row + origin, each row's attempts."""
        w = self.world
        w.validate_reads()
        pin = w.pin()
        for (caller, row), facts in w.state.attempts.items():
            last = {fact["number"]: fact for fact in facts}
            page = w.page(pin, "attempts", caller=caller, filter={"row": row, "revision": w.state.rows[(caller, row)]["revision"]})
            self.equal([item["payload"] for item in page["items"]], [last[number] for number in sorted(last, reverse=True)], "a row's attempts, the newest first")
        self.session.send({"op": "release", "pin": pin}).ok()
        self.reads += 1

    def foreign(self) -> None:
        """What the process before handed out is nothing to this one."""
        old = self.held() if planted == "handle" else self.old
        if old:
            self.session.send({"op": "page", "cursor": old["cursor"], **CURSOR}).err("invalid")
            self.session.send({"op": "read-object", "pin": old["pin"], "reference": old["reference"]}).err("invalid")

    def locked(self, driver: Path) -> None:
        second = self.start(driver)
        second.send(self.configuration()).ok()
        second.send({"op": "open"}).err("store_locked")
        self.stop(second)

    # ---- commands

    def alone(self, command: Json) -> Json:
        outcome = self.world.batch([command])[0]
        self.told["error" if "error" in outcome else outcome["result"]["tag"]] += 1
        return outcome

    def claim(self, row: Json) -> Json:
        w = self.world
        return w.update(row["id"], action="claim", state="being_proved", attempt=w.stage_record("row-attempt", {
            "caller_id": w.founder, "row": row["id"], "number": row["attempt_count"] + 1, "version": 1, "event": row["attempt_events"] + 1,
            "state": "active", "claimed_ms": 0, "expires_ms": 100}))

    def row(self, ident: str) -> Json:
        return self.world.state.rows[(self.world.founder, ident)]

    def admission(self, name: str, targets: list[str], row: str | None = None) -> Json:
        w, make = self.world, self.ctx.oracle.target
        revision = max((r for (ident, r) in w.state.entries if ident == name), default=0) + 1
        draft = self.facts.draft(name, revision, targets=[make(spec, n) for n, spec in enumerate(targets, 1)])
        return self.facts.admit(draft, row={"id": row, "expected_revision": self.row(row)["revision"]} if row else None)

    def coded(self, tag: str) -> Json:
        """An entry that tells its functions' code (E-A86): the baselines are older than that member."""
        cases = importlib.import_module("TestsU4.cases_code")
        return self.facts.admit(cases.restage(self.world, self.facts.draft(f"coded.{tag}"), code=cases.ALL))

    def round(self, tag: str) -> None:
        """Every kind of command, on what it makes itself + on what is there since the first round: an entry, a keyed request, a row that a miss opened."""
        w, f, alone, before = self.world, self.facts, self.alone, self.told.copy()
        name = self.ctx.oracle.reference
        source = w.stage_blob(f"source of {tag}".encode())
        alone({"type": "provision", "caller_id": w.founder, "record": w.stage_record("challenge", {
            "caller_id": w.founder, "format": "synthetic.challenge.v1", "version": 1, "challenge": w.stage_blob(f"challenge of {tag}".encode()),
            "expected_source": source, "snapshot_sha256": source["sha256"], "provenance": "founder_provisioned", "provisioned_ms": 0})})
        alone(self.admission(f"entry.{tag}", [f"{tag}.{i}" for i in range(3)]))
        alone(self.admission("first", ["first", "second"]))
        first = w.state.entries[min(key for key in w.state.entries if key[0] == "first")]
        alone(w.request(f"statement of {tag}", note="a note"))
        alone(w.request("keyed first", idempotency_key="key.first"))
        alone(w.request("keyed first", idempotency_key="key.first"))
        alone(w.request(f"keyed {tag}", idempotency_key=f"key.{tag}"))
        # A row of its own, step by step.
        alone(w.miss({"spec_id": f"unknown.{tag}"}))
        mine = w.state.changes[-1]["id"]
        resolving = w.update(mine, action="resolve", state="queued", resolved={"statement": f"the statement of {tag}"})
        audit = w.oracle.audit(resolving, "resolve", 200, "row_updated")
        resolving["resolved"]["request"] = name("request-record", audit)
        for command in (lambda: resolving, lambda: self.claim(self.row(mine)), lambda: w.update(mine, action="release", state="queued"),
                        lambda: w.update(mine, action="decline", state="declined", reason=f"reason of {tag}")):
            alone(command())
        # The same keys again + again: a new row + its count, in the next round an entry closes it, then there is another one.
        alone(w.miss({"spec_id": "unknown.first"}))
        alone(w.miss({"spec_id": "unknown.first"}))
        waiting = w.state.changes[-1]
        if waiting["count"] > 2:
            alone(self.admission(f"closing.{tag}", ["unknown.first"], waiting["id"]))
        alone(f.lookup(first))
        alone(f.check_answer(first, data=f"input of {tag}".encode()))
        alone(f.check_answer(first, status="kernel_certificate", verdict="reject"))
        issue = importlib.import_module("TestsU4.issue_fixture")
        alone({"type": "issue-reference", "caller_id": w.founder, "receipt": issue.delivery(
            w, name("request-record", w.state.audits[0]), first, f.profile_ref, at_ms=w.state.operation)})
        alone({"type": "semantic-failure", "context": w.context("check", b"\x00"), "route": "check", "status": 404, "outcome": "unknown_entry",
               "basis": w.state.basis()})
        alone(w.update(mine, action="release", state="queued", expected_revision=1))
        alone({"type": "noop", "caller_id": w.founder})
        self.equal({tag for tag, count in (self.told - before).items() if count}, TAGS, "what a round's commands came to")

    def history(self, driver: Path, steps: int, wide: int = 0) -> None:
        """A store from nothing: a block a step for each stream of the store + for the attempts of one row, rounds in between."""
        self.open(driver)
        w = self.world
        self.facts.provision()
        self.round("0")
        for n in range(wide):  # each writes some 800 files, a process has 1,024 names for them
            self.close()
            self.open(driver)
            self.alone(self.admission(f"wide.{n}", [f"wide.{n}.{i:03d}" for i in range(256)]))
        if wide:
            self.close()
            self.open(driver)
        self.alone(w.request("the row that is claimed again + again"))
        row, first = w.state.changes[-1]["id"], w.state.entries[("first", 1)]
        for n in range(steps):
            answer = self.facts.lookup(first) if n % 2 else self.facts.check_answer(first, data=str(n).encode())
            w.batch([answer, self.claim(self.row(row))])
            if n % 20 == 19:
                self.close()
                self.open(driver)
                self.round(str(n))


def manifest(root: Path) -> Json:
    return disk.manifest(root)


def hop(place: Place, driver: Path, other: Path, tag: str, last: bool = False) -> None:
    """One program goes on where another one stopped."""
    before = manifest(place.root)
    place.open(driver)
    place.says()
    place.foreign()
    place.locked(other)
    place.round(tag)
    if planted != "code":
        place.alone(place.coded(tag))
    if not (last and planted == "read"):
        place.says()
    place.close()
    after = manifest(place.root)
    lost = [name for name, entry in before.items() if name != "CURRENT" and after.get(name) != entry]
    place.equal(lost, [], "files of before that are gone or changed")


def chain(place: Place, old: Path, new: Path) -> None:
    before = place.reads
    if planted == "revision":  # the last commit is lost
        image = image_of(place)
        control, generation = image.selected()
        (place.root / "CURRENT").write_bytes(place.ctx.oracle.canonical(place.ctx.oracle.current(generation["previous"], control["number"] - 1)))
    for n, (driver, other) in enumerate(((new, old), (old, new), (new, old))):
        hop(place, driver, other, f"hop.{n}", n == 2)
    place.equal(place.reads - before, 6, "times the store was read to its end")
    place.equal({"code" in entry for entry in place.world.state.entries.values()}, {False, True}, "entries without code + with it")


# ---- the records on disk

def image_of(place: Place) -> Any:
    files = {str(path.relative_to(place.root)): path.read_bytes() for path in place.root.rglob("*") if path.is_file()}
    return importlib.import_module("TestsU4.image").Image(files=files)


def edges(value: Any, top: bool = False) -> Iterator[Json]:
    """The references in a payload in canonical order; a generation's own predecessor is no part of the store."""
    if isinstance(value, dict):
        if set(value) == {"kind", "sha256", "bytes"}:
            yield value
            return
        for key, item in value.items():
            if not (top and key == "previous"):
                yield from edges(item)
    elif isinstance(value, list):
        for item in value:
            yield from edges(item)


def trail(image: Any, wanted: Callable[[Json, Json], bool]) -> list[Json]:
    """The references from the selected generation down to the first record that is wanted, in the order in which an opening reads."""
    seen = set[str]()

    def visit(ref: Json, above: list[Json]) -> list[Json]:
        if ref["sha256"] in seen:
            return []
        seen.add(ref["sha256"])
        here, payload = [*above, ref], json.loads(image.read(ref))["payload"]
        if wanted(ref, payload):
            return here
        return next((found for child in edges(payload, ref["kind"] == "generation") if (found := visit(child, here))), [])

    found = visit(json.loads(image.files["CURRENT"])["generation"], [])
    if not found:
        raise SystemExit("compat: no such record")
    return found


def put(value: Any, old: Json, new: Json) -> Any:
    if value == old:
        return new
    if isinstance(value, dict):
        return {key: put(item, old, new) for key, item in value.items()}
    return [put(item, old, new) for item in value] if isinstance(value, list) else value


def rewritten(ctx: Any, image: Any, path: list[Json], edit: Callable[[Json], Json]) -> dict[str, bytes]:
    """The last record of a trail with something else in it, each record above it with the new name in it: the files."""
    canonical, files = ctx.oracle.canonical, dict[str, bytes]()
    old, data = path[-1], canonical(edit(json.loads(image.read(path[-1]))))
    for above in [*reversed(path[:-1]), None]:
        new = {"kind": old["kind"], **ctx.oracle.blob(data)}
        files[image.path(new)] = data
        if above:
            old, data = above, canonical(put(json.loads(image.read(above)), old, new))
        else:
            control = json.loads(image.files["CURRENT"])
            files["CURRENT"] = canonical(ctx.oracle.current(new, control["number"]))
    return files


def kinds_of(image: Any) -> dict[str, dict[str, Json]]:
    """Every record on disk, reached or not: kind → digest → payload."""
    found = dict[str, dict[str, Json]]()
    for path, data in image.files.items():
        if path.startswith("records/"):
            record = json.loads(data)
            found.setdefault(record["kind"], {})[path[8:].replace("/", "")] = record["payload"]
    return found


def covers(place: Place, name: str) -> Json:
    """What a baseline is for, found in its files."""
    image, equal, w = image_of(place), place.equal, place.world
    kinds, reached = kinds_of(image), image.closure()
    _, generation = image.selected()
    wanted = sorted(set(place.ctx.oracle.sample_payloads()) - (set() if name == "checkpoints" else {"index-chunk", "index-checkpoint"}))
    equal(sorted(kinds), wanted, "kinds of record")
    if name == "plain":
        for stream in ("authority", "requests", "answers", "changes"):
            equal(generation[stream]["level"], 1, f"levels of the directory of {stream}")
        equal(max(row["attempts"].get("level", 0) for row in kinds["row-revision"].values()), 1, "levels of the directory of a row's attempts")
    equal(len(image.files) - 2 > len(reached), True, "files that nothing reaches")
    same = [row["state"] for (_, ident), row in w.state.rows.items() if w.state.origins[(w.founder, ident)]["keys"] == {"spec_id": "unknown.first"}]
    equal({"added", "queued"} <= set(same), True, f"rows closed + open under the same keys: {same}")
    equal(len(w.state.idempotency) > 1, True, "keyed requests")
    if name == "checkpoints":
        # Each index's chunks at the last three checkpoints that are still told by a generation on disk.
        chunks = dict[str, list[frozenset[str]]]()
        at: Json | None = generation
        while at:
            for index, view in at["views"].items():
                if "checkpoint" in view:
                    found, left = set[str](), [view["checkpoint"]]
                    while left:
                        ref = left.pop()
                        if ref["kind"] == "index-chunk":
                            found.add(ref["sha256"])
                        elif ref["kind"] in ("index-checkpoint", "history-node"):
                            left += edges(json.loads(image.read(ref))["payload"])
                    told = chunks.setdefault(index, [])
                    if not told or told[-1] != frozenset(found):
                        told.append(frozenset(found))
            at = json.loads(image.read(at["previous"]))["payload"] if "previous" in at else None
        pairs = [(one, two) for told in chunks.values() for one, two in zip(told, told[1:], strict=False)]
        equal(any(one & two and one - two for one, two in pairs), True, "a chunk that a checkpoint took over beside one that it changed")
        equal(max(len(told) for told in chunks.values()) > 2, True, "cycles of checkpoints")
    return {"files": len(image.files), "bytes": sum(map(len, image.files.values())), "reached": len(reached), "kinds": {kind: len(kinds[kind]) for kind in sorted(kinds)},
            "generation": generation["number"], "operation": generation["last_operation"]}


# ---- refusals

def refused(ctx: Any, driver: Path, place: Place, scratch: Path, name: str, files: dict[str, bytes | None], error: Json | None) -> None:
    """A copy with these files changed (none = gone): opened as before if there is no error, else refused by its name; nothing of it changes."""
    root = scratch / name / "store"
    shutil.copytree(place.root, root)
    for path, data in files.items():
        file = root / path
        file.parent.mkdir(exist_ok=True)
        file.unlink(missing_ok=True)
        if data is not None:
            file.write_bytes(data)
    before = manifest(root)
    changed = Place(ctx, root, place.limits)
    session = changed.start(driver)
    session.send(changed.configuration()).ok()
    said = session.send({"op": "open"})
    if error is None:
        place.equal(said.ok(), ctx.model.summary(place.world.state), f"{name}: the counters")
    else:
        try:
            said.err(**error)
        except ctx.transport.Failure as failure:
            raise ctx.transport.Failure(f"refusal {name}: {failure}") from failure
    changed.stop(session)
    place.equal(manifest(root), before, f"{name}: a refused opening changes nothing")
    shutil.rmtree(scratch / name)


def refusals(ctx: Any, driver: Path, place: Place, scratch: Path, only: str = "") -> int:
    image, count = image_of(place), 0

    def of_kind(kind: str) -> list[Json]:
        return trail(image, lambda ref, _: ref["kind"] == kind)

    def unsupported(name: str, value: Any) -> Json:
        return {"tag": "unsupported", "declaration": {"class": name, "value": value}}

    def corrupt(stage: str) -> Json:
        return {"tag": "corrupt", "stage": stage}

    def edited(kind: str, edit: Callable[[Json], Json]) -> dict[str, bytes | None]:
        return {**rewritten(ctx, image, of_kind(kind), edit)}

    row = of_kind("row-revision")[-1]
    data, path = image.read(row), image.path(row)
    reached = {digest for _, digest in image.closure()}
    loose = next(name for name in sorted(image.files) if name.startswith("records/") and name[8:].replace("/", "") not in reached)
    feature = [] if planted == "feature" else ["synthetic-v9"]
    cases: list[tuple[str, dict[str, bytes | None], Json | None]] = [
        ("format", edited("generation", lambda r: {**r, "format": "fvapi.store.v2"}), unsupported("format", "fvapi.store.v2")),
        ("version", edited("row-revision", lambda r: {**r, "version": 2}), unsupported("version", 2)),
        ("feature", edited("segment", lambda r: {**r, "requires": feature}), unsupported("feature", "synthetic-v9")),
        ("layout", edited("generation", lambda r: {**r, "payload": {**r["payload"], "compatibility": {**r["payload"]["compatibility"], "history": "append1024-v1"}}}),
         corrupt("payload")),
        ("current", {"CURRENT": image.files["CURRENT"][:-1]}, corrupt("current")),
        ("missing", {path: None}, corrupt("node")),
        ("digest", {path: bytes([data[0] ^ 1]) + data[1:]}, corrupt("digest")),
        ("loose", {loose: None}, None)]
    if any(name.startswith("records/") and json.loads(image.files[name])["kind"] == "index-chunk" for name in image.files):
        cases.append(("chunk", edited("index-chunk", lambda r: {**r, "payload": {**r["payload"], "source": 1}}), corrupt("payload")))
    for name, files, error in cases:
        if only in ("", name):
            refused(ctx, driver, place, scratch, name, files, error)
            count += 1
    return count


# ---- the baseline

def archive(place: Place) -> bytes:
    out = io.BytesIO()
    with lzma.open(out, "wb", preset=9 | lzma.PRESET_EXTREME) as packed, tarfile.open(fileobj=packed, mode="w") as tar:
        world = place.ctx.oracle.canonical(place.memory())
        for name, path in [("world.json", None), *((f"store/{p.relative_to(place.root)}", p) for p in sorted(place.root.rglob("*")))]:
            info, data = tarfile.TarInfo(name), world if path is None else b"" if path.is_dir() else path.read_bytes()
            info.type, info.mode, info.size = (tarfile.DIRTYPE, 0o700, 0) if path and path.is_dir() else (tarfile.REGTYPE, 0o600, len(data))
            tar.addfile(info, io.BytesIO(data))
    return out.getvalue()


def baseline(ctx: Any, name: str, base: Path) -> Place:
    """A copy of a committed store with what it must answer."""
    data = (V1 / f"{name}.tar.xz").read_bytes()
    if planted == "file":
        data = data[:-100] + bytes([data[-100] ^ 1]) + data[-99:]
    told = json.loads((V1 / "baseline.json").read_text())[name]
    ctx.transport.equal(hashlib.sha256(data).hexdigest(), told["sha256"], f"the archive {name} of the baseline")
    with tarfile.open(fileobj=io.BytesIO(data)) as tar:
        tar.extractall(base, filter="data")
    return Place(ctx, base / "store", STORES[name], json.loads((base / "world.json").read_bytes()))


def make(ctx: Any, driver: Path) -> int:
    if V1.exists():
        raise SystemExit("compat: a baseline is never edited")
    told = dict[str, Json]()
    with tempfile.TemporaryDirectory(dir="/dev/shm") as base:
        for name, limits in STORES.items():
            place = Place(ctx, Path(base) / name / "store", limits)
            place.root.parent.mkdir()
            place.history(driver, *TAPES[name])
            place.says()
            place.close()
            facts, data = covers(place, name), archive(place)
            told[name] = {"sha256": hashlib.sha256(data).hexdigest(), **facts}
            print(json.dumps({name: {**told[name], "archive": len(data)}}), flush=True)
            V1.mkdir(exist_ok=True)
            (V1 / f"{name}.tar.xz").write_bytes(data)
    (V1 / "baseline.json").write_text(json.dumps(told, indent=1) + "\n")
    return 0


# ---- all of it

def check(ctx: Any, old: Path, new: Path) -> int:
    global planted
    same = hashlib.sha256(old.read_bytes()).digest() == hashlib.sha256(new.read_bytes()).digest()
    print(f"compat: {'SELF (one program: no release to compare with)' if same else 'two programs'}", flush=True)
    failed = 0
    with tempfile.TemporaryDirectory(dir="/dev/shm") as shared:
        base = Path(shared)

        def written(name: str, steps: int) -> Place:
            place = Place(ctx, base / name / "store", STORES["checkpoints"])
            place.root.parent.mkdir()
            place.history(old, steps)
            place.close()
            return place

        def ran(name: str, play: Callable[[], Any]) -> bool:
            nonlocal failed
            try:
                print(f"PASS {name} {play() or ''}", flush=True)
                return True
            except ctx.transport.Failure as failure:
                failed += 1
                print(f"FAIL {name}: {str(failure)[:600]}", flush=True)
                return False

        ran("chain of a store that OLD writes", lambda: chain(written("own", 40), old, new))
        for name in STORES:
            (base / name).mkdir()
            place = baseline(ctx, name, base / name)

            def played(place: Place = place, name: str = name) -> str:
                place.open(new)
                place.says()
                place.close()
                covers(place, name)
                count = refusals(ctx, new, place, base / name)
                chain(place, old, new)
                return f"refusals={count}"
            ran(f"baseline {name}", played)
        # The plants: each check meets the defect that it is there for.
        plants: list[tuple[str, str, Callable[[Place], Any]]] = [
            ("revision", "the counters", lambda place: chain(place, old, new)), ("handle", "decision", lambda place: chain(place, old, new)),
            ("read", "times the store was read", lambda place: chain(place, old, new)),
            ("code", "entries without code", lambda place: chain(place, old, new)),
            ("feature", "refusal feature", lambda place: refusals(ctx, new, place, base / "feature", "feature")),
            ("file", "the archive plain", lambda place: baseline(ctx, "plain", base / "file"))]
        for plant, finding, play in plants:
            place = written(plant, 2)
            planted, said = plant, "nothing"
            try:
                play(place)
            except ctx.transport.Failure as failure:
                said = str(failure)
            planted = ""
            fired = finding in said
            failed += not fired
            print(f"plant {plant} {'fired' if fired else 'SILENT'}: {said[:200]}", flush=True)
            if place.session.process.poll() is None:
                place.session.finish(assert_rc=False)
    print(f"compat: failed={failed}")
    return 1 if failed else 0


def main(argv: list[str]) -> int:
    match argv:
        case ["make", driver, blind]:
            return make(disk.work.m4.hp.Ctx(blind), Path(driver).resolve())
        case [old, new, blind]:
            return check(disk.work.m4.hp.Ctx(blind), Path(old).resolve(), Path(new).resolve())
    print(__doc__)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
