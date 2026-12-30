#!/usr/bin/env python3
"""A store under the load of two years (contract docs/contracts/U4C-load.md): one made-up library, one mix of commands, grown from stop to stop;
at each stop every window runs on a copy of the store, in a process of its own (Load.lean) that checks each answer + the ledger of all of them.
usage: load.py PROGRAM dry               two small stops + every window in FVAPI_NATIVE_DIR, then the plants (stage "tests-store")
       load.py PROGRAM run RECORD        the campaign on ZFS (vflab, sudo; data/fvapi-bench), on behind the last step that RECORD holds
       load.py - judge RECORD            the bars, the triggers, the disk of two years
rc 1 = a wrong, lost or doubled answer, a silent plant, a missed bar."""

from __future__ import annotations

import hashlib
import importlib
import json
import os
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
import threading
import time
from collections.abc import Callable, Iterator
from pathlib import Path
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parent))
SERVICE: dict[str, str] = importlib.import_module("bars").SERVICE

POOL, MOUNT = "data/fvapi-bench", Path("/srv/data/fvapi-bench")
STOPS = (40, 196, 784, 3136)  # cycles of 256 operations
STOCK, CALLERS = 2000, 64
SEEDS = ("a", "b", "c")  # the first one's spine goes on to the last stop
WINDOWS = {"alone": 512, "together": 4096, "steady": 3000, "flood": 4096, "pages": 1000}
STREAMS = ("authority", "requests", "answers", "changes")
EDGE = {"segment": 150, "history-node": 155, "index-chunk": 154}  # bytes of a child of a directory node, its numbers' digits apart
Line = dict[str, Any]


# ---- one process of the program

def read(text: str) -> list[Line]:
    """word .. key=value ..: numbers as numbers."""
    lines = list[Line]()
    for line in text.splitlines():
        fields: Line = {"line": line.split("=")[0].rpartition(" ")[0] or line.split(" ")[0]}
        for key, value in re.findall(r"(\w+)=(\S+)", line):
            fields[key] = float(value) if re.fullmatch(r"-?\d+(\.\d+)?", value) else value
        lines.append(fields)
    return lines


class Quiet(threading.Thread):
    """Is this unit alone in its slice, on a machine that had nothing to do before?"""

    def __init__(self) -> None:
        super().__init__(daemon=True)
        own = Path("/sys/fs/cgroup" + Path("/proc/self/cgroup").read_text().strip().split("::", 1)[1])
        self.own, self.load, self.others, self.over = own, os.getloadavg()[0], set[str](), threading.Event()

    def look(self) -> None:
        for unit in self.own.parent.glob("*/cgroup.procs"):
            if unit.parent != self.own and unit.read_text().strip():
                self.others.add(unit.parent.name)

    def run(self) -> None:
        while not self.over.wait(5):
            self.look()

    def __enter__(self) -> Quiet:
        self.look()
        self.start()
        return self

    def __exit__(self, *_: object) -> None:
        self.over.set()
        self.join()
        self.look()


def devices() -> int:
    """Bytes read from the disks so far."""
    fields = [line.split() for line in Path("/proc/diskstats").read_text().splitlines()]
    return sum(int(f[5]) * 512 for f in fields if re.fullmatch(r"nvme\d+n\d+|sd[a-z]+", f[2]))


def arc() -> dict[str, int]:
    path = Path("/proc/spl/kstat/zfs/arcstats")
    if not path.exists():
        return {}
    fields = {f[0]: int(f[2]) for f in (line.split() for line in path.read_text().splitlines()[2:]) if len(f) == 3}
    return {key: fields[key] for key in ("hits", "misses", "size")}


def ran(program: str, *arguments: object, apart: bool = False, **more: str) -> Line:
    """One process: its lines, whether it was alone, what the disks + the cache gave. apart = in a control group of its own (its lines tell the
    group's memory: the kernel's part of it included)."""
    before, cached, start = devices(), arc(), time.time()
    command = [program, *map(str, arguments)]
    if apart:
        trial = {key: value for key, value in os.environ.items() if key == "FVAPI_LOAD_TRIAL"}
        settings = [f"--setenv={key}={value}" for key, value in {**SERVICE, **trial, **more}.items()]
        command = ["sudo", "systemd-run", "--scope", "--quiet", f"--uid={os.getuid()}", f"--gid={os.getgid()}", "--slice=fvapi_gate.slice", *settings, "--", *command]
    with Quiet() as quiet:
        done = subprocess.run(command, capture_output=True, text=True, check=False, env={**SERVICE, **os.environ, **more})
    now = arc()
    said: Line = {"rc": done.returncode, "lines": read(done.stdout), "seconds": round(time.time() - start, 1), "load": quiet.load, "others": sorted(quiet.others),
            "device_read": devices() - before, "arc": {key: now[key] - cached[key] for key in now}}
    if done.returncode:
        said["tail"] = (done.stdout + done.stderr)[-1500:]
    return said


def of(step: Line, line: str) -> list[Line]:
    return [each for each in step["lines"] if each["line"] == line]


# ---- where stores live

class Plain:
    """Directories; a copy is a copy."""

    def __init__(self, base: Path) -> None:
        self.base = base

    def new(self, name: str) -> Path:
        return self.base / name

    def keep(self, name: str, stop: str) -> None:
        shutil.copytree(self.base / name, self.base / f"{name}@{stop}")

    def back(self, name: str, stop: str | None) -> None:
        shutil.rmtree(self.base / name, ignore_errors=True)
        if stop:
            shutil.copytree(self.base / f"{name}@{stop}", self.base / name)

    def copy(self, name: str, stop: str, window: str) -> Path:
        path = self.base / f"w-{name}-{stop}-{window}"
        shutil.rmtree(path, ignore_errors=True)
        shutil.copytree(self.base / f"{name}@{stop}", path)
        return path

    def drop(self, path: Path) -> None:
        shutil.rmtree(path)

    def disk(self, name: str) -> dict[str, int]:
        return {"used": sum(f.stat().st_size for f in (self.base / name).rglob("*") if f.is_file())}


class Zfs(Plain):
    """Datasets: nothing of a growing store is in the cache; a clone's first reader fills it."""

    def __init__(self) -> None:
        super().__init__(MOUNT)
        if subprocess.run(["zfs", "list", POOL], capture_output=True, check=False).returncode:
            self.zfs("create", POOL)
            subprocess.run(["sudo", "chown", f"{os.getuid()}:{os.getgid()}", MOUNT], check=True)

    @staticmethod
    def zfs(*arguments: str) -> str:
        return subprocess.run(["sudo", "zfs", *arguments], check=True, capture_output=True, text=True).stdout

    def owned(self, path: Path) -> Path:
        subprocess.run(["sudo", "chown", f"{os.getuid()}:{os.getgid()}", path], check=True)
        return path

    def new(self, name: str) -> Path:
        self.zfs("create", "-o", "primarycache=none", f"{POOL}/{name}")
        return self.owned(MOUNT / name) / "store"

    def keep(self, name: str, stop: str) -> None:
        self.zfs("snapshot", f"{POOL}/{name}@{stop}")

    def back(self, name: str, stop: str | None) -> None:
        if stop:
            self.zfs("rollback", "-r", f"{POOL}/{name}@{stop}")
        elif not subprocess.run(["zfs", "list", f"{POOL}/{name}"], capture_output=True, check=False).returncode:
            self.zfs("destroy", "-r", f"{POOL}/{name}")

    def copy(self, name: str, stop: str, window: str) -> Path:
        clone = f"w-{name}-{stop}-{window}"
        self.back(clone, None)
        self.zfs("clone", "-o", "primarycache=all", f"{POOL}/{name}@{stop}", f"{POOL}/{clone}")
        return MOUNT / clone / "store"

    def drop(self, path: Path) -> None:
        self.zfs("destroy", "-r", f"{POOL}/{path.parent.name}")

    def disk(self, name: str) -> dict[str, int]:
        subprocess.run(["sudo", "zpool", "sync", POOL.split("/")[0]], check=True)
        said = self.zfs("get", "-Hp", "-o", "property,value", "used,logicalused,available", f"{POOL}/{name}")
        return {key: int(value) for key, value in (line.split("\t") for line in said.splitlines())}


# ---- what a directory node costs

def record(store: Path, reference: Line) -> tuple[Line, int]:
    path = store / "records" / reference["sha256"][:2] / reference["sha256"][2:]
    text = path.read_bytes()
    return json.loads(text), len(text)


def edges(children: list[Line]) -> int:
    """The text of a node's children, by the layout."""
    digits = sum(len(str(child[key])) for child in children for key in ("blocks", "count", "first", "last"))
    return sum(EDGE[child["object"]["kind"]] + len(str(child["object"]["bytes"])) for child in children) + digits + len(children) - 1


def edge_path(store: Path, head: Line) -> Iterator[tuple[str, int]]:
    """The nodes on the right edge of a stream's directory: name, bytes; each as long as the layout says."""
    reference = head.get("root")
    while reference and reference["kind"] == "history-node":
        node, size = record(store, reference)
        children = node["payload"]["children"]
        bare = json.dumps({**node, "payload": {**node["payload"], "children": []}}, separators=(",", ":"), sort_keys=True)
        if len(bare) + edges(children) != size:
            raise SystemExit(f"load: a node of {size} B, {len(bare) + edges(children)} by the layout")
        yield reference["sha256"], size
        reference = children[-1]["object"]


def newest(store: Path, head: Line) -> Line:
    """The last item of a stream."""
    reference = head["root"]
    while reference["kind"] == "history-node":
        reference = record(store, reference)[0]["payload"]["children"][-1]["object"]
    return record(store, reference)[0]["payload"]["items"][-1]


def own(store: Path, act: str, generation: Line) -> int:
    """The nodes of the stream that one record of the commit brought: an admission's evidence, the attempts of a row."""
    if act == "admit":
        receipt = next(value for value in newest(store, generation["authority"]).values() if isinstance(value, dict) and value.get("kind") == "admission-receipt")
        return sum(size for _, size in edge_path(store, record(store, receipt)[0]["payload"]["evidence"]))
    if act == "update":
        return sum(size for _, size in edge_path(store, record(store, newest(store, generation["changes"]))[0]["payload"]["attempts"]))
    return 0


def laid_out(store: Path, step: Line) -> int:
    """The commits that a window printed ("fill"): the nodes that each wrote = the right edges of the streams that it touched. Their number."""
    wanted = {int(line["generation"]): line for line in of(step, "fill") if line["files"]}
    current = json.loads((store / "CURRENT").read_bytes())
    reference, later, checked = current["generation"], dict[str, Line](), 0
    number = int(current["number"]) + 1
    while wanted and reference:
        generation = record(store, reference)[0]["payload"]
        number -= 1
        if number + 1 in wanted and later:
            line, nodes = wanted.pop(number + 1), 0
            for stream in STREAMS:
                if later[stream].get("root") != generation[stream].get("root"):
                    nodes += sum(size for _, size in edge_path(store, later[stream]))
            # A row's step may leave its attempts as they were.
            if line["nodes"] not in (nodes, nodes + own(store, line["act"], later)):
                raise SystemExit(f"load: generation {number + 1} wrote {line['nodes']:.0f} B of nodes, {nodes} by the layout ({line['act']})")
            checked += 1
        later, reference = {stream: generation[stream] for stream in STREAMS}, generation.get("previous")
    return checked


def scan(store: Path) -> dict[str, list[int]]:
    """Files + bytes by kind of object: all that lies in the directory, reached or not."""
    found = dict[str, list[int]]()
    for name in ("records", "blobs"):
        for shard in os.scandir(store / name):
            for entry in os.scandir(shard.path):
                kind = "blob"
                if name == "records":
                    with open(entry.path, "rb") as file:
                        kind = file.read(64).split(b'"kind":"')[1].split(b'"')[0].decode()
                count = found.setdefault(kind, [0, 0])
                count[0] += 1
                count[1] += entry.stat().st_size
    return found


def node_bytes(blocks: int, items: float) -> int:
    """All nodes that a stream's directory writes while so many blocks of so many items come in, one a commit."""
    bare = len(json.dumps({"format": "fvapi.store.v1", "kind": "history-node", "payload": {
        "blocks": 0, "caller_id": "f" * 32, "children": [], "count": 0, "first": 0, "last": 0, "level": 0, "stream": {"name": "requests"}},
        "requires": ["append128-v1"], "version": 1}, separators=(",", ":"))) - 4
    total = 0
    for block in range(1, blocks + 1):
        nodes, width, last = block, 1, len(str(int(block * items)))
        while True:
            children = (nodes - 1) % 128 + 1
            digits = len(str(width)) + len(str(int(width * items))) + 2 * last
            total += bare + 2 * len(str(block)) + 2 * last + children * ((EDGE["segment"] if width == 1 else EDGE["history-node"]) + digits + (3 if width == 1 else 5) + 1)
            if nodes <= 128:
                break
            nodes, width = (nodes + 127) // 128, width * 128
    return total


# ---- the campaign

def steps(program: str, at: Plain, stops: tuple[int, ...], stock: int, sizes: dict[str, int], seeds: tuple[str, ...], small: int, events: int) -> Iterator[tuple[str, Callable[[], Line]]]:
    """Every step in order: a name + the work. The first seed's spine goes to the last stop, with all windows at the first `small` ones, later (an
    opening takes minutes, at the last stop half an hour) with the ones that a bar or a rule needs there; the others to the second, opened + asked alone;
    the singles = the second stop again, a generation for each operation."""

    def grown(name: str, callers: int, before: str | None, stop: str, cycles: int) -> Line:
        at.back(name, before)
        said = ran(program, "grow", at.new(name) if before is None else path_of(name), callers, cycles)
        if not said["rc"]:
            at.keep(name, stop)
            said["disk"] = at.disk(name)
            if stops.index(cycles) < small:
                said["files"] = scan(path_of(name))
        return said

    def path_of(name: str) -> Path:
        return MOUNT / name / "store" if isinstance(at, Zfs) else at.base / name

    def stocked(name: str, seed: str) -> Line:
        at.back(name, None)
        said = ran(program, "stock", at.new(name), stock, seed)
        if not said["rc"]:
            at.keep(name, "S0")
        return said

    def window(name: str, stop: str, kind: str, size: int, tag: str) -> Line:
        store = at.copy(name, stop, tag)
        if kind == "open":
            said = ran(program, "open", store, 0)
            after = ran(program, "first", store, 5)
            said = {**after, "rc": said["rc"] or after["rc"], "cold": said}
        else:
            said = ran(program, kind, store, size, apart=kind == "both" and isinstance(at, Zfs))
        if kind == "alone" and not said["rc"]:
            said["laid_out"] = laid_out(store, said)
        at.drop(store)
        return said

    def of_store(name: str, seed: str, callers: int, cycles: tuple[int, ...], all_: bool) -> Iterator[tuple[str, Callable[[], Line]]]:
        yield f"{name}/stock", lambda: stocked(name, seed)
        for i, count in enumerate(cycles):
            stop, before = f"S{stops.index(count) + 1}", f"S{stops.index(cycles[i - 1]) + 1}" if i else "S0"
            yield f"{name}/{stop}/grow", lambda before=before, stop=stop, count=count: grown(name, callers, before, stop, count)
            twice = [("open", 0), ("alone", sizes["alone"])] * (2 if callers == 1 or all_ and small <= i < len(cycles) - 1 else 1)
            for n, (kind, size) in enumerate(twice + [(kind, size) for kind, size in sizes.items() if all_ and kind != "alone" and (i < small or kind == "steady")]):
                yield f"{name}/{stop}/{kind}{'' if n < 2 or n >= len(twice) else 2}", lambda stop=stop, kind=kind, size=size, n=n: window(name, stop, kind, size, f"{kind}{n}")
            if all_ and i == len(cycles) - 1:
                yield f"{name}/{stop}/both", lambda stop=stop: window(name, stop, "both", sizes["pages"], "both")
            if i == len(cycles) - 1 and name in ("singles", f"spine-{seeds[0]}"):
                yield f"{name}/{stop}/limits", lambda stop=stop: window(name, stop, "limits", events, "limits")

    yield from of_store(f"spine-{seeds[0]}", seeds[0], CALLERS, stops, True)
    yield from of_store("singles", seeds[0], 1, (stops[min(1, len(stops) - 1)],), False)
    for seed in seeds[1:]:
        yield from of_store(f"spine-{seed}", seed, CALLERS, stops[:2], False)


def machine(program: str) -> Line:
    """What the numbers belong to."""
    def said(*command: str) -> str:
        return subprocess.run(command, capture_output=True, text=True, check=False).stdout.strip()
    return {"program": hashlib.sha256(Path(program).read_bytes()).hexdigest(), "allocator": SERVICE, "kernel": said("uname", "-r"),
            "cpu": next((line.split(":", 1)[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines() if line.startswith("model name")), ""),
            "memory": Path("/proc/meminfo").read_text().splitlines()[0].split()[1], "zfs": said("zfs", "version").splitlines()[:1],
            "slice": said("systemctl", "show", "fvapi_gate.slice", "-p", "MemoryMax,CPUWeight,IOWeight").splitlines()}


def again(before: list[Line], name: str, said: Line) -> str:
    """A store that is opened says what its last process said: same root, same digest."""
    opened = of(said.get("cold", said), "opened")
    parts = name.split("/")
    grown = [step for step in before if step["step"].startswith(parts[0] + "/") and step["step"].rpartition("/")[2] in ("grow", "stock")]
    if len(opened) < 2 or not grown:
        return ""
    last = of(grown[-1], "at_rest")[-1]
    return "" if last["root"] == opened[1]["root"] else f"root {opened[1]['root']} behind {last['root']}"


def run(program: str, record_: Path) -> int:
    done = [json.loads(line) for line in record_.read_text().splitlines()] if record_.exists() else []
    if not done:
        done.append({"step": "machine", **machine(program)})
        record_.write_text(json.dumps(done[0]) + "\n")
    if shutil.disk_usage(MOUNT.parent).free < 200e9:
        raise SystemExit("load: under 200 GB free")
    names = {step["step"] for step in done if not step.get("rc")}
    for name, work in steps(program, Zfs(), STOPS, STOCK, WINDOWS, SEEDS, 2, 1024):
        if name in names:
            continue
        said = {"step": name, "at": time.strftime("%FT%TZ", time.gmtime()), **work()}
        wrong = f"rc {said['rc']}: {said.get('tail', '')}" if said["rc"] else again(done, name, said)
        with record_.open("a") as out:
            out.write(json.dumps(said) + "\n")
        print(f"{said['at']} {name} {said['seconds']} s load={said['load']:.1f} others={len(said['others'])} {wrong}", flush=True)
        if wrong:
            return 1
        done.append(said)
    return judge(done)


# ---- the grades

def judge(done: list[Line]) -> int:
    step, missed = {each["step"]: each for each in done}, list[str]()

    def bar(name: str, value: float, most: float, unit: str) -> None:
        if value > most:
            missed.append(name)
        print(f"{'PASS' if value <= most else 'MISS'} {name}: {value:.4g} {unit}, at most {most:.4g}")

    kept = [f"S{i + 1}" for i in range(len(STOPS)) if f"spine-a/S{i + 1}/grow" in step]
    alone = {stop: [of(each, "alone") for name, each in step.items() if re.fullmatch(rf"spine-./{stop}/alone2?", name)] for stop in kept}
    halves = {stop: {row["act"]: statistics.median(r["p50"] for run_ in runs for r in run_ if r["act"] == row["act"]) for row in runs[0]} for stop, runs in alone.items() if runs}
    for stop, runs in alone.items():
        for act in halves.get(stop, {}):
            if act != "admit":
                bar(f"B-alone {stop} {act} p95", max(r["p95"] for run_ in runs for r in run_ if r["act"] == act), 500, "ms")
    if kept[-1] in halves:
        for act, half in halves[kept[-1]].items():
            bar(f"B-alone {act} p50 {kept[-1]} / S1", half / halves["S1"][act], 2, "x")
    at_rest, sizes, cpu, wall = dict[str, float](), dict[str, float](), dict[str, float](), dict[str, float]()
    for stop in kept:
        for name in (f"spine-a/{stop}/steady",):
            if name in step:
                every, last = (next(r for r in step[name]["lines"] if r["line"].startswith(key)) for key in ("steady", "steady late"))
                bar(f"B-steady {stop} p99", every["p99"], 1000, "ms")
                bar(f"B-steady {stop} busy + backlog", last["busy"] + last["backlog"], 0, "operations")
        opened = step.get(f"spine-a/{stop}/open")
        if opened:
            said, stands = of(opened, "opened")[:2]
            bar(f"B-peak {stop}", (stands["peak"] - said["start"]) / stands["stored"], 8, "x stored")
            at_rest[stop], sizes[stop], cpu[stop] = stands["resident"], stands["stored"], said["cpu_ms"]
            wall[stop] = max(said["wall_ms"], of(opened["cold"], "opened")[0]["wall_ms"]) / 60000
            print(f"     opening {stop}: cold {of(opened['cold'], 'opened')[0]['wall_ms'] / 1000:.1f} s, warm {said['wall_ms'] / 1000:.1f} s, CPU {said['cpu_ms'] / 1000:.1f} s; "
                  f"first commit {of(opened, 'first')[0]['ms']} ms, the next {[r['ms'] for r in of(opened, 'first')[1:]]}; cold read {opened['cold']['device_read']} B from disks")
    for one, two in zip(kept, kept[1:], strict=False):
        if one in at_rest and two in at_rest:
            ratio = STOPS[int(two[1]) - 1] / STOPS[int(one[1]) - 1]
            bar(f"B-memory {one} -> {two}", (at_rest[two] - at_rest[one]) / (sizes[two] - sizes[one]), 4, "x stored")
            bar(f"B-open {one} -> {two}", cpu[two] / cpu[one], ratio ** 1.263, "x")
    for stop, most in (("S3", 10), ("S4", 30)):
        if stop in wall:
            print(f"{'over' if wall[stop] > most else 'under'} trigger opening {stop}: {wall[stop]:.1f} min against {most}")
    for name, each in step.items():
        if name.endswith("/both"):
            stands = [of(each, "opened")[1], of(each, "at_rest")[-1]]
            once, rest, most = (value / 2**30 for value in (stands[0]["group"], stands[1]["group"], max(line["group_peak"] for line in stands)))
            print(f"{'over' if most * 1.25 > 20 else 'under'} trigger memory {name}: once open {once:.2f} GiB, at most {most:.2f}, at rest again {rest:.2f}; "
                  f"with a quarter more {most * 1.25:.2f} GiB against 20")
    single = [r for name, each in step.items() if name.startswith("singles/") and "/alone" in name for r in of(each, "alone")]
    for act in dict.fromkeys(r["act"] for r in single):
        mine = [r for r in single if r["act"] == act]
        heavy = statistics.fmean(r["cpu_us"] for r in mine)
        print(f"{'over' if heavy > 15000 else 'under'} trigger CPU of a single {act}: {heavy / 1000:.1f} ms against 15; nodes {statistics.fmean(r['nodes'] for r in mine):.0f} of "
              f"{statistics.fmean(r['bytes'] for r in mine):.0f} B")
    for name in ("spine-a", "singles"):
        for each in done:
            if each["step"].startswith(name + "/") and each["step"].endswith("/grow") and "disk" in each:
                stands = of(each, "at_rest")[-1]
                print(f"     disk {each['step']}: {each['disk']}, reached {stands['stored']:.0f} B in {stands['objects']:.0f} objects, {stands['generations']:.0f} generations")
    # Two years of commits: nothing of a node that is written again is reached any more. The singles' own total is the check of the sum.
    if grown := step.get("singles/S2/grow"):
        stands, wrote = of(grown, "at_rest")[-1], sum(r["nodes"] * r["runs"] for r in of(grown, "grown"))
        counts = [stands[f"{word}_blocks"] for word in ("authority", "request", "answer", "change")]
        streams = [(int(items), int(blocks)) for items, blocks in (str(count).split("/") for count in counts)]
        summed = sum(node_bytes(blocks, items / blocks) for items, blocks in streams)
        years = STOPS[-1] / STOPS[1]
        single = sum(node_bytes(int(blocks * years), items / blocks) for items, blocks in streams)
        print(f"     nodes of the singles: {wrote / 1e9:.2f} GB written, {summed / 1e9:.2f} GB by the layout; two years: {single / 1e9:.0f} GB as single commits, "
              f"{sum(node_bytes(int(blocks * years / CALLERS), CALLERS * items / blocks) for items, blocks in streams) / 1e9:.1f} GB as runs of {CALLERS}")
    print(f"load: steps={len(done)} missed={len(missed)}")
    return 1 if missed else 0


# ---- the small run of all of it

def dry(program: str) -> int:
    os.environ["FVAPI_LOAD_TRIAL"] = "1"
    failed, done = 0, list[Line]()
    with tempfile.TemporaryDirectory(dir=os.environ.get("FVAPI_NATIVE_DIR", "/dev/shm")) as base:
        at = Plain(Path(base))
        sizes = {"alone": 8, "together": 128, "steady": 10, "flood": 4096, "pages": 8}
        for name, work in steps(program, at, (1, 2), 20, sizes, ("a", "b"), 1, 8):
            said = {"step": name, **work()}
            wrong = f"rc {said['rc']}: {said.get('tail', '')}" if said["rc"] else again(done, name, said)
            done.append(said)
            if wrong:
                failed += 1
                print(f"load {name}: {wrong}")
        floods = [of(each, "flood")[0] for each in done if each["step"].endswith("/flood")]
        if not all(line["busy"] for line in floods):
            failed += 1
            print("load flood: nobody was refused")
        # The stock's widest entry has 256 targets: 32 ms a reading of its record while every pair of them was compared.
        slow = [line for each in done for line in of(each, "page") if (line["of"], line["limit"]) == ("catalog", 10) and line["first_us"] > 10000]
        if slow:
            failed += 1
            print(f"load: a page takes {slow[0]}")
        checked = sum(each.get("laid_out", 0) for each in done)
        if checked < 50:
            failed += 1
            print(f"load: the layout of {checked} commits")
        # The plants: each must be found by the check that is there for it.
        digest = of(next(each for each in done if each["step"] == "spine-a/S2/grow"), "says")[0]["digest"]
        for plant, window, finding in (("lost", ("read",), "answers: "), ("entry", ("together", 64), "found "), ("page", ("read",), "rows: "), ("item", ("read",), ""),
                                       ("limit", ("limits", 8), "is needed")):
            store = at.copy("spine-a", "S2", plant)
            said = ran(program, window[0], store, *window[1:], FVAPI_LOAD_PLANT=plant)
            found = finding in said.get("tail", "") if finding else not said["rc"] and of(said, "says")[0]["digest"] != digest
            print(f"plant {plant} {'fired' if found else 'SILENT'}")
            failed += not found
    print("slowest: " + ", ".join(f"{each['step']} {each['seconds']} s" for each in sorted(done, key=lambda each: -each["seconds"])[:6]))
    print(f"load dry: steps={len(done)} checked={checked} failed={failed}")
    return 1 if failed else 0


def main(argv: list[str]) -> int:
    match argv:
        case [program, "dry"]:
            return dry(program)
        case [program, "run", file]:
            return run(program, Path(file))
        case [_, "judge", file]:
            return judge([json.loads(line) for line in Path(file).read_text().splitlines()])
    print(__doc__)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
