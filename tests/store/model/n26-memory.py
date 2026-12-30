#!/usr/bin/env python3
"""SW-N26 memory of the observation replies, measured (user ruling "Finish it, measure memory"; contract
docs/contracts/U4A-storewalk-n26.md, Memory): the fresh allocations of one reply stay flat while the reply, or the capture
behind a reply of nearly constant size, grows.
Kinds: observe (inline), stop (stopped reply, observation inline), start (descriptor), cstop (compact stopped reply), page,
end (a section's empty last page). Shapes: files | filehash CxN = C root temporaries of N distinct bytes (a page of the
`data` | `files` section), links N = N symlinks to one target, acks N = N acknowledgments, events N = the retained events of
N close + open rounds over one batch's store. SERIES = the registered cells + the axis each one grows.
Exact form (default; vflab: sudo bpftrace through fresh-observe.py, .claude/rules/observer.md): one observed region =
`DevRuntime.serve` for the measured request alone. P (peak) = the most bytes requested since its entry + not yet freed, K
(kept) = what of them is left at its return, V (stack) = the main stack's reported growth. A series is flat when max - min of
each is <= SPAN over its cells. Resident form (--resident) = a smoke test: VmHWM after clear_refs - VmRSS before <= RESIDENT
at every cell of the WIDE series; a free pool can hide a buffer from it.
A cell or series that is not what its name says is INVALID (another kind of reply, a wrong page cursor, an input the driver
does not hold, no growth, an observer finding): never a pass, never a plant's kill.
Usage (repo root): python3 -I tests/store/model/n26-memory.py DRIVER BLIND [--resident] [--short] [--fail S,..] [SERIES ...]
  no SERIES + no flag = the registered run (each cell once, REPEAT once more); --short: two cells per series (the plants'
  runs); --fail S,..: these series must show the signal (P of the last cell - P of the first > SPAN | resident over RESIDENT),
  every other one is flat; python3 -I tests/store/model/n26-memory.py selftest: planted cells through the verdict.
rc 0 = every series as expected, 1 = one is not, 2 = usage."""
from __future__ import annotations

import hashlib
import importlib.util
import json
import os
import sys
import tempfile
import time
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
SERVE = "lp_fvapi_Fvapi_Store_DevRuntime_serve"
SPAN = 65536
RESIDENT = 4 << 20
SECTION = {"files": "data", "filehash": "files", "acks": "acknowledgments", "links": "bindings", "events": "events"}
SECTIONS = ["model", "counts", "events", "inodes", "bindings", "file_windows", "file_pending", "directory_windows",
            "directory_stable", "directory_pending", "directory_pending_bindings", "files", "data", "acknowledgments",
            "accepted"]
BODIES, ACKS, LINKS = ("240x4096", "240x16384", "240x65536"), ("4096", "16384", "65536"), ("1024", "4096", "8192")
SERIES: dict[str, tuple[str, str, tuple[str, ...], str]] = {
    "observe-bodies": ("observe", "files", ("1x1048576", "1x4194304", "1x15728640"), "reply"),
    "observe-cap": ("observe", "files", ("1000x1000", "1000x4000", "1000x15000"), "reply"),
    "observe-rows": ("observe", "links", ("2048", "8192", "44000"), "reply"),
    "observe-events": ("observe", "events", ("2", "8", "28"), "reply"),
    "stop-bodies": ("stop", "files", BODIES, "reply"), "stop-rows": ("stop", "links", LINKS, "reply"),
    "stop-acks": ("stop", "acks", ("4096", "65536"), "reply"),
    "page-bodies": ("page", "files", ("120x4096", "120x16384", "120x65536"), "reply"),
    "page-cap": ("page", "files", ("500x1000", "500x4000", "500x15000"), "reply"),
    "page-behind": ("page", "acks", ("128", "4096", "65536"), "capture"),
    "page-filehash": ("page", "filehash", ("1x1048576", "1x15728640"), "capture"),
    "end-acks": ("end", "acks", ACKS, "capture"), "end-bodies": ("end", "files", BODIES, "capture"),
    "start-acks": ("start", "acks", ACKS, "capture"), "start-rows": ("start", "links", LINKS, "capture"),
    "start-bodies": ("start", "files", BODIES, "capture"),
    "cstop-acks": ("cstop", "acks", ACKS, "capture"), "cstop-rows": ("cstop", "links", LINKS, "capture"),
    "cstop-bodies": ("cstop", "files", BODIES, "capture"),
}
# Replies near the frame's 16 MiB: growth >= 13 MiB up to >= 14 MiB.
WIDE = ("observe-bodies", "observe-cap", "stop-bodies", "page-bodies", "page-cap")
REPEAT = ("observe-cap", "1000x15000")


def load(name: str) -> Any:
    spec = importlib.util.spec_from_file_location(name.replace("-", "_"), HERE / f"{name}.py")
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def sizes_of(name: str, short: bool) -> tuple[str, ...]:
    """Plant runs take two cells 4x apart; page-behind's two have pages of equal length."""
    sizes = SERIES[name][2]
    return sizes if not short else sizes[-2:] if name == "page-behind" else sizes[:2]


def status(pid: int) -> dict[str, int]:
    found = (line.partition(":") for line in Path(f"/proc/{pid}/status").read_text().splitlines())
    return {key: int(value.split()[0]) * 1024 for key, _, value in found if key in ("VmRSS", "VmHWM", "VmStk")}


def supplied(shape: str, size: str) -> int:
    """What a size puts into the capture: file bytes, else rows (events: rounds)."""
    count, _, each = size.partition("x")
    return int(count) * int(each or 1)


def prepare(start: Any, ctx: Any, s: Any, kind: str, shape: str, size: str) -> tuple[dict[str, Any], dict[str, Any]]:
    """The capture of SHAPE at SIZE; → the request whose reply is of KIND, the transfer it reads ({} = none yet)."""
    if shape == "events":
        world = ctx.model.World(s, configuration=ctx.diagnostic.profile())
        world.batch([world.request(statement="n26 memory")])
        for op in ("close", "open") * int(size):
            ctx.equal(s.send({"op": op}).header.get("decision"), "ok", op)
    else:
        ctx.configure(s, start.FRAME, "epoch-paged" if kind == "cstop" else None)
        if shape in ("files", "filehash"):
            count, _, each = size.partition("x")
            start.imported(ctx, s, *start.files([i.to_bytes(4) + bytes(int(each) - 4) for i in range(int(count))]))
        elif shape == "links":
            start.imported(ctx, s, start.links(["x"] * int(size)))
        else:
            start.imported(ctx, s, [], acks=[{"ticket": start.hex32(i), "generation": 1} for i in range(1, int(size) + 1)])
    if kind in ("stop", "cstop"):
        cut = s.send({"op": "cut", "hook": "before.open_root", "occurrence": 1})
        ctx.equal(cut.header.get("decision"), "ok", "cut installed")
        return {"op": "open"}, {}
    if kind == "observe":
        return {"op": "observe"}, {}
    if kind == "start":
        return {"op": "observe", "paged": True}, {}
    transfer = s.send({"op": "observe", "paged": True}).header["result"]["transfer"]
    request = {"op": "diagnostic-page", "transfer_id": transfer["id"], "section": SECTION[shape], "position": 0}
    while kind == "end" and request["position"] < total_of(transfer, SECTION[shape]):
        request["position"] += len(items_of(s, request))
    return request, transfer


def total_of(transfer: dict[str, Any], name: str) -> int:
    return next(int(section["total"]) for section in transfer["sections"] if section["name"] == name)


def items_of(s: Any, request: dict[str, Any]) -> list[Any]:
    items = s.send(request).header["result"]["items"]
    if not items:
        raise ValueError(f"no progress at {request}")
    return items


def held(s: Any, shape: str, reply: Any, transfer: dict[str, Any]) -> int:
    """What the driver says it holds of a shape's input: the reply's own values, or the transfer's inventory + files."""
    if transfer:
        if shape not in ("files", "filehash"):
            return total_of(transfer, SECTION[shape])
        request, total = {"op": "diagnostic-page", "transfer_id": transfer["id"], "section": "files", "position": 0}, 0
        while request["position"] < total_of(transfer, "files"):
            page = items_of(s, request)
            total += sum(item["bytes"] for item in page)
            request["position"] += len(page)
        return total
    observation = reply.header.get("observation") or reply.header["result"]
    if shape == "files":
        return sum(map(len, reply.bodies.values()))
    if shape == "links":
        return len(observation["model"]["live"]["bindings"])
    return len(observation["events"]) if shape == "events" else len(reply.header["acknowledged"])


def misfits(kind: str, header: dict[str, Any], request: dict[str, Any], transfer: dict[str, Any]) -> list[str]:
    """How a reply is not the KIND its cell names."""
    if kind in ("page", "end"):
        result = header.get("result", {})
        if header.get("decision") != "ok" or not isinstance(result.get("items"), list):
            return ["no page"]
        total, position, count = total_of(transfer, request["section"]), request["position"], len(result["items"])
        want = {"transfer_id": transfer["id"], "section": request["section"], "total": total, "position": position} | (
            {"next_position": position + count} if position + count < total else {})
        wrong = [key for key in ("transfer_id", "section", "total", "position", "next_position")
                 if result.get(key) != want.get(key)]
        if (count == 0) != (kind == "end") or count > total - position:
            wrong.append(f"{count} items")
        return [f"page: {' '.join(wrong)}"] if wrong else []
    stopped = kind in ("stop", "cstop")
    if stopped:
        if header.get("decision") != "pending" or header["stopped"].get("hook") != "before.open_root":
            return ["not stopped at the cut"]
        if (kind == "cstop") != ("acknowledged_count" in header) or (kind == "stop") != ("acknowledged" in header):
            return ["another stopped form"]
    elif header.get("decision") != "ok":
        return [f"decision {header.get('decision')}"]
    observation = header.get("observation" if stopped else "result", {})
    if kind in ("start", "cstop"):
        found = observation.get("transfer", {})
        names = [section["name"] for section in found.get("sections", [])]
        return [] if found.get("kind") == "observation" and names == SECTIONS else ["no descriptor"]
    return [] if {"model", "events", "attachments"} <= observation.keys() else ["no inline observation"]


def measure(start: Any, observe: Any, ctx: Any, name: str, size: str, resident: bool, out: str) -> dict[str, Any]:
    kind, shape, *_ = SERIES[name]
    text, invalid = "", []
    with ctx.session(timeout=7200.0) as s:
        request, transfer = prepare(start, ctx, s, kind, shape, size)
        pid = s.process.pid
        exe = str(Path(ctx.driver).resolve())
        observer = None if resident else observe.attach(pid, exe, [("serve", observe.compiled(exe, SERVE))], out)
        Path(f"/proc/{pid}/clear_refs").write_text("5")
        before = status(pid)
        began = time.monotonic()
        reply = s.send(request)
        seconds = round(time.monotonic() - began, 2)
        after = status(pid)
        if observer:
            text, invalid = observe.detach(observer[0], out, observer[1])
        invalid += misfits(kind, reply.header, request, transfer)
        if not invalid:
            transfer = transfer or (reply.header.get("observation") or reply.header["result"]).get("transfer", {})
            has, wants = held(s, shape, reply, transfer), supplied(shape, size)
            if not wants <= has <= (1 << 40 if shape == "events" else 2 * wants + 64):
                invalid.append(f"the driver holds {has} of {wants}")
    row = {"series": name, "size": size, "supplied": supplied(shape, size), "blobs": len(reply.bodies),
           "head": start.size(reply.header), "data": sum(map(len, reply.bodies.values())), "seconds": seconds,
           "before": before, "after": after, "stack": after["VmStk"] - before["VmStk"],
           "resident": after["VmHWM"] - before["VmRSS"], "invalid": invalid}
    if not resident:
        rows, _ = observe.rows(text)
        invalid += observe.findings(text)
        if len(rows) == 1 and rows[0][:2] == ("serve", 0):
            row |= {"kept": rows[0][2], "peak": rows[0][3], "alloc": rows[0][4]}
        else:
            invalid.append(f"region rows {[found[:2] for found in rows]}")
    return row


def misordered(row: dict[str, Any], resident: bool) -> list[str]:
    """Why a cell's quantities are not one run's."""
    if any(type(row.get(quantity)) is not int for quantity in (("resident",) if resident else ("kept", "peak", "alloc", "stack"))):
        return ["a quantity is missing"]
    if resident or (0 <= row["kept"] <= row["peak"] <= row["alloc"] and row["alloc"] > 0):
        return []
    return ["counters out of order"]


def repeated(again: dict[str, Any], first: dict[str, Any]) -> tuple[bool, str]:
    """A repeated exact cell against its first run: its own validity, the attachment count, each quantity within SPAN."""
    invalid = again["invalid"] + misordered(again, False) + ([] if again["blobs"] == first["blobs"] else ["another attachment count"])
    far = [quantity for quantity in ("peak", "kept", "stack") if abs(again[quantity] - first[quantity]) > SPAN] if not invalid else []
    return not invalid and not far, f"INVALID {'; '.join(invalid)}" if invalid else (
        f"{[(quantity, first[quantity], again[quantity]) for quantity in ('peak', 'kept', 'stack', 'alloc')]}")


def verdict(name: str, rows: list[dict[str, Any]], resident: bool, short: bool, expected: bool) -> tuple[bool, str]:
    """A series against its expectation (contract, Memory) → as expected?, why."""
    kind, shape, _, axis = SERIES[name]
    invalid = [f"{row['size']}: {problem}" for row in rows for problem in row["invalid"] + misordered(row, resident)]
    if [row["size"] for row in rows] != list(sizes_of(name, short)):
        invalid.append(f"cells {[row['size'] for row in rows]}")
    if invalid or len(rows) < 2:
        return False, f"INVALID {'; '.join(invalid) or 'fewer than two cells'}"
    quantities = ("resident",) if resident else ("peak", "kept", "stack")
    if len({row["blobs"] for row in rows}) != 1:
        invalid.append(f"attachment counts {[row['blobs'] for row in rows]}")
    first, last = rows[0], rows[-1]
    reply = [row["head"] + row["data"] for row in rows]
    if axis == "capture" or (short and shape != "files"):
        grown = last["supplied"] >= 4 * first["supplied"] > 0
    elif short:
        grown = last["data"] >= 4 * first["data"] > 0
    else:
        grown = reply[-1] >= 4 * reply[0] > 0
    if not grown or (axis == "reply" and sorted(set(reply)) != reply):
        invalid.append(f"no growth: supplied {[row['supplied'] for row in rows]}, replies {reply}")
    if name in WIDE and not short and (reply[-1] - reply[0] < 13 << 20 or reply[-1] < 14 << 20):
        invalid.append(f"not wide: replies {reply}")
    if invalid:
        return False, f"INVALID {'; '.join(invalid)}"
    if resident:
        over = [f"{row['size']}: resident {row['resident']}" for row in rows if row["resident"] > RESIDENT]
        signal = last["resident"] > RESIDENT
    else:
        spans = {q: max(row[q] for row in rows) - min(row[q] for row in rows) for q in quantities}
        over = [f"{q} spans {span}: {[row[q] for row in rows]}" for q, span in spans.items() if span > SPAN]
        signal = last["peak"] - first["peak"] > SPAN
    found = "; ".join(over) or "flat"
    return (signal, f"signal: {found}" if signal else f"NO SIGNAL: {found}") if expected else (not over, found)


def selftest() -> int:
    def cells(name: str = "observe-cap", short: bool = False, at: int = -1, **change: Any) -> list[dict[str, Any]]:
        _, shape, _, axis = SERIES[name]
        out = []
        for i, size in enumerate(sizes_of(name, short)):
            data = supplied(shape, size) if axis == "reply" and shape == "files" else 0
            head = 250000 if data else supplied(shape, size) * 100 if axis == "reply" else 713
            out.append({"series": name, "size": size, "supplied": supplied(shape, size), "blobs": 9, "head": head, "data": data,
                        "invalid": [], "peak": 50000 + i, "kept": 1672, "alloc": 10 ** 7, "stack": 0, "resident": 4096})
        out[at] |= change
        return out

    big = 50000 + SPAN + 2
    missing = cells()
    del missing[1]["peak"]
    planted: list[tuple[str, bool, tuple[bool, str]]] = [  # case, wanted, got; an expected-red series = the last argument
        ("clean", True, verdict("observe-cap", cells(), False, False, False)),
        ("clean capture", True, verdict("start-bodies", cells("start-bodies"), False, False, False)),
        ("clean short", True, verdict("observe-bodies", cells("observe-bodies", True), False, True, False)),
        ("clean resident", True, verdict("observe-cap", cells(), True, False, False)),
        ("at the span", True, verdict("observe-cap", cells(peak=50000 + SPAN), False, False, False)),
        ("peak", False, verdict("observe-cap", cells(peak=big), False, False, False)),
        ("peak in the middle", False, verdict("observe-cap", cells(at=1, peak=big), False, False, False)),
        ("peak falls", False, verdict("observe-cap", cells(at=0, peak=big), False, False, False)),
        ("kept", False, verdict("start-bodies", cells("start-bodies", at=0, kept=1672 - SPAN - 1), False, False, False)),
        ("stack", False, verdict("observe-cap", cells(stack=SPAN + 1), False, False, False)),
        ("resident", False, verdict("observe-cap", cells(resident=RESIDENT + 1), True, False, False)),
        ("wrong kind", False, verdict("observe-cap", cells(invalid=["no page"]), False, False, False)),
        ("no growth", False, verdict("observe-cap", cells(data=10 ** 6), False, False, False)),
        ("a longer log behind an equal reply", False, verdict("stop-acks", cells("stop-acks", head=409600), False, False, False)),
        ("not wide", False, verdict("observe-cap", cells(data=5 * 10 ** 6), False, False, False)),
        ("missing cell", False, verdict("observe-cap", cells()[::2], False, False, False)),
        ("missing peak", False, verdict("observe-cap", missing, False, False, False)),
        ("kept over peak", False, verdict("observe-cap", cells(kept=60000), False, False, False)),
        ("attachments vary", False, verdict("observe-cap", cells(blobs=10), False, False, False)),
        ("kill", True, verdict("observe-cap", cells(peak=big), False, False, True)),
        ("kill, resident", True, verdict("observe-cap", cells(resident=RESIDENT + 1), True, False, True)),
        ("no kill: flat", False, verdict("observe-cap", cells(), False, False, True)),
        ("no kill: at the span", False, verdict("observe-cap", cells(peak=50000 + SPAN), False, False, True)),
        ("no kill: stack alone", False, verdict("observe-cap", cells(stack=SPAN + 1), False, False, True)),
        ("no kill: the peak falls", False, verdict("observe-cap", cells(at=0, peak=big), False, False, True)),
        ("no kill: wrong kind", False, verdict("observe-cap", cells(peak=big, invalid=["no page"]), False, False, True)),
        ("no kill: region row missing", False, verdict("observe-cap", cells(peak=big, invalid=["region rows []"]), False, False, True)),
    ]
    cell = cells()[-1]
    planted += [("repeat", True, repeated(dict(cell), cell)),
                ("repeat at the span", True, repeated({**cell, "peak": cell["peak"] + SPAN}, cell)),
                ("repeat apart", False, repeated({**cell, "peak": cell["peak"] + SPAN + 1}, cell)),
                ("repeat: a finding", False, repeated({**cell, "invalid": ["no page"]}, cell)),
                ("repeat: fewer bytes requested than live", False, repeated({**cell, "alloc": cell["peak"] - 1}, cell)),
                ("repeat: another attachment count", False, repeated({**cell, "blobs": cell["blobs"] + 1}, cell))]
    page = {"op": "diagnostic-page", "decision": "ok", "result": {
        "transfer_id": "t", "section": "data", "total": 9, "position": 0, "items": [1, 2], "next_position": 2}}
    request, transfer = {"section": "data", "position": 0}, {"id": "t", "sections": [{"name": "data", "total": 9}]}
    planted.append(("a page", True, (not misfits("page", page, request, transfer), "")))
    for change in ({"next_position": 3}, {"position": 1}, {"items": []}, {"section": "files"}, {"items": [0] * 10}, {"total": 8}):
        wrong = {**page, "result": {**page["result"], **change}}
        planted.append((f"page {change}", False, (not misfits("page", wrong, request, transfer), "")))
    planted.append(("an empty observation", False, (not misfits("observe", {"decision": "ok", "result": {}}, {}, {}), "")))
    failed = [f"{case}: {why}" for case, wanted, (got, why) in planted if got != wanted]
    print(f"n26-memory selftest: {len(planted)} cases, {failed or 'pass'}")
    return 1 if failed else 0


def main(argv: list[str]) -> int:
    if argv == ["selftest"]:
        return selftest()
    flags = {arg for arg in argv if arg.startswith("--")}
    expected = set(argv.pop(argv.index("--fail") + 1).split(",")) if "--fail" in argv else set()
    args = [arg for arg in argv if not arg.startswith("--")]
    resident, short = "--resident" in flags, "--short" in flags
    names = args[2:] or list(WIDE if resident else SERIES)
    if len(args) < 2 or flags - {"--resident", "--short", "--fail"} or set(names) - set(SERIES) or len(set(names)) < len(names) \
            or not expected <= set(names) or (resident and set(names) - set(WIDE)):
        print(__doc__, file=sys.stderr)
        return 2
    registered = not flags and not args[2:]
    if resident:  # freed pages go back at once, so a new buffer is newly resident
        os.environ["MIMALLOC_PURGE_DELAY"] = "0"
    start, observe = load("n26-start"), load("fresh-observe")
    ctx = start.Ctx(args[0], args[1])
    inputs = [Path(args[0]), Path(__file__), HERE / "n26-start.py", HERE / "fresh-observe.py",
              *(Path(args[1]) / f"TestsU4/{module}.py" for module in ("oracle", "transport", "model", "cases_diagnostic"))]
    for path in inputs:
        print(f"n26-memory input {path.name} {hashlib.sha256(path.read_bytes()).hexdigest()}")
    wrong = 0
    with tempfile.TemporaryDirectory() as tmp:
        for name in names:
            rows = []
            for size in sizes_of(name, short):
                rows.append(measure(start, observe, ctx, name, size, resident, f"{tmp}/{name}-{size}.out"))
                print(json.dumps(rows[-1]), flush=True)
            ok, why = verdict(name, rows, resident, short, name in expected)
            wrong += not ok
            print(f"n26-memory {name} {'as expected' if ok else 'FAIL'}: {why}", flush=True)
            if registered and name == REPEAT[0]:
                again = measure(start, observe, ctx, *REPEAT, resident, f"{tmp}/repeat.out")
                same, why = repeated(again, rows[-1])
                wrong += not same
                print(json.dumps(again))
                print(f"n26-memory repeat of {' '.join(REPEAT)} {'as expected' if same else 'FAIL'}: {why}", flush=True)
    print(f"n26-memory {'registered' if registered else 'diagnostic'} run: series={len(names)} unexpected={wrong}")
    return 1 if wrong else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
