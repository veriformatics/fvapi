#!/usr/bin/env python3
"""SW-N26b start cases (contract docs/contracts/U4A-storewalk-n26.md, pairs R1-a … R3-c + B3, B4; tables E-A57): when a
capture answers inline, when it starts a transfer, which chunk size the transfer gets and when it is refused; every
transfer is then read to its end. Expected chunk sizes come from `largest` below, an independent count of the canonical
replies over a twin capture's own items (no driver number enters it).
S1 = R1-a (inline selection at B = 910 | 909), S2 = R1-b (paused, 722 | 721), S3 = R1-c (a complete inline header over
16 MiB turns to the paged alternative), S4 = R1-d (1,024 | 1,025 distinct bodies), S5 = R2-a (65,536 acknowledgments:
only the eager aggregate was over B), S6 = R2-b (pure: the descriptor's reply at B and B - 1), S7 = R3-a (a file no
65,536-byte part page fits), S8 = R3-b (the old size kept when it fits), S9 = R3-c (sizes that fit
do not form a range), S10 = the oracle over random sources x limits (seed fixed), S11 = the held events beside the
descriptor, byte by byte, S12 = transfer ids only rise (E-A24b), wherever a close that first settles its queue pauses.
Usage (vflab, repo root): python3 -I tests/store/model/n26-start.py DRIVER BLIND [S1 ... S12]. rc 0 = every selected case
passed; 1 = a case failed (its error printed); 2 = usage."""
from __future__ import annotations

import copy
import hashlib
import importlib
import json
import random
import sys
import time
import traceback
from collections.abc import Callable
from pathlib import Path
from typing import Any

FRAME = 16777216
CHUNK = 65536
ITEMS = 1024


def size(value: Any) -> int:
    return len(json.dumps(value, separators=(",", ":"), sort_keys=True, ensure_ascii=False).encode())


def hex32(number: int) -> str:
    return f"{number:032x}"


class Ctx:
    def __init__(self, driver: str, blind: str) -> None:
        sys.path.insert(0, blind)
        self.driver = driver
        self.oracle = importlib.import_module("TestsU4.oracle")
        self.transport = importlib.import_module("TestsU4.transport")
        self.model = importlib.import_module("TestsU4.model")
        self.diagnostic = importlib.import_module("TestsU4.cases_diagnostic")
        self.check = self.transport.check
        self.equal = self.transport.equal

    def session(self, backend: str = "model", timeout: float = 3600.0) -> Any:
        return self.transport.Harness(Path(self.driver), timeout=timeout).session(backend)

    def configure(self, s: Any, limit: int, mode: str | None = None) -> None:
        cfg = self.oracle.configure()
        cfg["observation_limits"] = {**cfg["observation_limits"], "bytes": limit}
        if mode:
            cfg["capture_mode"] = mode
        self.equal(s.send(cfg).header.get("decision"), "ok", "configure ok")


def imported(ctx: Ctx, s: Any, nodes: list[dict[str, Any]], bodies: list[tuple[str, bytes]] | None = None,
             acks: list[dict[str, Any]] | None = None) -> None:
    reply = s.send({"op": "import", "nodes": nodes, "acknowledgments": acks or []}, bodies or [])
    ctx.equal(reply.header.get("decision"), "ok", "import ok")


def files(contents: list[bytes]) -> tuple[list[dict[str, Any]], list[tuple[str, bytes]]]:
    """Root temporaries holding `contents`."""
    nodes = [{"path": ".fvapi-tmp-" + hex32(i), "kind": "regular", "data": hex32(700000 + i)}
             for i in range(1, len(contents) + 1)]
    return nodes, [(node["data"], data) for node, data in zip(nodes, contents, strict=True)]


def links(targets: list[str]) -> list[dict[str, Any]]:
    return [{"path": ".fvapi-tmp-" + hex32(i), "kind": "symlink", "target": target}
            for i, target in enumerate(targets, 1)]


def page_header(ident: str, name: str, total: int, position: int, items: list[Any], blobs: list[Any]) -> dict[str, Any]:
    result = {"transfer_id": ident, "section": name, "position": position, "total": total, "items": items}
    if position + len(items) < total:
        result["next_position"] = position + len(items)
    return {"op": "diagnostic-page", "decision": "ok", "result": result, "blobs": blobs}


def walk(ctx: Ctx, s: Any, start: dict[str, Any], limit: int, retry: bool = False) -> dict[str, list[Any]]:
    """Reads the whole transfer: each page the longest prefix that fits min(limit, 16 MiB), a retry identical, the last
    page empty, the files whole; then the acknowledged release. → section → items."""
    cap = min(limit, FRAME)
    transfer = start["transfer"]
    ident, chunk = transfer["id"], transfer["chunk_bytes"]
    sections: dict[str, list[Any]] = {}
    parts: list[bytes] = []
    for section in transfer["sections"]:
        name, total = section["name"], section["total"]
        items: list[Any] = []
        cuts: list[tuple[int, int]] = []
        while True:
            request = {"op": "diagnostic-page", "transfer_id": ident, "section": name, "position": len(items)}
            reply = s.send(request)
            result = reply.header["result"]
            data = [reply.bodies[item["data"]] for item in result["items"]] if name == "data" else []
            header, body = size(reply.header), sum(map(len, data))
            ctx.check(header <= cap and header + body <= cap, f"{name} {len(items)}: page {header} + {body} over {cap}")
            ctx.check(bool(result["items"]) == (len(items) < total), f"{name} {len(items)}: {total} items, page empty?")
            if retry:
                again = s.send(request)
                ctx.equal((again.header, again.bodies), (reply.header, reply.bodies), f"{name} {len(items)}: retry")
            cuts.append((len(items), len(result["items"])))
            items += result["items"]
            parts += data
            if "next_position" not in result:
                break
            ctx.equal(result["next_position"], len(items), f"{name}: next position")
        ctx.equal(len(items), total, f"{name}: total")
        for position, count in cuts:  # one more item fits no page
            if position + count < total and count < ITEMS:
                window = items[position:position + count + 1]
                sizes = [len(part) for part in parts[position:position + count + 1]] if name == "data" else []
                blobs = [{"id": item["data"], "bytes": n, "sha256": "0" * 64}
                         for item, n in zip(window, sizes, strict=False)]
                header = size(page_header(ident, name, total, position, window, blobs))
                ctx.check(header > cap or header + sum(sizes) > cap, f"{name} {position}: {count} items, one more fits")
        end = s.send({"op": "diagnostic-page", "transfer_id": ident, "section": name, "position": total}).header["result"]
        ctx.equal((end["items"], "next_position" in end), ([], False), f"{name}: empty last page")
        sections[name] = items
    joined: dict[str, bytes] = {item["id"]: b"" for item in sections["files"]}
    for item, data in zip(sections["data"], parts, strict=True):
        ctx.equal(item["offset"], len(joined[item["file"]]), "part offset")
        joined[item["file"]] += data
        ctx.check(len(data) <= chunk, "part length")
    for item in sections["files"]:
        data = joined[item["id"]]
        ctx.equal((len(data), hashlib.sha256(data).hexdigest()), (item["bytes"], item["sha256"]), "file whole")
    ctx.equal(s.send({"op": "diagnostic-release", "transfer_id": ident, "ack": True}).header["result"],
              {"transfer_id": ident, "state": "complete"}, "acknowledged release")
    return sections


def data_items(lengths: list[tuple[str, int]], chunk: int) -> list[tuple[dict[str, Any], int]]:
    out: list[tuple[dict[str, Any], int]] = []
    for ident, length in lengths:
        for index in range(max(1, -(-length // chunk))):
            out.append(({"file": ident, "offset": index * chunk, "data": hex32(len(out) + 1)},
                        min(chunk, length - index * chunk)))
    return out


def startable(ident: str, name: str, items: list[tuple[Any, int | None]], cap: int) -> bool:
    """Every position of a section has a page that fits (some prefix of what is left), its end an empty one."""
    total = len(items)
    if size(page_header(ident, name, total, total, [], [])) > cap:
        return False
    for position in range(total):
        fits = False
        for count in range(1, min(total - position, ITEMS) + 1):
            window = items[position:position + count]
            blobs = [{"id": item["data"], "bytes": length, "sha256": "0" * 64}
                     for item, length in window if length is not None]
            header = size(page_header(ident, name, total, position, [item for item, _ in window], blobs))
            body = sum(length or 0 for _, length in window)
            if header <= cap and header + body <= cap:
                fits = True
                break
            if count == 2:  # one more item outweighs the member the last page drops
                break
        if not fits:
            return False
    return True


def feasible(capture: tuple[dict[str, Any], dict[str, list[Any]]], limit: int) -> Callable[[int], bool]:
    """E-A57 par. 3 at a chunk size: the descriptor and every page fit. The digits of the chunk size and of the data total
    are the descriptor's only variable bytes."""
    start, sections = capture
    cap = min(limit, FRAME)
    ident = start["transfer"]["id"]
    fixed_pages = all(startable(ident, name, [(item, None) for item in items], cap)
                      for name, items in sections.items() if name != "data")
    lengths = [(item["id"], item["bytes"]) for item in sections["files"]]
    held = size(sections["events"])
    start = copy.deepcopy(start)
    entry = next(section for section in start["transfer"]["sections"] if section["name"] == "data")
    start["transfer"]["chunk_bytes"], entry["total"] = 0, 0
    fixed = size(start) - 2
    reply = size({"op": "observe", "decision": "ok", "result": start, "blobs": []}) - 2
    longest = max((length for _, length in lengths), default=0)

    def fits(chunk: int) -> bool:
        if not fixed_pages or min(chunk, longest) > cap:
            return False
        digits = len(str(chunk)) + len(str(sum(max(1, -(-length // chunk)) for _, length in lengths)))
        return held + fixed + digits <= limit and reply + digits <= cap and \
            startable(ident, "data", list(data_items(lengths, chunk)), cap)

    return fits


def largest(capture: tuple[dict[str, Any], dict[str, list[Any]]], limit: int) -> int | None:
    """The largest feasible chunk size; None = there is none."""
    fits = feasible(capture, limit)
    return next((chunk for chunk in range(CHUNK, 0, -1) if fits(chunk)), None)


def captured(ctx: Ctx, setup: Any, limit: int, mode: str | None = None, backend: str = "model") -> Any:
    """setup, then a paged observe at `limit`: → (descriptor, sections), or None after rc70 observation_limit at the send."""
    harness = ctx.transport.Harness(Path(ctx.driver), timeout=600.0)
    stage = "setup"
    try:
        with harness.session(backend) as s:
            ctx.configure(s, limit, mode)
            setup(s)
            stage = "observe"
            start = s.send({"op": "observe", "paged": True}).header["result"]
            stage = "walk"
            return start, walk(ctx, s, start, limit)
    except Exception:
        last = harness.evidence.invocations[-1] if harness.evidence.invocations else {}
        if stage == "observe" and last.get("rc") == 70 and "unavailable observation_limit" in (last.get("stderr") or ""):
            return None
        raise


def s1(ctx: Ctx) -> None:
    for limit, inline in ((910, True), (909, False)):
        with ctx.session() as s:
            ctx.configure(s, limit)
            imported(ctx, s, [])
            result = s.send({"op": "observe"}).header["result"]
            ctx.equal("transfer" not in result, inline, f"inline at {limit}")
            if not inline:
                walk(ctx, s, result, limit)


def s2(ctx: Ctx) -> None:
    cut = {"op": "cut", "hook": "before.entropy", "occurrence": 1, "role": "store"}
    for limit in (722, 721):
        harness = ctx.transport.Harness(Path(ctx.driver), timeout=120.0)
        stage = "setup"
        try:
            with harness.session("model") as s:
                ctx.configure(s, limit)
                ctx.equal(s.send(cut).header.get("decision"), "ok", "cut ok")
                stage = "init"
                header = s.send({"op": "init", "store_id": hex32(9), "founder": ctx.oracle.FOUNDER}).header
                stage = "stopped"
                ctx.check(limit == 722 and "transfer" not in header["observation"] and
                          header["stopped"]["stop_id"] == 1, f"{limit}: {str(header)[:200]}")
        except Exception:
            last = harness.evidence.invocations[-1]
            if not (limit == 721 and stage == "init" and last.get("rc") == 70 and
                    "observation_limit" in last.get("stderr", "")):
                raise


def s3(ctx: Ctx) -> None:
    with ctx.session() as s:
        ctx.configure(s, FRAME)
        imported(ctx, s, links(["x"] * 45491))
        began = time.monotonic()
        result = s.send({"op": "observe"}).header["result"]
        ctx.check("transfer" in result, f"paged alternative: {str(result)[:160]}")
        print(f"  start {time.monotonic() - began:.2f} s, chunk {result['transfer']['chunk_bytes']}")
        ctx.equal(result["transfer"]["chunk_bytes"], CHUNK, "chunk")
        sections = walk(ctx, s, result, FRAME)
        print(f"  walk done {time.monotonic() - began:.2f} s, {sum(map(len, sections.values()))} items")


def s4(ctx: Ctx) -> None:
    for count, inline in ((1023, True), (1024, False)):
        with ctx.session() as s:
            ctx.configure(s, FRAME)
            imported(ctx, s, links(["t" + hex32(i) for i in range(1, count + 1)]))
            reply = s.send({"op": "observe"})
            ctx.equal("transfer" not in reply.header["result"], inline, f"{count} links inline")
            if inline:
                ctx.equal(list(reply.bodies), [hex32(i) for i in range(1, 1025)], "attachment ids")
            else:
                walk(ctx, s, reply.header["result"], FRAME)


def s5(ctx: Ctx) -> None:
    acks = [{"ticket": hex32(i), "generation": 1} for i in range(1, 65537)]
    with ctx.session() as s:
        ctx.configure(s, 2097152, "epoch-paged")
        imported(ctx, s, [], acks=acks)
        began = time.monotonic()
        reply = s.send({"op": "observe"})
        print(f"  start {time.monotonic() - began:.2f} s")
        ctx.equal((size(reply.header), reply.header["result"]["transfer"]["chunk_bytes"]), (713, CHUNK), "descriptor")
        sections = walk(ctx, s, reply.header["result"], 2097152)
        ctx.equal(sections["acknowledgments"], acks, "acknowledgments")


def s6(ctx: Ctx) -> None:
    ample = captured(ctx, lambda s: None, FRAME, backend="pure")
    reply = size({"op": "observe", "decision": "ok", "result": ample[0], "blobs": []})
    ctx.equal(reply, 710, "descriptor reply")
    for limit in (657, reply - 5, reply - 1, reply):
        expected = largest(ample, limit)
        got = captured(ctx, lambda s: None, limit, backend="pure")
        ctx.equal(got and got[0]["transfer"]["chunk_bytes"], expected, f"chunk at {limit}")
        print(f"  B={limit} chunk={expected}")


def s7(ctx: Ctx) -> None:
    nodes, bodies = files([bytes([0, 255]) * 32768])
    ample = captured(ctx, lambda s: imported(ctx, s, nodes, bodies), FRAME, "epoch-paged")
    expected = largest(ample, CHUNK)
    ctx.check(expected is not None and expected < CHUNK, f"a smaller chunk: {expected}")
    with ctx.session() as s:
        ctx.configure(s, CHUNK, "epoch-paged")
        imported(ctx, s, nodes, bodies)
        start = s.send({"op": "observe"}).header["result"]
        ctx.equal(start["transfer"]["chunk_bytes"], expected, "chunk")
        walk(ctx, s, start, CHUNK, retry=True)
        print(f"  chunk={expected}")


def s8(ctx: Ctx) -> None:
    for data, limit in ((bytes([0, 255]) * 32768, FRAME), (b"x", CHUNK)):
        nodes, bodies = files([data])
        got = captured(ctx, lambda s, n=nodes, b=bodies: imported(ctx, s, n, b), limit, "epoch-paged")
        ctx.equal(got and got[0]["transfer"]["chunk_bytes"], CHUNK, f"{len(data)} bytes at {limit}")


def s9(ctx: Ctx) -> None:
    nodes, bodies = files([b"y" * 48])
    fits = feasible(captured(ctx, lambda s: imported(ctx, s, nodes, bodies), FRAME), 706)
    ctx.equal([fits(chunk) for chunk in (1, 2, 10, 99, 100)], [False, True, False, True, False], "not monotone")
    got = captured(ctx, lambda s: imported(ctx, s, nodes, bodies), 706)
    ctx.equal(got and got[0]["transfer"]["chunk_bytes"], 99, "the largest that fits")


def s10(ctx: Ctx) -> None:
    rng = random.Random(20261224)
    seen: dict[str, int] = {}
    for round_ in range(24):
        lengths = [rng.choice([0, 1, 9, 48, 99, 100, 999, 1000, 1400, 5000, 9999, 10000, 20000]) + rng.randrange(3)
                   for _ in range(rng.randrange(1, 9))]
        nodes, bodies = files([bytes([i]) * n for i, n in enumerate(lengths)])
        acks = [{"ticket": hex32(i), "generation": 1} for i in range(1, rng.randrange(0, 40) + 1)]
        def setup(s: Any, n: Any = nodes, b: Any = bodies, a: Any = acks) -> None:
            imported(ctx, s, n, b, a)
        ample = captured(ctx, setup, FRAME, "epoch-paged")
        for limit in sorted({rng.randrange(700, 760), rng.randrange(700, 1100), rng.randrange(900, 3000),
                             rng.randrange(1000, 22000), 730}):
            expected = largest(ample, limit)
            got = captured(ctx, setup, limit, "epoch-paged")
            ctx.equal(got and got[0]["transfer"]["chunk_bytes"], expected, f"round {round_} lengths={lengths} B={limit}")
            kind = "none" if expected is None else "old" if expected == CHUNK else f"{len(str(expected))} digits"
            seen[kind] = seen.get(kind, 0) + 1
    print(f"  chunks: {seen}")
    ctx.check(all(seen.get(kind) for kind in ("none", "old", "3 digits", "4 digits")), "every kind reached")


def s11(ctx: Ctx) -> None:
    cfg = ctx.diagnostic.profile()
    cfg["capture_mode"] = "epoch-paged"

    def run(limit: int | None) -> Any:
        harness = ctx.transport.Harness(Path(ctx.driver), timeout=300.0)
        stage = "setup"
        try:
            with harness.session("model") as s:
                w = ctx.model.World(s, configuration=copy.deepcopy(cfg))
                w.batch([w.request(statement="n26 held events")])
                w.close()
                if limit is not None:
                    low = {key: value for key, value in copy.deepcopy(w.configuration).items() if key != "capture_mode"}
                    low["observation_limits"] = {**low["observation_limits"], "bytes": limit}
                    ctx.equal(s.send(low).header.get("decision"), "ok", "closed reconfigure ok")
                stage = "observe"
                start = s.send({"op": "observe"}).header["result"]
                stage = "walk"
                return start, walk(ctx, s, start, limit or FRAME)
        except Exception:
            last = harness.evidence.invocations[-1] if harness.evidence.invocations else {}
            if stage == "observe" and last.get("rc") == 70 and "observation_limit" in (last.get("stderr") or ""):
                return None
            raise

    ample = run(None)
    whole = size(ample[1]["events"]) + size(ample[0])
    results = []
    for limit in (whole + 1, whole, whole - 1, whole - 2, whole - 3, whole - 4, whole - 5, whole - 6):
        expected = largest(ample, limit)
        got = run(limit)
        ctx.equal(got and got[0]["transfer"]["chunk_bytes"], expected, f"chunk at {limit} ({whole})")
        results.append(expected)
    print(f"  events + descriptor = {whole}: {results}")
    ctx.check(results[1] == CHUNK and None in results, "both sides reached")


def s12(ctx: Ctx) -> None:
    cfg = ctx.diagnostic.profile(batch_commands=1)
    cfg["capture_mode"] = "epoch-paged"

    def ids(cut: dict[str, Any]) -> list[str]:
        """The transfer ids of one run: an observation released, then a close over two queued tickets, cut."""
        with ctx.session(timeout=300.0) as s:
            w = ctx.model.World(s, configuration=copy.deepcopy(cfg))
            given = [s.send({"op": "observe"}).header["result"]["transfer"]["id"]]
            s.send({"op": "diagnostic-release", "transfer_id": given[0], "ack": False})
            for i in (1, 2):
                command = w.request(statement=f"n26 id {i}")
                queued = s.send({"op": "enqueue", "ticket": hex32(661000 + i), "command": command})
                ctx.equal(queued.header.get("decision"), "pending", "queued")
            ctx.equal(s.send({"op": "cut", **cut}).header.get("decision"), "ok", "cut installed")
            reply = s.send({"op": "close"}).header
            if "stopped" in reply:
                given.append(reply["observation"]["transfer"]["id"])
                old = s.send({"op": "diagnostic-page", "transfer_id": given[0], "section": "data", "position": 0}).header
                ctx.equal(old.get("decision"), "error", "a released id stays dead")
            return given

    ctx.equal(ids({"hook": "close.quiescent", "occurrence": 1}), [hex32(1), hex32(2)], "cut once the queue is settled")
    for batch in (1, 2):
        ctx.equal(ids({"hook": "batch.staged", "occurrence": batch}), [hex32(1), hex32(2)], f"cut in the close's batch {batch}")
    ctx.equal(ids({"hook": "batch.staged", "occurrence": 3}), [hex32(1)], "a close over two batches")


CASES = {f"S{i}": case for i, case in enumerate((s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12), 1)}


def main(argv: list[str]) -> int:
    if len(argv) < 2 or any(name not in CASES for name in argv[2:]):
        print(__doc__, file=sys.stderr)
        return 2
    ctx = Ctx(argv[0], argv[1])
    bad = 0
    for name in argv[2:] or list(CASES):
        try:
            CASES[name](ctx)
            print(f"n26-start {name} PASS", flush=True)
        except Exception as e:  # a failed check or a driver error = this case's FAIL
            bad += 1
            print(f"n26-start {name} FAIL: {type(e).__name__}: {str(e)[:600]}", flush=True)
            traceback.print_exc(limit=3)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
