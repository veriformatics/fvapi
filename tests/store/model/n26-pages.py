#!/usr/bin/env python3
"""SW-N26b page pairs (contract docs/contracts/U4A-storewalk-n26.md, N26b Page + B1/B2): the same session on two
drivers — FROZEN (eager pages: DevTransfer.fitPage over the eager sections) and NEW (lazy pages: ObservePage.sourcePage
over the frozen source) — must emit byte-identical output (stdout sha256 + length, rc, diagnostic, per-frame sizes).
Each session imports a synthetic blob image, starts a paged capture, walks every section from position 0 by
next_position, then releases with ack (a refusing page ends the session rc70: P3). Each case also checks that it reached
its cap on the NEW driver: P1 = 1,024 blobs (a frame carries at most 1,024 attachments) put the data, inode + binding
sections past 1,024 items (the item cap: a page of exactly 1,024 items); P2 = data
pages cut by H + D <= C (observation bytes 192 KiB, 40 KiB files: a data page shorter than both the cap and the rest);
P3 = a data part no
page fits (observation bytes 48 KiB, one 64 KiB file): the frozen data page refuses rc70 observation_limit, the counted
start gives the transfer a smaller chunk and it completes (E-A57 par. 3, ruled); P4 = blobs of 0, 255, 257, 40,961 and 150,001 bytes (data parts: an empty part, short final
256-byte blocks, a file of three 64 KiB chunks whose parts' source lists run past their lengths) = the streamed body
and digest blocks (SW-N26s c1). Pages under small limits, non-data ones included: `n26-start.py`.
Usage (vflab, repo root): python3 -I tests/store/model/n26-pages.py FROZEN NEW BLIND [P1 P2 P3 P4]. rc 0 = every selected
case matched + reached its cap; 1 = a case failed (its error printed); 2 = usage."""
from __future__ import annotations

import importlib
import sys
import traceback
from pathlib import Path
from typing import Any


class Ctx:
    def __init__(self, blind: str) -> None:
        sys.path.insert(0, blind)
        self.oracle = importlib.import_module("TestsU4.oracle")
        self.transport = importlib.import_module("TestsU4.transport")
        self.image = importlib.import_module("TestsU4.image")


def walk(ctx: Any, driver: str, sizes: list[int], limit: int,
         log: list[dict[str, Any]]) -> dict[str, Any]:
    """One session: configure (observation bytes = limit), import blobs of the given sizes, paged observe, every page."""
    harness = ctx.transport.Harness(Path(driver), timeout=600.0)
    stage = "setup"
    error = "none"
    try:
        with harness.session("model") as s:
            cfg = ctx.oracle.configure()
            cfg["observation_limits"] = {**cfg["observation_limits"], "bytes": limit}
            ctx.transport.equal(s.send(cfg).header.get("decision"), "ok", "configure ok")
            image = ctx.image.Image()
            for i, size in enumerate(sizes):
                seed = f"n26-pages {i} ".encode()
                image.put_blob((seed * (size // len(seed) + 1))[:size])
            image.import_into(s)
            stage = "observe"
            start = s.send({"op": "observe", "paged": True}).header["result"]["transfer"]
            ident = start["id"]
            for sect in start["sections"]:
                position = 0
                while True:
                    stage = f"page {sect['name']} {position}"
                    result = s.send({"op": "diagnostic-page", "transfer_id": ident, "section": sect["name"],
                                     "position": position}).header["result"]
                    count = len(result["items"])
                    log.append({"section": sect["name"], "position": position, "count": count,
                                "total": result["total"], "next": result.get("next_position")})
                    if "next_position" not in result:
                        break
                    position = result["next_position"]
            stage = "release"
            ctx.transport.equal(s.send({"op": "diagnostic-release", "transfer_id": ident, "ack": True})
                                .header["result"]["state"], "complete", "acknowledged release")
            stage = "done"
    except Exception as e:  # a refusing page ends the driver rc70: recorded, compared across the drivers
        error = f"{type(e).__name__}"
    last = harness.evidence.invocations[-1] if harness.evidence.invocations else {}
    return {"stage": stage, "error": error, "rc": last.get("rc"), "stdout_sha256": last.get("stdout_sha256"),
            "stdout_bytes": last.get("stdout_bytes"), "stderr": last.get("stderr"), "frames": last.get("frames")}


def pair(ctx: Any, frozen: str, new: str, sizes: list[int], limit: int) -> tuple[dict[str, Any], list[dict[str, Any]]]:
    old_log: list[dict[str, Any]] = []
    new_log: list[dict[str, Any]] = []
    a = walk(ctx, frozen, sizes, limit, old_log)
    b = walk(ctx, new, sizes, limit, new_log)
    for key in ("stage", "error", "rc", "stdout_sha256", "stdout_bytes", "stderr", "frames"):
        ctx.transport.check(a[key] == b[key], f"{key}: frozen {str(a[key])[:200]!r} != new {str(b[key])[:200]!r}")
    ctx.transport.check(old_log == new_log, "page logs differ")
    print(f"  pages={len(new_log)} stage={b['stage']} rc={b['rc']} stdout_bytes={b['stdout_bytes']}")
    return b, new_log


def p1(ctx: Any, frozen: str, new: str) -> None:
    b, log = pair(ctx, frozen, new, [16 + i % 7 for i in range(1024)], 16777216)
    ctx.transport.check(b["stage"] == "done", f"P1 completes: {b['stage']}")
    ctx.transport.check(any(e["count"] == 1024 for e in log), "P1 reaches the 1,024-item cap")


def p2(ctx: Any, frozen: str, new: str) -> None:
    b, log = pair(ctx, frozen, new, [40960] * 10, 196608)
    ctx.transport.check(b["stage"] == "done", f"P2 completes: {b['stage']}")
    ctx.transport.check(any(e["section"] == "data" and e["next"] is not None and e["count"] < 1024 for e in log),
                        "P2 cuts a data page by bytes")


def p3(ctx: Any, frozen: str, new: str) -> None:
    a = walk(ctx, frozen, [65536], 49152, [])
    ctx.transport.check(a["stage"].startswith("page data") and a["rc"] == 70 and
                        "observation_limit" in (a["stderr"] or ""),
                        f"P3 frozen refuses its data page: {a['stage']} rc={a['rc']}")
    b = walk(ctx, new, [65536], 49152, [])
    ctx.transport.check(b["stage"] == "done" and b["rc"] == 0, f"P3 completes: {b['stage']} rc={b['rc']}")


def p4(ctx: Any, frozen: str, new: str) -> None:
    b, log = pair(ctx, frozen, new, [0, 255, 257, 40961, 150001], 16777216)
    ctx.transport.check(b["stage"] == "done", f"P4 completes: {b['stage']}")
    data = [e for e in log if e["section"] == "data"]
    ctx.transport.check(bool(data) and data[0]["total"] >= 7, "P4 reaches its 7 data parts")


CASES = {"P1": p1, "P2": p2, "P3": p3, "P4": p4}


def main(argv: list[str]) -> int:
    if len(argv) < 3 or any(name not in CASES for name in argv[3:]):
        print(__doc__, file=sys.stderr)
        return 2
    frozen, new, blind, names = argv[0], argv[1], argv[2], argv[3:] or list(CASES)
    ctx = Ctx(blind)
    bad = 0
    for name in names:
        try:
            CASES[name](ctx, frozen, new)
            print(f"n26-pages {name} PASS")
        except Exception as e:  # a mismatch, a missed cap or a harness error = this case's FAIL
            bad += 1
            print(f"n26-pages {name} FAIL: {type(e).__name__}: {e}")
            traceback.print_exc(limit=2)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
