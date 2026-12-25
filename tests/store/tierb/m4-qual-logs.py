#!/usr/bin/env python3
"""M4 §9 R14 (g) log-content plants for m4-qual.sh: the claim is the named cause in the log, never the exit alone.
  skip PLANT_LOG CLEAN_LOG — the membership-skip build's count log: every lazy-alloc route entered 0 times
    (`have E,F,R=[0, 0, 0]`), FAIL exactly where its floor is positive (≥ 1 such), no other FAIL/PROBLEM/INCOMPLETE,
    `count bad=` = those failures, and its tags + digests lines = the clean arm's (same effects, normalized digests);
  forward DIR — m4-run.sh hist cells with the hist map forwarded: neither hist-f1.log nor hist-f2.log names `bad window`;
  trace DIR — the same with f1's registered trace altered: hist-f1.log carries a `PROBLEM <win> ep=… k=… subn=… want …`
    line, hist-f2.log none, neither `bad window`.
Exit 0 = the cause holds, 1 = it does not (each failed condition printed), 2 = usage."""

from __future__ import annotations

import re
import sys
from pathlib import Path

TRACE = re.compile(r"PROBLEM [A-Z]\w* ep=\d+ k=\d+ subn=\d+ want \d+")


def lines(path: str) -> list[str]:
    return Path(path).read_text(errors="replace").splitlines()


def effects(text: list[str]) -> list[str]:
    """`tags=[…] digests setup=… reply=…` of every measured batch, in order (count mode: one per program)."""
    return [ln[ln.index(" tags="):] for ln in text if " measured=" in ln and " tags=" in ln]


ROUTE = re.compile(r" count route \S+ have E,F,R=\[([\d, ]+)\] need=\[([\d, ]+)\] (ok|FAIL)$")


def skip(plant: str, clean: str) -> list[str]:
    """Every route entered 0 times; exactly the routes with a positive floor FAIL; nothing else fails."""
    text, bad = lines(plant), []
    routes = [(ln, m) for ln in text if (m := ROUTE.search(ln))]
    want_fail = [ln for ln, m in routes if any(int(v) for v in m.group(2).split(","))]
    fails = [ln for ln, m in routes if m.group(3) == "FAIL"]
    if not routes or not want_fail or any(m.group(1) != "0, 0, 0" for _, m in routes) or fails != want_fail:
        bad.append(f"routes {len(routes)}: all must be entered 0 times and FAIL exactly where the floor > 0 "
                   f"(FAIL {len(fails)}, positive floors {len(want_fail)})")
    other = [ln for ln in text if ("FAIL" in ln and ln not in fails) or " PROBLEM " in ln or "INCOMPLETE" in ln]
    if other:
        bad.append(f"other failures: {other[:3]}")
    total = [ln for ln in text if re.search(r" count bad=\d+$", ln)]
    if len(total) != 1 or not total[0].endswith(f"count bad={len(fails)}"):
        bad.append(f"count verdict {total}, want bad={len(fails)}")
    if effects(text) != effects(lines(clean)) or not effects(text):
        bad.append("tags/digests differ from the clean arm's (or none)")
    return bad


def forward(root: str, trace: bool) -> list[str]:
    bad = []
    f1, f2 = (lines(str(Path(root) / f"hist-{s}.log")) for s in ("f1", "f2"))
    for name, text in (("f1", f1), ("f2", f2)):
        if any("bad window" in ln for ln in text):
            bad.append(f"hist-{name}.log names `bad window` (map not forwarded)")
    hits = [sum(1 for ln in text if TRACE.search(ln)) for text in (f1, f2)]
    if trace and (hits[0] == 0 or hits[1] != 0):
        bad.append(f"trace mismatch lines f1 {hits[0]} (want ≥ 1), f2 {hits[1]} (want 0)")
    if not trace and any(hits):
        bad.append(f"trace mismatch lines f1 {hits[0]}, f2 {hits[1]} on the clean map")
    return bad


def main(argv: list[str]) -> int:
    if argv[:1] == ["skip"] and len(argv) == 3:
        bad = skip(argv[1], argv[2])
    elif argv[:1] in (["forward"], ["trace"]) and len(argv) == 2:
        bad = forward(argv[1], argv[0] == "trace")
    else:
        print(__doc__, file=sys.stderr)
        return 2
    for b in bad:
        print(f"m4-qual-logs {argv[0]} FAIL {b}")
    print(f"m4-qual-logs {argv[0]} {'ok' if not bad else 'FAIL'}")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
