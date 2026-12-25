#!/usr/bin/env python3
"""Firing record of hist-probe count mode's complete-trace grade (`whole_trace`) on synthetic observer texts, no
observer or driver (runs anywhere): the clean trace yields no finding; each plant yields >= 1 finding naming its
class. Run from the repo root: `python3 tests/store/model/hist-count-plants.py`. rc 0 = all of that held, else 1."""
from __future__ import annotations

import importlib.util
import sys
from pathlib import Path
from typing import Any


def load(name: str, file: Path) -> Any:
    spec = importlib.util.spec_from_file_location(name, file)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


hp = load("hist_probe", Path(__file__).with_name("hist-probe.py"))


def c(name: str, ep: int, k: int) -> str:
    return f"C {name} {ep} {k} live=10 peak=20 ipeak=20 alloc=30 x=0 sub=0 subp=0 suba=0 subn=1"


def w(name: str, ep: int, checks: int, restarts: int = 0) -> str:
    return f"W {name} {ep} checks={checks} live=10 peak=20 alloc=30 restarts={restarts} x=0 sub=0 subp=0 suba=0 " \
        "subn=1 dsub=0"


B = [c("B", 0, 0), w("B", 0, 1)]
CLEAN = [c("A", 0, 0), c("A", 0, 1), w("A", 0, 2), *B]
PLANTS: dict[str, tuple[list[str], str]] = {
    "malformed": ([*CLEAN, "C A 0 x live=1"], "C lines"),
    "orphan-window": ([*CLEAN, c("Z", 0, 0)], "undeclared window"),
    "orphan-episode": ([*CLEAN, c("A", 1, 0)], "outside every opened episode"),
    "k-gap": ([c("A", 0, 0), c("A", 0, 2), w("A", 0, 2), *B], "k ["),
    "checks": ([c("A", 0, 0), c("A", 0, 1), w("A", 0, 3), *B], "checks=3"),
    "restarts": ([c("A", 0, 0), c("A", 0, 1), w("A", 0, 2, restarts=1), *B], "restarts=1"),
    "two-episodes": ([*CLEAN, w("A", 1, 0)], "episodes"),
    "unopened": (["W A 0 unopened", *B], "episodes"),
    "missing-close": ([c("A", 0, 0), w("A", 0, 1), c("B", 0, 0)], "episodes"),
}


def main() -> int:
    bad = 0
    found = hp.whole_trace("\n".join(CLEAN) + "\n", ["A", "B"])
    print(f"hist-count-plant clean findings={len(found)} (want 0) {found[:1]}")
    bad += bool(found)
    for plant, (lines, needle) in PLANTS.items():
        found = hp.whole_trace("\n".join(lines) + "\n", ["A", "B"])
        fired = any(needle in msg for msg in found)
        print(f"hist-count-plant {plant} findings={len(found)} fired={int(fired)} (want 1) first={found[:1]}")
        bad += not fired
    print(f"hist-count-plants bad={bad}")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
