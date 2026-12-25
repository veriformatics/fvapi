#!/usr/bin/env python3
"""Observer gen identity (`.claude/rules/observer.md`): the bpftrace program of an OLD `fresh-observe.py` (≥ 4b3f467:
5-field windows) vs this directory's, per program the native controls run (`fresh-controls.py` groups × none + each
plant both observers know; `map-full` reaches c-a alone, as `qualify` does) + per `c8b-probe.py` program on DRIVER
(group `c8b`). An edit's reach = the groups with a differing program; rc 0 iff it equals `--reach` (default: none).
A program with a HIT window (6 fields) = a group OLD cannot generate ⇒ `NEW` (this observer alone, none + each of its
plants; a generation error fails the run), outside the reach.
From the repo root on vflab: `python3 -I tests/store/model/fresh-genid.py OLD [DRIVER] [--reach G,…]`."""
from __future__ import annotations

import importlib.util
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
Program = tuple[str, str, str, list[tuple[str, str]], list[Any] | None, bool]


def load(name: str, path: Path) -> Any:
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def build(work: Path) -> tuple[str, str, str]:
    """The control binaries `qualify` builds (generate reads their symbols + libc)."""
    exes: list[str] = []
    for src in ("fresh-controls.c", "fresh-windows.c"):
        exe = work / Path(src).stem
        subprocess.run(["cc", "-O0", "-fno-inline", "-fno-builtin", "-pthread", "-o", str(exe), str(HERE / src)],
                       check=True)
        exes.append(str(exe))
    subprocess.run(["lake", "build", "fvapi-store-fresh-controls"], check=True, stdout=subprocess.DEVNULL)
    return exes[0], exes[1], str(Path(".lake/build/bin/fvapi-store-fresh-controls").resolve())


def programs(ctl: Any, cexe: str, wexe: str, lexe: str) -> list[Program]:
    """(group, exe, mode, regions, windows, map-full reaches it) per program `fresh-controls.qualify` runs."""
    def wins(rows: Any) -> list[Any]:
        return [(name, *ctl.WINDOW[name]) for name in rows]

    def regs(rows: Any) -> list[tuple[str, str]]:
        return [(name, ctl.SYMBOL[name]) for name in rows]

    return [("c-a", cexe, "c", regs(ctl.C_A), None, True), ("c-b", cexe, "c", regs(ctl.C_B), None, False),
            ("c-c", cexe, "c", regs(ctl.CONCURRENT), None, False), ("lean", lexe, "lean", regs(ctl.LEAN), None, False),
            ("w-a", wexe, "c", [], wins(ctl.W_A), False), ("w-b", wexe, "c", [], wins(ctl.W_B), False),
            ("w-lean", lexe, "lean", [], wins(ctl.W_LEAN), False),
            ("w-mix", wexe, "c", [(name, ctl.WINDOW[name][0]) for name in ctl.R_MIX], wins(ctl.W_MIX), False),
            ("lean-gmp", lexe, "lean", regs(ctl.LEAN_GMP), None, False),
            ("w-sub", wexe, "c", [], wins(ctl.W_SUB), False),
            ("w-sub-lean", lexe, "lean", [], wins(ctl.W_SUB_LEAN), False),
            ("w-sub-gmp", lexe, "lean", [], wins(ctl.W_SUB_GMP), False),
            ("w-hit", wexe, "c", [], [ctl.window(name, wexe) for name in ctl.W_HIT], False)]


def main(argv: list[str]) -> int:
    reach: set[str] = set()
    if "--reach" in argv:
        i = argv.index("--reach")
        reach = set(argv[i + 1].split(","))
        argv = argv[:i] + argv[i + 2:]
    if len(argv) not in (1, 2):
        print("usage: fresh-genid.py OLD [DRIVER] [--reach G,…]", file=sys.stderr)
        return 2
    old = load("old_observe", Path(argv[0]))
    ctl = load("fresh_controls", HERE / "fresh-controls.py")
    new = ctl.observe
    plants = ["", *(p for p in new.PLANTS if p in old.PLANTS)]
    same = 0
    hit: set[str] = set()
    fresh: set[str] = set()
    with tempfile.TemporaryDirectory() as tmp:
        progs = programs(ctl, *build(Path(tmp)))
        covered = {w[0] for *_, ws, _ in progs for w in ws or []}
        missing = sorted(set(ctl.WINDOW) - covered)
        assert not missing, f"fresh-genid: control windows outside every program: {missing}"
        if len(argv) == 2:
            probe = load("c8b_probe", HERE / "c8b-probe.py")
            names = sorted({tuple(n) for *_, ps in probe.GROUPS.values() for n in ps})
            progs += [("c8b", argv[1], "lean", [], [probe.resolve_window(n) for n in ns], False) for ns in names]
        for group, exe, mode, regions, windows, mapfull in progs:
            if any(len(w) == 6 for w in windows or []):
                for plant in ["", *(p for p in new.PLANTS if p != "map-full")]:
                    probes = new.generate(exe, regions, mode, plant, windows)[1]
                    print(f"NEW {group} plant={plant or 'none'} probes {probes}")
                fresh.add(group)
                continue
            for plant in sorted({p if p != "map-full" or mapfull else "" for p in plants}):
                a = old.generate(exe, regions, mode, plant, windows)
                b = new.generate(exe, regions, mode, plant, windows)
                if a == b:
                    same += 1
                else:
                    hit.add(group)
                    print(f"DIFF {group} plant={plant or 'none'} windows={[w[0] for w in windows or []]} "
                          f"probes {a[1]} vs {b[1]}")
    print(f"genid same={same} diff-groups={sorted(hit)} want={sorted(reach)} new-groups={sorted(fresh)} "
          f"programs={len(progs)}")
    return 0 if hit == reach else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
