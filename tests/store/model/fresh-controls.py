#!/usr/bin/env python3
"""E-A40 C6 observer qualification (vflab: sudo bpftrace, cc, lake; run from the repo root). Builds
`fresh-controls.c` + exe `fvapi-store-fresh-controls`, runs each control group under `fresh-observe.py` and
compares every expected region row (exactly once, overlap 0) + the group's frame findings (`findings`: cross,
overlap) to fixed values. rc 0 iff every group matches with no fail-closed finding; rc 1 = a mismatch (named);
rc 2 = usage. argv: [--plant P], each must turn the run red: comparator (flips one expectation), birth (frees
ignore births), realloc-entry (old block freed at entry), overlap-reset (each exit clears overlap), map-full
(max_map_keys 4, group c-a alone: its firing record = the `Map full` stderr line, not a row mismatch), window-birth
(window frees ignore births), window-restart (a START while open reopens). C8b groups (`--windows`): w-a + w-b =
`fresh-windows.c` (every C row incl. ipeak + every close row exact, in order), w-lean = closed terms first read through
`lean_obj_once_cold` (one term; a nested pair), w-mix = regions + windows in one program, lean-gmp = big-Nat
storage kept vs dropped (recorded rows). SUB groups (5th window field): w-sub = `fresh-windows.c` `wctl_sub` +
`wctl_sub2` (two episodes, a tagged block carried across) + `wctl_subret` (START = a SUB return) (every C + close row
incl. sub/subp/suba/subn exact), w-sub-lean = the w-lean windows with SUB `lean_obj_once_cold` (sub =
live), w-sub-gmp = GMP windows over `fresh_ctl_gmp_{add,sub,fuel}` inside `fresh_ctl_gmp_w` (recorded sizes); one
program loads <= 3 SUB windows. HIT group (6th window field): w-hit = `fresh-windows.c` `wctl_hit` (passes before START
uncounted, two CHECKs), `wctl_hit2` (two episodes: each opening restarts hitn), `wctl_hitthread` (another thread's
passes uncounted), HIT = `wspin+OFF`, OFF = the `wspin_head` label's offset from nm; every C + close row incl. hitn
exact. Plants hit-thread, hit-reset, hit-entry each turn w-hit red."""

from __future__ import annotations

import importlib.util
import subprocess
import sys
import tempfile
from collections.abc import Mapping
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("fresh_observe", HERE / "fresh-observe.py")
assert spec is not None and spec.loader is not None
observe = importlib.util.module_from_spec(spec)
spec.loader.exec_module(observe)

# C rows follow from the observer's stated semantics (never edited); Lean rows are compiler predictions
# (a change needs `.lake/build/ir` evidence). Values = (fresh_ret, fresh_peak, alloc) in requested bytes.
C_A = {"pre_free": (0, 0, 0), "reuse": (65536, 65536, 131072), "inner": (65536, 65536, 65536),
       "outer": (0, 65536, 65536), "recurse": (8192, 8192, 8192), "calloc": (65536, 65536, 65536),
       "large": (0, 1 << 26, 80 << 26)}
C_B = {"realloc_grow": (1048576, 1048576, 1048592), "realloc_shrink": (4096, 1048576, 1052672),
       "realloc_fail": (65536, 65536, 65536), "realloc_pre": (4096, 4096, 4096),
       "realloc_zero": (0, 65536, 65536), "thread": (0, 0, 0)}
LEAN = {"bytes": (65560, 65560, 65560), "map_excl": (0, 0, 0), "map_shared": (24576, 24576, 24576),
        "drop": (0, 24576, 24576)}
# C8b windows. fresh-windows.c rows follow from the stated window semantics (never edited); w-lean = a compiler
# prediction (`.lake/build/ir`: one `lean_obj_once` term per closed term; List.replicate 1000 = 24,000 B kept) + the
# runtime's `lean_mark_persistent` work list inside `lean_obj_once_cold` (recorded: 16,128 B allocated, 12,288 B
# peak, freed); lean-gmp = recorded big-Nat routes. name → ([(k, live, peak, ipeak, alloc) per CHECK], [close
# (checks, live, peak, alloc, restarts) | None = unopened] per episode).
WindowRows = dict[str, tuple[list[tuple[int, int, int, int, int]], list[tuple[int, int, int, int, int] | None]]]
W_A: WindowRows = {"pre": ([(0, 4096, 4096, 4096, 4096), (1, 0, 4096, 4096, 4096)], [(2, 0, 4096, 4096, 0)]),
                   "ret": ([(0, 1024, 1024, 1024, 1024), (1, 1024, 1024, 1024, 1024)], [(2, 0, 1024, 1024, 0)]),
                   "rec": ([(0, 1536, 1536, 1536, 1536)], [(1, 1536, 1536, 1536, 0)]),
                   "reuse": ([(0, 65536, 65536, 65536, 131072)], [(1, 65536, 65536, 131072, 0)]),
                   "iter": ([(0, 1024, 1024, 1024, 1024), (1, 2048, 3072, 3072, 3072), (2, 3072, 5120, 5120, 6144)],
                            [(3, 0, 5120, 6144, 0)])}
W_B: WindowRows = {"realloc": ([(0, 1048576, 1048576, 1048576, 1048576)], [(1, 1048576, 1048576, 1048576, 0)]),
                   "unopened": ([], [None]),
                   "restart": ([(0, 2048, 2048, 2048, 2048)], [(1, 0, 2048, 2048, 1)]),
                   "thread": ([(0, 0, 0, 0, 0)], [(1, 0, 0, 0, 0)])}
W_LEAN: WindowRows = {"closed": ([(0, 24000, 36288, 36288, 40128)], [(1, 24000, 36288, 40128, 0), None]),
                      "nested": ([(0, 24000, 36288, 36288, 40128), (1, 24000, 36288, 24000, 40128)],
                                 [(2, 24000, 36288, 40128, 1), None])}
R_MIX = {"pre": (0, 65536, 69632), "reuse": (65536, 65536, 131072)}
W_MIX: WindowRows = {"pre": W_A["pre"], "reuse": W_A["reuse"]}
# recorded (driver-independent controls exe, Lean 4.35.0 runtime): a 2^96 Nat kept = 40 B; its products
# allocate 296 B (peak 136) on the way
LEAN_GMP: dict[str, tuple[int, int, int] | None] = {"big": (40, 136, 296), "big_drop": (0, 136, 296)}
ONCE = ("lean_obj_once_cold",)
SPIN = "wspin+wspin_head"  # resolved per binary by `window` (a label → its byte offset)
GMP_W = "fresh_ctl_gmp_w"
Spec = tuple[str, str, str, tuple[str, ...]] | tuple[str, str, str, tuple[str, ...], tuple[str, ...]]
WINDOW: dict[str, Spec] = {
    "pre": ("wctl_pre", "call:wmark_start", "call:wmark_check", ()),
    "ret": ("wctl_ret", "ret:wmake", "call:wmark_check", ()),
    "rec": ("wctl_rec", "call:wmark_start", "call:wmark_check", ()),
    "reuse": ("wctl_reuse", "call:wmark_start", "call:wmark_check", ()),
    "iter": ("wctl_iter", "call:wmark_start", "call:wmark_check", ()),
    "realloc": ("wctl_realloc", "call:wmark_start", "call:wmark_check", ()),
    "unopened": ("wctl_unopened", "call:wmark_start", "call:wmark_check", ()),
    "restart": ("wctl_restart", "call:wmark_start", "call:wmark_check", ()),
    "thread": ("wctl_thread", "call:wmark_start", "call:wmark_check", ()),
    "closed": ("fresh_ctl_closed", "call:lean_obj_once_cold", "ret:lean_obj_once_cold", ()),
    "nested": ("fresh_ctl_nested", "call:lean_obj_once_cold", "ret:lean_obj_once_cold", ()),
    "sub": ("wctl_sub", "call:wmark_start", "call:wmark_check", ("wsub_alloc", "wsub_outer")),
    "sub2": ("wctl_sub2", "call:wmark_start", "call:wmark_check", ("wsub_alloc",)),
    "subret": ("wctl_subret", "ret:wsub_outer", "call:wmark_check", ("wsub_alloc", "wsub_outer")),
    "closed_sub": ("fresh_ctl_closed", "call:lean_obj_once_cold", "ret:lean_obj_once_cold", ONCE),
    "nested_sub": ("fresh_ctl_nested", "call:lean_obj_once_cold", "ret:lean_obj_once_cold", ONCE),
    "gmp_add": (GMP_W, "call:fresh_ctl_gmp_add", "ret:fresh_ctl_gmp_add",
                ("lean_nat_big_add", "lean_big_usize_to_nat")),
    "gmp_sub": (GMP_W, "call:fresh_ctl_gmp_sub", "ret:fresh_ctl_gmp_sub", ("lean_nat_big_sub",)),
    "gmp_fuel": (GMP_W, "call:fresh_ctl_gmp_fuel", "ret:fresh_ctl_gmp_fuel", ("lean_nat_big_sub",)),
    "hit": ("wctl_hit", "call:wmark_start", "call:wmark_check", (), (SPIN,)),
    "hit2": ("wctl_hit2", "call:wmark_start", "call:wmark_check", (), (SPIN,)),
    "hitthread": ("wctl_hitthread", "call:wmark_start", "call:wmark_check", (), (SPIN,))}
# SUB rows: name → ([(k, live, peak, ipeak, alloc, sub, subp, suba, subn) per CHECK], [close (checks, live, peak, alloc,
# restarts, sub, subp, suba, subn) | None = unopened] per episode); None = not yet recorded (printed, not graded).
SubRows = dict[str, tuple[list[tuple[int, ...]], list[tuple[int, ...] | None]] | None]
W_SUB: SubRows = {"sub": ([(0, 3800, 3800, 3800, 3800, 2800, 2800, 2800, 3),
                           (1, 3800, 3800, 3800, 5800, 800, 2800, 2800, 3)],
                          [(2, 3800, 3800, 5800, 0, 800, 2800, 2800, 3)]),
                  # episode 1 frees episode 0's tagged 4,000 (born before its START): live + sub untouched
                  "sub2": ([(0, 4000, 4000, 4000, 4000, 4000, 4000, 4000, 1),
                            (0, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1)],
                           [(1, 4000, 4000, 4000, 0, 4000, 4000, 4000, 1),
                            (1, 1000, 1000, 1000, 0, 1000, 1000, 1000, 1)]),
                  # opens at wsub_outer's return: 900 tagged + 100 untagged, dsub 0
                  "subret": ([(0, 1000, 1000, 1000, 1000, 900, 900, 900, 1)],
                             [(1, 1000, 1000, 1000, 0, 900, 900, 900, 1)])}
W_SUB_LEAN: SubRows = {
    "closed_sub": ([(0, 24000, 36288, 36288, 40128, 24000, 36288, 40128, 1)],
                   [(1, 24000, 36288, 40128, 0, 24000, 36288, 40128, 1), None]),
    "nested_sub": ([(0, 24000, 36288, 36288, 40128, 24000, 36288, 40128, 2),
                    (1, 24000, 36288, 24000, 40128, 24000, 36288, 40128, 2)],
                   [(2, 24000, 36288, 40128, 1, 24000, 36288, 40128, 2), None])}
# one program loads <= 3 SUB windows (4 → E2BIG at load, lean + c modes) ⇒ the GMP windows are their own group.
# Predicted: subn (helper calls 2 / 1 / 8), live = sub (every birth inside a helper), fuel live 0. RECORDED (Lean
# 4.35.0 runtime + GMP): sizes — a 1-limb total kept 32 B; one 2^513 fuel kept 96 B, 352 B allocated per step (peak
# 264), the old fuel beside it ⇒ subp 360.
W_SUB_GMP: SubRows = {
    "gmp_add": ([(0, 32, 104, 104, 192, 32, 104, 192, 2)], [(1, 32, 104, 192, 0, 32, 104, 192, 2), None, None]),
    "gmp_sub": ([(0, 96, 264, 264, 352, 96, 264, 352, 1)], [None, (1, 96, 264, 352, 0, 96, 264, 352, 1), None]),
    "gmp_fuel": ([(0, 0, 360, 360, 2816, 0, 360, 2816, 8)], [None, None, (1, 0, 360, 2816, 0, 0, 360, 2816, 8)])}
# HIT rows (stated semantics, no allocation inside): name → ([(k, live, peak, ipeak, alloc, hitn) per CHECK], [close
# (checks, live, peak, alloc, restarts, hitn) | None] per episode).
HitRows = dict[str, tuple[list[tuple[int, ...]], list[tuple[int, ...] | None]]]
W_HIT: HitRows = {"hit": ([(0, 0, 0, 0, 0, 5), (1, 0, 0, 0, 0, 12)], [(2, 0, 0, 0, 0, 12)]),
                  "hit2": ([(0, 0, 0, 0, 0, 4), (0, 0, 0, 0, 0, 2)], [(1, 0, 0, 0, 0, 4), (1, 0, 0, 0, 0, 2)]),
                  "hitthread": ([(0, 0, 0, 0, 0, 1)], [(1, 0, 0, 0, 0, 1)])}
# Two concurrent instances ⇒ both rows void (global counters), graded by findings alone.
CONCURRENT: dict[str, tuple[int, int, int] | None] = {"concurrent": None}
FINDINGS = {"c-a": [], "c-b": ["cross=1"], "c-c": ["overlap R concurrent#0=1", "overlap R concurrent#1=1"],
            "lean": [], "w-a": [], "w-b": ["x C thread#0.0=1", "x W thread#0=1"], "w-lean": [], "w-mix": [],
            "lean-gmp": [], "w-sub": [], "w-sub-lean": [], "w-sub-gmp": [], "w-hit": []}
PLANTS = ("comparator", *observe.PLANTS)
SYMBOL = {"pre_free": "ctl_pre_free", "reuse": "ctl_reuse", "inner": "ctl_inner", "outer": "ctl_outer",
          "recurse": "ctl_recurse", "calloc": "ctl_calloc", "large": "ctl_large", "realloc_grow": "ctl_realloc_grow",
          "realloc_shrink": "ctl_realloc_shrink", "realloc_fail": "ctl_realloc_fail",
          "realloc_pre": "ctl_realloc_pre", "realloc_zero": "ctl_realloc_zero", "thread": "ctl_thread",
          "concurrent": "ctl_concurrent", "bytes": "fresh_ctl_bytes", "map_excl": "fresh_ctl_map_excl",
          "map_shared": "fresh_ctl_map_shared", "drop": "fresh_ctl_drop", "big": "fresh_ctl_big",
          "big_drop": "fresh_ctl_big_drop"}


def label_offset(exe: str, func: str, label: str) -> int:
    """LABEL's byte offset inside FUNC (nm -S: FUNC's start + size bound it)."""
    found: dict[str, tuple[int, int]] = {}
    for line in subprocess.run(["nm", "-S", exe], capture_output=True, text=True, check=True).stdout.splitlines():
        parts = line.split()
        if parts and parts[-1] in (func, label):
            found[parts[-1]] = (int(parts[0], 16), int(parts[1], 16) if len(parts) == 4 else 0)
    (start, size), (at, _) = found[func], found[label]
    if not start < at < start + size:
        raise SystemExit(f"fresh-controls: {label} outside {func}")
    return at - start


def window(name: str, exe: str) -> Any:
    """(name, *WINDOW[name]) with each HIT point `SYM+LABEL` resolved to `SYM+0x…` on EXE."""
    spec = WINDOW[name]
    if len(spec) == 4:
        return (name, *spec)
    parent, start, check, subs, hits = spec
    points = tuple(f"{f}+{hex(label_offset(exe, f, lbl))}" for f, _, lbl in (h.partition("+") for h in hits))
    return (name, parent, start, check, subs, points)


def grade(group: str, text: str, problems: list[str], expected: Mapping[str, tuple[int, int, int] | None],
          want: list[str]) -> list[str]:
    bad = [f"{group}: {p}" for p in problems]
    found, _ = observe.rows(text)
    for name, values in expected.items():
        if values is None:
            continue
        hits = [r for r in found if r[0] == name]
        if len(hits) != 1:
            bad.append(f"{group}: {name} rows={len(hits)} (want exactly 1)")
            continue
        got = hits[0][2:5]
        if got != values or hits[0][5] != 0:
            bad.append(f"{group}: {name} got {got} overlap={hits[0][5]} want {values} overlap=0")
    got_findings = sorted(observe.findings(text))
    if got_findings != sorted(want):
        bad.append(f"{group}: findings {got_findings} want {sorted(want)}")
    return bad


def grade_windows(group: str, text: str, problems: list[str], expected: WindowRows, want: list[str]) -> list[str]:
    bad = [f"{group}: {p}" for p in problems]
    checks, closes = observe.wrows(text)
    for name, (want_checks, want_closes) in expected.items():
        got_checks = [c[2:7] for c in checks if c[0] == name]
        if got_checks != want_checks:
            bad.append(f"{group}: {name} checks {got_checks} want {want_checks}")
        got_closes = [None if w[2] is None else w[2:7] for w in closes if w[0] == name]
        if got_closes != want_closes:
            bad.append(f"{group}: {name} closes {got_closes} want {want_closes}")
    got_findings = sorted(observe.findings(text))
    if got_findings != sorted(want):
        bad.append(f"{group}: findings {got_findings} want {sorted(want)}")
    return bad


def grade_sub(group: str, text: str, problems: list[str], expected: SubRows, want: list[str]) -> list[str]:
    bad = [f"{group}: {p}" for p in problems]
    checks, closes = observe.wrows(text)
    for name, rows in expected.items():
        got_checks = [(*c[2:7], *c[8:12]) for c in checks if c[0] == name]
        got_closes = [None if w[2] is None else (*w[2:7], *w[9:13]) for w in closes if w[0] == name]
        if rows is None:
            print(f"fresh-controls: RECORD {group} {name} checks={got_checks} closes={got_closes}")
            continue
        if got_checks != rows[0]:
            bad.append(f"{group}: {name} checks {got_checks} want {rows[0]}")
        if got_closes != rows[1]:
            bad.append(f"{group}: {name} closes {got_closes} want {rows[1]}")
    got_findings = sorted(observe.findings(text))
    if got_findings != sorted(want):
        bad.append(f"{group}: findings {got_findings} want {sorted(want)}")
    return bad


def grade_hit(group: str, text: str, problems: list[str], expected: HitRows, want: list[str]) -> list[str]:
    bad = [f"{group}: {p}" for p in problems]
    checks, closes = observe.wrows(text)
    for name, (want_checks, want_closes) in expected.items():
        got_checks = [(c.k, c.live, c.peak, c.ipeak, c.alloc, c.hitn) for c in checks if c.name == name]
        got_closes = [None if w.checks is None else (w.checks, w.live, w.peak, w.alloc, w.restarts, w.hitn)
                      for w in closes if w.name == name]
        if got_checks != want_checks:
            bad.append(f"{group}: {name} checks {got_checks} want {want_checks}")
        if got_closes != want_closes:
            bad.append(f"{group}: {name} closes {got_closes} want {want_closes}")
    got_findings = sorted(observe.findings(text))
    if got_findings != sorted(want):
        bad.append(f"{group}: findings {got_findings} want {sorted(want)}")
    return bad


def qualify(work: Path, plant: str) -> list[str]:
    c_a, c_b = dict(C_A), dict(C_B)
    if plant == "comparator":
        c_a["reuse"] = (65536, 65536, 131073)
    cexe = work / "fresh-controls"
    subprocess.run(["cc", "-O0", "-fno-inline", "-fno-builtin", "-pthread", "-o", str(cexe),
                    str(HERE / "fresh-controls.c")], check=True)
    subprocess.run(["lake", "build", "fvapi-store-fresh-controls"], check=True, stdout=subprocess.DEVNULL)
    lexe = str(Path(".lake/build/bin/fvapi-store-fresh-controls").resolve())
    bad: list[str] = []
    for group, exe, mode, expected in (("c-a", str(cexe), "c", c_a), ("c-b", str(cexe), "c", c_b),
                                       ("c-c", str(cexe), "c", CONCURRENT), ("lean", lexe, "lean", LEAN)):
        gen_plant = plant if plant in observe.PLANTS and (plant != "map-full" or group == "c-a") else ""
        regions = [(name, SYMBOL[name]) for name in expected]
        text, problems = observe.run(exe, regions, str(work / f"{group}.out"), [exe], mode, gen_plant)
        print(f"fresh-controls: group {group}")
        print(text, end="")
        bad += grade(group, text, problems, expected, FINDINGS[group])
    wexe = work / "fresh-windows"
    subprocess.run(["cc", "-O0", "-fno-inline", "-fno-builtin", "-pthread", "-o", str(wexe),
                    str(HERE / "fresh-windows.c")], check=True)
    gen_plant = plant if plant in observe.PLANTS and plant != "map-full" else ""
    for group, exe, mode, wanted in (("w-a", str(wexe), "c", W_A), ("w-b", str(wexe), "c", W_B),
                                     ("w-lean", lexe, "lean", W_LEAN)):
        windows = [(name, *WINDOW[name]) for name in wanted]
        text, problems = observe.run(exe, [], str(work / f"{group}.out"), [exe], mode, gen_plant, windows)
        print(f"fresh-controls: group {group}")
        print(text, end="")
        bad += grade_windows(group, text, problems, wanted, FINDINGS[group])
    # regions + windows in one program: the shared allocation/free handlers carry both
    regions = [(name, WINDOW[name][0]) for name in R_MIX]
    windows = [(name, *WINDOW[name]) for name in W_MIX]
    text, problems = observe.run(str(wexe), regions, str(work / "w-mix.out"), [str(wexe)], "c", gen_plant, windows)
    print("fresh-controls: group w-mix")
    print(text, end="")
    bad += grade("w-mix", text, problems, R_MIX, FINDINGS["w-mix"])
    bad += grade_windows("w-mix", text, [], W_MIX, FINDINGS["w-mix"])
    regions = [(name, SYMBOL[name]) for name in LEAN_GMP]
    text, problems = observe.run(lexe, regions, str(work / "lean-gmp.out"), [lexe], "lean", gen_plant)
    print("fresh-controls: group lean-gmp")
    print(text, end="")
    bad += grade("lean-gmp", text, problems, LEAN_GMP, FINDINGS["lean-gmp"])
    for group, exe, mode, subs in (("w-sub", str(wexe), "c", W_SUB), ("w-sub-lean", lexe, "lean", W_SUB_LEAN),
                                   ("w-sub-gmp", lexe, "lean", W_SUB_GMP)):
        windows = [(name, *WINDOW[name]) for name in subs]
        text, problems = observe.run(exe, [], str(work / f"{group}.out"), [exe], mode, gen_plant, windows)
        print(f"fresh-controls: group {group}")
        print(text, end="")
        bad += grade_sub(group, text, problems, subs, FINDINGS[group])
    windows = [window(name, str(wexe)) for name in W_HIT]
    text, problems = observe.run(str(wexe), [], str(work / "w-hit.out"), [str(wexe)], "c", gen_plant, windows)
    print("fresh-controls: group w-hit")
    print(text, end="")
    bad += grade_hit("w-hit", text, problems, W_HIT, FINDINGS["w-hit"])
    return bad


def main(argv: list[str]) -> int:
    plant = argv[1] if len(argv) == 2 and argv[0] == "--plant" else ""
    if argv and plant not in PLANTS:
        print(__doc__, file=sys.stderr)
        return 2
    with tempfile.TemporaryDirectory(prefix="fresh-controls.") as work:
        bad = qualify(Path(work), plant)
    for line in bad:
        print(f"fresh-controls: MISMATCH {line}")
    print(f"fresh-controls: plant={plant or 'none'} mismatches={len(bad)} rc={1 if bad else 0}")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
