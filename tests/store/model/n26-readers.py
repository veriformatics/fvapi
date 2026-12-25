#!/usr/bin/env python3
"""SW-N26s c2b observable: the observation section readers' live storage against history length (vflab: sudo
bpftrace through fresh-observe.py; run from the repo root; design .scratch/u4/w3/n26/n26c2b-observable.md).
PROBE = `fvapi-store-n26-reader-probe` (tests/store/model/N26ReaderProbe.lean) or a frozen build of it: per N one
fresh process per group of <= 10 sections (the observer's region cap); each section = one region (its page rows
through `ObserveRows.sectionRows` + the count pass's widths), called twice (cold, then warm), its rows kept by the
caller past the region; the warm call's (live at return, peak, alloc) is graded per section.
Modes:
  sweep PROBE N1,N2,... SHAPE TARGET K SECTIONS --expect flat|grow [--grow S1,...] [--matched] [--repeat]
    SHAPE a | b (probe docstring); TARGET oldest | long+1 | middle | middle+1 | middle+2 | newest | other | end;
    K = the requested rows; SECTIONS = a comma list of section names, or all; N = a strictly increasing grid of
    >= 2 positive sizes; --grow = sections expected to grow (the rest: --expect). Grade = live storage, the
    contract's quantity, against the slice's own printed width w (the count pass's width sum = the probe's last
    result field): flat = identical row marks (each row's shape without absolute ordinals: a mismatch = an
    unmatched slice, INCOMPLETE) + identical live at return across N + each step's peak growth within [0, SLOPE *
    the step's w growth] (FLAT = identical peaks, FLAT-W = width-bounded growth); grow = peak strictly increasing,
    past that allowance at some step. --matched = a cell whose widths must not change across N (else INCOMPLETE):
    its allowance is 0, so flat = exact. alloc (cumulative requested bytes) is printed with alloc-flat yes|no: a
    bounded-live scan may allocate per visit, so alloc growth alone is no verdict. --repeat runs every cell twice in
    fresh processes; the two must give identical triples + probe lines. The first line states the cell; each group
    prints its marks' digests (`n26-rd-markd:`; the mark lines are cut at 2,000 characters).
  regrade LOG... [--expect flat|grow] [--grow S1,...|-] [--matched] [--sections S1,...|all --sizes N1,...] — this
    grade over sweep logs: the cell = the log's first line, else --sections + --sizes (logs without one); every
    (section, N) of the cell must be in the log and nothing else; marks = the digests, else the uncut mark lines,
    else the run's own verdict when it graded the section flat; the expectation = the log's unless overridden.
  red LOGDIR — the red arm of record (probe fe794c1a; logs = its archives): every registered cell regraded
    against its prediction (sus + rest x shapes a + b x K 1, 16, 1,024 x the six slice TARGETS, all x other + end,
    repeat sus + rest, matched C a + b): K 1 newest flat, K 1 oldest flat with dpb grow, the other sus cells grow;
    rest + all flat; C = dpb + data grow, the other 13 exact. LOGDIR = the red archive's logs
    (`~/gate/fvapi-n26rd-red-logs-fe794c1a.tgz`) + C-red-a.log and C-red-b.log from the C archive
    (`~/gate/fvapi-n26rd-C-red-logs-fe794c1a.tgz`) copied beside them. A missing log fails (MISSING).
  plants LOGDIR — the planted regrade inputs (fail-closed witnesses) from the red arm's logs at N = 1,000:
    sus-a-16-middle's summary line alone, its N row + measurement lines removed, rest-a-16-middle's first mark line
    of that N with one inode mark altered; each must fail its cell's regrade (rc 0 = all three fired + realized).
  grid PROBE — the green grid of record: controls at N 10^2..10^5, then shapes a + b x every TARGET x (K 1 + 16 at
    N 10^2..10^5, K 1,024 at N 10^4 + 10^5), all 15 sections --expect flat, then the matched cells (shapes a + b,
    middle, K 1,024, N 30,004 + 90,004, --matched), then the repeat sentinel (b middle K 16, N 10^2 + 10^3,
    --repeat); rc 0 = every run passed.
  controls PROBE N1,N2,... — the instrument on this binary: copy (a held history copy) peak strictly increasing,
    churn (a transient per entry) live + peak identical with alloc strictly increasing, none identical triples.
Problems (each fails the run): an observer finding; a region without exactly 2 calls; a call returning != min(K,
total - p) rows; a section whose rows do not build the frozen window's items (+ the frozen parts for data; the probe's
`n26-rd-ident:`, computed outside the regions); a missing `n26-rd-mark:` entry or `n26-rd-done kept=0` line.
rc 0 = pass, 1 = a failed expectation, a problem or an incomplete cell, 2 = usage."""

from __future__ import annotations

import ast
import hashlib
import importlib.util
import re
import sys
import tempfile
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent


def _load(name: str, file: str) -> Any:
    spec = importlib.util.spec_from_file_location(name, HERE / file)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


observe = _load("fresh_observe", "fresh-observe.py")

CAP = 10
TARGETS = ("oldest", "long+1", "middle", "middle+1", "middle+2", "newest", "other", "end")
SECTIONS = {"model": "model", "counts": "counts", "events": "events", "inodes": "inodes",
            "bindings": "bindings", "file_windows": "fwin", "file_pending": "fpend",
            "directory_windows": "dwin", "directory_stable": "dstab", "directory_pending": "dpend",
            "directory_pending_bindings": "dpb", "files": "files", "data": "data",
            "acknowledgments": "acks", "accepted": "accepted"}
CONTROLS = {"copy": "n26_ctl_copy", "churn": "n26_ctl_churn", "none": "n26_ctl_none"}
# Json.Size.intSize n = (Nat.toDigits 10 n).length: one 24 B list cell per printed digit, live until measured =
# an item temporary the contract charges (v2.3 Readers) ⇒ a slice whose ordinals gain a digit may gain 24 B of peak.
SLOPE = 24
Triple = tuple[int, int, int]


def sha(path: str | Path) -> str:
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def grid(text: str) -> list[int] | None:
    try:
        sizes = [int(x) for x in text.split(",")]
    except ValueError:
        return None
    ok = len(sizes) >= 2 and sizes[0] > 0 and all(a < b for a, b in zip(sizes, sizes[1:], strict=False))
    return sizes if ok else None


def probe_lines(text: str, prefix: str) -> list[str]:
    return [line for line in text.splitlines() if line.startswith(prefix)]


def fields(line: str, skip: int) -> dict[str, str]:
    """`name:rest` fields after the first `skip` words of a probe line, split at the first colon."""
    out: dict[str, str] = {}
    for f in line.split()[skip:]:
        name, _, rest = f.partition(":")
        out[name] = rest
    return out


def observed(exe: str, regions: list[tuple[str, str]], argv: list[str]) -> tuple[str, list[Any], list[str]]:
    """One run under the observer: (the child's report text, the observer's region rows, problems). The observer
    keeps its own trace alone, so the child writes its report lines to a file named by its last argument."""
    with tempfile.TemporaryDirectory(prefix="n26-rd.") as work:
        out, report = str(Path(work) / "r.out"), Path(work) / "child.report"
        text, problems = observe.run(exe, regions, out, [exe, *argv, str(report)])
        child = report.read_text() if report.exists() else ""
    found, _ = observe.rows(text)
    problems = list(problems) + list(observe.findings(text))
    if probe_lines(child, "n26-rd-done") != ["n26-rd-done kept=0"]:
        problems.append(f"no completed child report (done lines {probe_lines(child, 'n26-rd-done')})")
    return child, found, problems


def run_group(exe: str, n: int, shape: str, target: str, k: int, group: list[str]
              ) -> tuple[dict[str, list[Triple]], dict[str, str], dict[str, int | None], list[str], list[str]]:
    regions = [(SECTIONS[s], f"n26_rd_{SECTIONS[s]}") for s in group]
    text, found, problems = observed(exe, regions, [str(n), shape, target, str(k), ",".join(group)])
    calls: dict[str, list[Triple]] = {s: [(r[2], r[3], r[4]) for r in found if r[0] == SECTIONS[s]]
                                      for s in group}
    main = probe_lines(text, "n26-rd: ")
    ident = probe_lines(text, "n26-rd-ident: ")
    mark = probe_lines(text, "n26-rd-mark: ")
    if len(main) != 1 or len(ident) != 1 or len(mark) != 1:
        problems.append(f"probe lines: {len(main)} n26-rd, {len(ident)} ident, {len(mark)} mark (want 1 each)")
    results = [f.split(":") for f in main[0].split()[5:]] if len(main) == 1 else []
    verdicts = fields(ident[0], 1) if len(ident) == 1 else {}
    marks = fields(mark[0], 1) if len(mark) == 1 else {}
    widths: dict[str, int | None] = {s: None for s in group}
    for s in group:
        if len(calls[s]) != 2:
            problems.append(f"region {s}: {len(calls[s])} calls, want 2 (cold + warm)")
        if verdicts.get(s) != "ok":
            problems.append(f"{s}: rows != the frozen window ({verdicts.get(s)})")
        if s not in marks:
            problems.append(f"{s}: no row marks")
        mine = [r for r in results if r[0] == s]
        if len(mine) != 2 or any(len(r) != 6 or not all(x.isdigit() for x in r[1:]) for r in mine):
            problems.append(f"{s}: probe results {mine}")
            continue
        for r in mine:
            total, p, got = int(r[2]), int(r[3]), int(r[4])
            if got != min(k, max(total - p, 0)):
                problems.append(f"{s} pass {r[1]}: {got} rows, want min({k}, {total} - {p})")
            if r[1] == "1":
                widths[s] = int(r[5])
    return calls, marks, widths, problems, main + ident + mark


def digest(mark: str | None) -> str:
    return "none" if mark is None else hashlib.sha256(mark.encode()).hexdigest()[:16]


def grade(head: str, sizes: list[int], series: list[Triple | None], widths: list[int | None],
          marks: list[str | None], expect: str, matched: bool) -> int:
    """One section's warm series → its lines; returns its failed expectations (0 | 1)."""
    vals = [x for x in series if x is not None]
    ws = [w for w in widths if w is not None]
    known = len(vals) == len(series) and len(ws) == len(widths)
    alloc_flat = known and len({x[2] for x in vals}) == 1
    print(f"{head} warm (live,peak,alloc) by N={sizes}: {series} widths={widths} "
          f"alloc-flat={'yes' if alloc_flat else 'no'}")
    steps = [(b[1] - a[1], wb - wa) for a, b, wa, wb in zip(vals, vals[1:], ws, ws[1:], strict=False)]
    within = known and all(0 <= dp <= SLOPE * dw for dp, dw in steps)
    if matched and (not known or any(dw != 0 for _, dw in steps)):
        verdict = "INCOMPLETE: widths differ across N (an unmatched cell)"
    elif expect == "flat":
        if None in marks or len(set(marks)) != 1:
            verdict = "INCOMPLETE: row marks differ across N"
        elif not within or len({x[0] for x in vals}) != 1:
            verdict = "NOT-FLAT"
        else:
            verdict = "FLAT" if all(dp == 0 for dp, _ in steps) else "FLAT-W"
    else:
        verdict = "GROW" if known and all(dp > 0 for dp, _ in steps) and not within else "NOT-GROWING"
    print(f"{head} {verdict}")
    return 0 if verdict in ("FLAT", "FLAT-W", "GROW") else 1


def sweep(exe: str, sizes: list[int], shape: str, target: str, k: int, names: list[str], expect: str,
          grow: set[str], repeat: bool, matched: bool) -> int:
    print(f"n26-rd sweep shape={shape} target={target} k={k} sizes={','.join(map(str, sizes))} "
          f"sections={','.join(names)} expect={expect} grow={','.join(sorted(grow)) or '-'} "
          f"matched={'yes' if matched else 'no'}")
    table: dict[str, list[Triple | None]] = {s: [] for s in names}
    widths: dict[str, list[int | None]] = {s: [] for s in names}
    marks: dict[str, list[str | None]] = {s: [] for s in names}
    bad = 0
    for n in sizes:
        for i in range(0, len(names), CAP):
            group = names[i:i + CAP]
            calls, mk, ws, problems, lines = run_group(exe, n, shape, target, k, group)
            if repeat:
                calls2, _, _, problems2, lines2 = run_group(exe, n, shape, target, k, group)
                problems += [f"repeat: {p}" for p in problems2]
                if calls2 != calls or lines2 != lines:
                    problems.append(f"repeat differs: {calls} vs {calls2}")
            for line in lines:
                print(line[:2000])
            print(f"n26-rd-markd: n={n} " + " ".join(f"{s}:{digest(mk.get(s))}" for s in group))
            for s in group:
                print(f"n26-rd N={n} {shape} {target} k={k} {s} cold,warm (live,peak,alloc)={calls[s]}")
                table[s].append(calls[s][1] if len(calls[s]) == 2 else None)
                widths[s].append(ws[s])
                marks[s].append(mk.get(s))
            for p in problems:
                print(f"n26-rd N={n} PROBLEM {p}")
            bad += len(problems)
    for s in names:
        bad += grade(f"n26-rd {shape} {target} k={k} {s}", sizes, table[s], widths[s], marks[s],
                     "grow" if s in grow else expect, matched)
    print(f"n26-rd {shape} {target} k={k} expect={expect} bad={bad}")
    return 1 if bad else 0


WARM = re.compile(r"n26-rd N=(\d+) \S+ \S+ k=\d+ (\w+) cold,warm \(live,peak,alloc\)=(.*)")


def regrade(paths: list[str], expect_arg: str, grow_arg: set[str] | None, sections_arg: list[str] | None,
            sizes_arg: list[int] | None, matched_arg: bool) -> int:
    """Sweep logs → the grade above. The cell = the log's `n26-rd sweep` header, else the caller's --sections +
    --sizes (logs without one); every (section, N) of the cell must be in the log, an extra one fails."""
    bad = 0
    for path in paths:
        name = Path(path).name
        lines = Path(path).read_text().splitlines()
        heads = [dict(f.split("=", 1) for f in x.split()[2:]) for x in lines if x.startswith("n26-rd sweep ")]
        end = [x.split() for x in lines if x.startswith("n26-rd ") and " expect=" in x and " bad=" in x]
        if len(end) != 1 or len(end[0]) != 6 or len(heads) > 1:
            print(f"n26-rd regrade {name}: no single summary line (an incomplete sweep)")
            bad += 1
            continue
        _, shape, target, k, logged, _ = end[0]
        head = heads[0] if heads else {}
        sections = head["sections"].split(",") if head else sections_arg
        sizes = [int(x) for x in head["sizes"].split(",")] if head else sizes_arg
        if (not sections or not sizes or (sections_arg is not None and sections_arg != sections)
                or (sizes_arg is not None and sizes_arg != sizes)):
            print(f"n26-rd regrade {name}: the cell is unknown (no header: --sections + --sizes) or disagrees")
            bad += 1
            continue
        logged_grow = {g for g in head.get("grow", "-").split(",") if g != "-"}
        expect = expect_arg or logged.removeprefix("expect=")
        grow = logged_grow if grow_arg is None else grow_arg
        matched = matched_arg or head.get("matched") == "yes"
        n = 0
        warm: dict[str, dict[int, Triple | None]] = {}
        width: dict[str, dict[int, int]] = {}
        mark: dict[str, dict[int, str]] = {}
        for line in lines:
            if line.startswith("n26-rd: "):
                n = int(line.split()[1].removeprefix("n="))
                for r in (f.split(":") for f in line.split()[5:]):
                    if len(r) == 6 and r[1] == "1" and r[5].isdigit():
                        width.setdefault(r[0], {})[n] = int(r[5])
            elif line.startswith("n26-rd-markd: "):
                at = int(line.split()[1].removeprefix("n="))
                for s, d in fields(line, 2).items():
                    mark.setdefault(s, {})[at] = d
            elif line.startswith("n26-rd-mark: ") and len(line) < 2000:
                for s, m in fields(line, 1).items():
                    mark.setdefault(s, {}).setdefault(n, digest(m))
            elif m := WARM.fullmatch(line):
                calls = ast.literal_eval(m.group(3))
                c = calls[1] if len(calls) == 2 else None
                warm.setdefault(m.group(2), {})[int(m.group(1))] = (int(c[0]), int(c[1]), int(c[2])) if c else None
        problems = sum(" PROBLEM " in x for x in lines)
        incomplete = {x.split()[4] for x in lines if x.startswith("n26-rd ") and " INCOMPLETE" in x}
        extra = sorted(set(warm) - set(sections)) + [str(x) for x in sorted({x for d in warm.values() for x in d}
                                                                             - set(sizes))]
        mine = problems + len(extra)
        if extra:
            print(f"n26-rd regrade {name}: outside the cell: {extra}")
        for s in sections:
            ms: list[str | None] = [mark.get(s, {}).get(x) for x in sizes]
            if None in ms and logged == "expect=flat" and s not in logged_grow and s not in incomplete:
                ms = ["in-run"] * len(sizes)
            mine += grade(f"n26-rd {shape} {target} {k} {s}", sizes, [warm.get(s, {}).get(x) for x in sizes],
                          [width.get(s, {}).get(x) for x in sizes], ms, "grow" if s in grow else expect, matched)
        print(f"n26-rd regrade {name} {shape} {target} {k} expect={expect} grow={','.join(sorted(grow)) or '-'} "
              f"problems={problems} bad={mine}")
        bad += mine
    print(f"n26-rd regrade logs={len(paths)} bad={bad}")
    return 1 if bad else 0


# The red arm of record (probe fe794c1a; predictions = design v3): every registered cell by name, the cell lists in
# the order its logs were run with (the 13-section list differs from SECTIONS' order).
SUS = ["directory_pending_bindings", "data"]
REST = ["model", "counts", "events", "inodes", "bindings", "file_windows", "file_pending", "directory_windows",
        "directory_stable", "directory_pending", "files", "acknowledgments", "accepted"]


def red(logdir: str) -> int:
    """Red-arm logs (one directory) → every registered cell regraded against its prediction; a missing log fails."""
    root = Path(logdir)
    results: list[int] = []

    def cell(name: str, sections: list[str] | None, sizes: list[int] | None, expect: str, grow: set[str] | None,
             matched: bool = False) -> None:
        path = root / name
        if not path.is_file():
            print(f"n26-rd red MISSING {name}")
            results.append(1)
            return
        results.append(regrade([str(path)], expect, grow, sections, sizes, matched))

    for shape in ("a", "b"):
        for k, sizes in GRID:
            for target in TARGETS[:6]:
                if k == 1 and target == "newest":
                    expect, grow = "flat", None
                elif k == 1 and target == "oldest":
                    expect, grow = "flat", {"directory_pending_bindings"}
                else:
                    expect, grow = "grow", None
                cell(f"sus-{shape}-{k}-{target}.log", SUS, sizes, expect, grow)
                cell(f"rest-{shape}-{k}-{target}.log", REST, sizes, "flat", None)
            for target in TARGETS[6:]:
                cell(f"all-{shape}-{k}-{target}.log", list(SECTIONS), sizes, "flat", None)
    cell("repeat-sus.log", SUS, [100, 1000], "grow", None)
    cell("repeat-rest.log", REST, [100, 1000], "flat", None)
    for shape in ("a", "b"):
        cell(f"C-red-{shape}.log", None, None, "flat", set(SUS), True)
    bad = sum(results)
    print(f"n26-rd red cells={len(results)} bad={bad}")
    return 1 if bad else 0


def plants(logdir: str) -> int:
    """The planted regrade inputs: each built from a red-arm cell's log + regraded against that cell (red's
    sus / rest a 16 middle); a plant fires = rc 1 on an input that differs from its source."""
    root = Path(logdir)
    sizes = dict(GRID)[16]
    sus = (root / "sus-a-16-middle.log").read_text().splitlines(keepends=True)
    rest = (root / "rest-a-16-middle.log").read_text().splitlines(keepends=True)
    start = next(i for i, x in enumerate(rest) if x.startswith("n26-rd: n=1000 "))
    mark = next(i for i in range(start, len(rest)) if rest[i].startswith("n26-rd-mark: "))
    altered = rest.copy()
    altered[mark] = rest[mark].replace(" inodes:i,i ", " inodes:i,X ", 1)
    removed = [x for x in sus if not x.startswith(("n26-rd: n=1000 ", "n26-rd N=1000 "))]
    cases = {"summary-only": (sus[-1:], sus, SUS, "grow"), "n-removed": (removed, sus, SUS, "grow"),
             "altered-mark": (altered, rest, REST, "flat")}
    fired = 0
    with tempfile.TemporaryDirectory() as tmp:
        for name, (text, source, sections, expect) in cases.items():
            path = Path(tmp) / f"{name}.log"
            path.write_text("".join(text))
            rc = regrade([str(path)], expect, None, sections, sizes, False)
            ok = rc == 1 and text != source
            fired += ok
            print(f"n26-rd plants {name} rc={rc} {'fired' if ok else 'NOT FIRED'}")
    print(f"n26-rd plants fired={fired}/{len(cases)}")
    return 0 if fired == len(cases) else 1


def controls(exe: str, sizes: list[int]) -> int:
    table: dict[str, list[Triple | None]] = {c: [] for c in CONTROLS}
    bad = 0
    for n in sizes:
        text, found, problems = observed(exe, list(CONTROLS.items()), [str(n), "a", "controls"])
        if len(probe_lines(text, "n26-rd-ctl: ")) != 1:
            problems.append("no n26-rd-ctl line")
        for c in CONTROLS:
            calls = [(r[2], r[3], r[4]) for r in found if r[0] == c]
            if len(calls) != 2:
                problems.append(f"control {c}: {len(calls)} calls, want 2")
            table[c].append(calls[1] if len(calls) == 2 else None)
            print(f"n26-rd-ctl N={n} {c} cold,warm (live,peak,alloc)={calls}")
        for p in problems:
            print(f"n26-rd-ctl N={n} PROBLEM {p}")
        bad += len(problems)
    pairs = list(zip(table["copy"], table["copy"][1:], strict=False))
    checks = {
        "copy peak strictly increasing": all(a is not None and b is not None and b[1] > a[1] for a, b in pairs),
        "churn live + peak identical": None not in table["churn"] and len({x[:2] for x in table["churn"] if x}) == 1,
        "churn alloc strictly increasing": all(a is not None and b is not None and b[2] > a[2] for a, b in
                                               zip(table["churn"], table["churn"][1:], strict=False)),
        "none identical": None not in table["none"] and len(set(table["none"])) == 1,
    }
    for c, series in table.items():
        print(f"n26-rd-ctl {c} warm (live,peak,alloc) by N={sizes}: {series}")
    for name, ok in checks.items():
        print(f"n26-rd-ctl {name}: {'ok' if ok else 'FAIL'}")
        bad += 0 if ok else 1
    print(f"n26-rd-ctl bad={bad}")
    return 1 if bad else 0


GRID = ((1, [100, 1000, 10000, 100000]), (16, [100, 1000, 10000, 100000]), (1024, [10000, 100000]))
# Matched cell (scientist-29 C): every printed ordinal of the K = 1,024 middle slice keeps its digit count at both N
# (dpb + data inside the long bucket, events W = 5,120) ⇒ allowance 0: exact flat over 60,000 more entries.
MATCHED = [30004, 90004]


def grid_run(exe: str) -> int:
    failed, runs = controls(exe, [100, 1000, 10000, 100000]), 1
    for shape in ("a", "b"):
        for k, sizes in GRID:
            for target in TARGETS:
                failed += sweep(exe, sizes, shape, target, k, list(SECTIONS), "flat", set(), False, False)
                runs += 1
    for shape in ("a", "b"):
        failed += sweep(exe, MATCHED, shape, "middle", 1024, list(SECTIONS), "flat", set(), False, True)
        runs += 1
    failed += sweep(exe, [100, 1000], "b", "middle", 16, list(SECTIONS), "flat", set(), True, False)
    print(f"n26-rd grid runs={runs + 1} failed={failed}")
    return 1 if failed else 0


def take(args: list[str], flag: str) -> str | None:
    if flag not in args or args.index(flag) + 1 >= len(args):
        return None
    i = args.index(flag)
    value = args[i + 1]
    del args[i:i + 2]
    return value


def main(argv: list[str]) -> int:
    args = list(argv)
    repeat, matched = "--repeat" in args, "--matched" in args
    for flag in ("--repeat", "--matched"):
        if flag in args:
            args.remove(flag)
    expect, grow_text, sections_text, sizes_text = (take(args, f) for f in ("--expect", "--grow", "--sections",
                                                                            "--sizes"))
    grow = None if grow_text is None else {g for g in grow_text.split(",") if g != "-"}
    sections = None if sections_text is None else (list(SECTIONS) if sections_text == "all" else
                                                   sections_text.split(","))
    sizes_given = None if sizes_text is None else grid(sizes_text)
    if ((grow or set()) - set(SECTIONS) or expect not in (None, "flat", "grow") or any(s not in SECTIONS for s in
            sections or []) or (sizes_text is not None and sizes_given is None)):
        print(__doc__, file=sys.stderr)
        return 2
    if len(args) == 2 and args[0] == "red" and not (repeat or matched or expect or grow_text or sections_text
                                                     or sizes_text):
        print(f"n26-rd red harness={sha(__file__)}")
        return red(args[1])
    if len(args) == 2 and args[0] == "plants" and not (repeat or matched or expect or grow_text or sections_text
                                                        or sizes_text):
        print(f"n26-rd plants harness={sha(__file__)}")
        return plants(args[1])
    if len(args) >= 2 and args[0] == "regrade" and not repeat:
        print(f"n26-rd regrade harness={sha(__file__)}")
        return regrade(args[1:], expect or "", grow, sections, sizes_given, matched)
    exe = str(Path(args[1]).resolve()) if len(args) >= 2 else ""
    plain = not (expect or grow_text or sections_text or sizes_text or repeat or matched)
    if len(args) == 2 and args[0] == "grid" and plain:
        print(f"n26-rd identity probe={sha(exe)} harness={sha(__file__)} observer={sha(HERE / 'fresh-observe.py')}")
        return grid_run(exe)
    if len(args) == 3 and args[0] == "controls" and plain and (sizes := grid(args[2])) is not None:
        print(f"n26-rd identity probe={sha(exe)} harness={sha(__file__)} observer={sha(HERE / 'fresh-observe.py')}")
        return controls(exe, sizes)
    ok = len(args) == 7 and args[0] == "sweep" and args[5].isdigit() and not (sections_text or sizes_text)
    sizes = grid(args[2]) if ok else None
    names = (list(SECTIONS) if args[6] == "all" else args[6].split(",")) if ok else []
    if (sizes is None or expect not in ("flat", "grow") or args[3] not in ("a", "b") or args[4] not in TARGETS
            or not names or any(s not in SECTIONS for s in names) or not (grow or set()) <= set(names)):
        print(__doc__, file=sys.stderr)
        return 2
    print(f"n26-rd identity probe={sha(exe)} harness={sha(__file__)} observer={sha(HERE / 'fresh-observe.py')}")
    return sweep(exe, sizes, args[3], args[4], int(args[5]), names, expect, grow or set(), repeat, matched)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))