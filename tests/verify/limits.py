#!/usr/bin/env python3
"""Do the profile's limits lie above what its programs need (docs/contracts/U2-trust.md L9)?

usage: limits.py alone RECORD EXPORT... [--settle LOAD]   every kernel of verify/profile.json on each export file, one
                                                          after another; one line of RECORD a run (measure.py)
       limits.py judge RECORD...                          what the records say, as a table; exit 1 = not as L9 wants it
       limits.py self                                     the judge on records made up for it, each with one fault: it has
                                                          to tell that one (judge begins with it)
A record's label = the export's name first, `run=N` in it where there are several; a line with `memory=` in its label is a
control under another cap: judged where it ran (tests/client/long.py).
"""

from __future__ import annotations

import argparse
import json
import subprocess
import sys
import tempfile
from collections import defaultdict
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tests/verify"))
import measure  # noqa: E402

GIB = 1 << 30
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
PROFILE: dict[str, Any] = json.loads((ROOT / "verify/profile.json").read_text())
CAPS: dict[str, int] = PROFILE["caps"]


def base(path: str) -> str:
    return path.rsplit("/", 1)[-1]


# A program's file name -> what the profile calls it, + its limit on time.
PROGRAMS = {base(one["executable"]): (one["name"], one["timeout_ms"]) for one in PROFILE["kernels"]}
KERNELS = [one["name"] for one in PROFILE["kernels"]]
PROGRAMS[base(PROFILE["exporter"]["executable"])] = ("leanexport", CAPS["export_ms"])
# What else a replay starts, on one export at least.
BESIDE = ["leanexport", "comparator", "comparator: its leanchecker"]


def kind(words: str) -> tuple[str, int] | None:
    argv = words.split(" ")
    name = base(argv[0])
    if argv[1:2] == ["comparator"]:
        return "comparator", CAPS["comparator_ms"]
    if name == "leanchecker" and "--silent" in argv:
        return "comparator: its leanchecker", CAPS["comparator_ms"]
    return PROGRAMS.get(name)


def command(kernel: dict[str, Any], prefix: str, export: Path, config: Path) -> list[str]:
    """One kernel as the profile has it, without the sandbox."""
    if "config_template" in kernel:
        filled = {"{export}": str(export), "{axioms}": AXIOMS}
        own = {key: filled[value] if value in ("{export}", "{axioms}") else value
               for key, value in kernel["config_template"].items()}
        config.write_text(json.dumps(own))
    stack = ["--stack=unlimited"] if kernel.get("stack") == "unlimited" else []
    words = [kernel["executable"], *kernel["args"]]
    for name, value in (("lean_prefix", prefix), ("export", str(export)), ("config", str(config))):
        words = [word.replace("{" + name + "}", value) for word in words]
    return ["timeout", "-k", "5", str(kernel["timeout_ms"] // 1000), "prlimit", f"--as={CAPS['memory_bytes']}", *stack,
            "env", "-i", *[f"{key}={value}" for key, value in kernel["env"].items()], *words]


def alone(record: Path, exports: list[Path], settle: float | None) -> int:
    prefix = subprocess.run(["lean", "--print-prefix"], cwd=ROOT, capture_output=True, text=True, check=True).stdout.strip()
    failed = 0
    with tempfile.TemporaryDirectory(prefix="limits-") as work, record.open("a") as out:
        for export in exports:
            for kernel in PROFILE["kernels"]:
                if settle is not None and not measure.settled(settle):
                    print(f"limits: the load stays above {settle}")
                    return 3
                said = Path(work) / "said"
                argv = command(kernel, prefix, export.resolve(), Path(work) / "config.json")
                with said.open("wb") as both:
                    told = measure.watch(argv, f"{export.stem} {kernel['name']}", stdout=both, stderr=both)
                out.write(json.dumps(told, separators=(",", ":")) + "\n")
                out.flush()
                good = kernel["status_map"].get(str(told["exit"])) == "accept"
                failed += not good
                print(f"{'ok' if good else 'FAIL'} {told['label']}: exit {told['exit']}, {told['wall']} s", flush=True)
                if not good:
                    print(said.read_bytes()[-600:].decode(errors="replace"), flush=True)
    print(f"limits alone: exports={len(exports)} kernels={len(PROFILE['kernels'])} failed={failed}")
    return 1 if failed else 0


def judge(lines: list[dict[str, Any]]) -> tuple[list[str], list[str]]:
    """The rows of the table; what is not as L9 wants it."""
    runs: dict[tuple[str, str], list[dict[str, float]]] = defaultdict(list)
    limits: dict[str, int] = {}
    bad: list[str] = []
    for told in lines:
        label = told["label"]
        if "memory=" in label:
            continue
        if told["exit"] != 0:
            bad.append(f"{label}: exit {told['exit']}")
        if told["load"][0] > 2:
            bad.append(f"{label}: started at load {told['load'][0]}")
        greatest: dict[str, dict[str, float]] = {}
        for one in told["programs"]:
            known = kind(one["words"])
            if known is None:
                continue
            name, limits[known[0]] = known
            own = greatest.setdefault(name, {"space": 0, "resident": 0, "cpu": 0, "wall": 0})
            figures = {"space": one["space"] * 1024, "resident": one["resident"] * 1024, "cpu": one["cpu"],
                       "wall": one["last"] - one["first"]}
            for key, value in figures.items():
                own[key] = max(own[key], value)
        for name, own in greatest.items():
            runs[label.split(" ")[0], name].append(own)
    for export in sorted({export for export, _ in runs}):
        bad += [f"{export} {name}: not seen" for name in KERNELS if (export, name) not in runs]
    bad += [f"{name}: not seen" for name in BESIDE if not any(name == other for _, other in runs)]
    cap = CAPS["memory_bytes"]
    rows: list[str] = []
    for (export, name), seen in sorted(runs.items()):
        spaces = [one["space"] for one in seen]
        most, spread = max(spaces), max(spaces) - min(spaces)
        wanted = most + max(GIB, most / 4, 2 * spread)
        wall, quarter = max(one["wall"] for one in seen), limits[name] / 4000
        good = wanted <= cap and wall < quarter
        if not good:
            bad.append(f"{export} {name}: {wanted / GIB:.2f} GiB of {cap / GIB:.0f}, {wall:.0f} s of {quarter:.0f}")
        rows.append(f"| {export} | {name} | {len(seen)} | {most / GIB:.2f} | {spread / GIB:.2f} | {wanted / GIB:.2f} | "
                    f"{cap / GIB:.0f} | {max(one['resident'] for one in seen) / GIB:.2f} | "
                    f"{max(one['cpu'] for one in seen):.1f} | {wall:.1f} | {quarter:.0f} | {'ok' if good else 'NO'} |")
    return rows, bad


def table(records: list[Path]) -> int:
    if self():
        return 1
    lines = [json.loads(line) for record in records for line in record.read_text().splitlines()]
    rows, bad = judge(lines)
    print("| export | program | runs | address space, GiB | spread, GiB | with its margin | of | resident, GiB | CPU, s | "
          "wall, s | a quarter of its limit, s | |")
    print("|---|---|---|---|---|---|---|---|---|---|---|---|")
    for one in [*rows, *(f"NO {one}" for one in bad)]:
        print(one)
    print(f"limits judge: lines={len(lines)} rows={len(rows)} failed={len(bad)}")
    return 1 if bad or not rows else 0


def self() -> int:
    """Each fault alone in records that are right but for it."""
    def run(**other: Any) -> dict[str, Any]:
        words = ["/p/bin/leanexport M", "/p/bin/lake comparator --config c", "/p/bin/leanchecker --silent --from-export e"]
        words += [" ".join([one["executable"], *one["args"]]) for one in PROFILE["kernels"]]
        programs = [{"words": one, "space": 4 << 20, "resident": 1 << 20, "cpu": 1.0, "first": 0.0, "last": 9.0}
                    for one in words]
        return {"label": "a run=1", "exit": 0, "load": [0.5, 3.0], "programs": programs, **other}

    def but(at: int, **other: Any) -> dict[str, Any]:
        one = run()
        one["programs"][at] |= other
        return one

    cap = CAPS["memory_bytes"] // 1024
    cases: list[tuple[str, list[dict[str, Any]], str | None]] = [
        ("right", [run(), run()], None),
        ("a control is left out", [run(), run(label="a memory=1", exit=1)], None),
        ("it ended badly", [run(exit=1)], "exit 1"),
        ("a busy machine", [run(load=[2.1, 0.5])], "started at load"),
        ("no fourth to spare", [but(3, space=cap * 81 // 100)], KERNELS[0]),
        ("less than 1 GiB to spare", [but(3, space=cap - (1 << 19))], KERNELS[0]),
        ("runs far apart", [run(), but(8, space=(4 << 20) + cap // 3)], KERNELS[5]),
        ("the comparator's kernel", [but(2, space=cap)], BESIDE[2]),
        ("a quarter of its time", [but(4, last=PROFILE["kernels"][1]["timeout_ms"] / 4000)], KERNELS[1]),
        ("a kernel that nobody saw", [but(5, words="bwrap x")], f"{KERNELS[2]}: not seen"),
        ("no comparator", [but(1, words="lake build")], "comparator: not seen"),
    ]
    failed = 0
    for name, lines, wanted in cases:
        rows, bad = judge(lines)
        good = len(rows) >= 8 and (not bad if wanted is None else len(bad) == 1 and wanted in bad[0])
        failed += not good
        if not good:
            print(f"FAIL {name}: wanted {wanted}, told {bad}, {len(rows)} rows")
    print(f"limits self: cases={len(cases)} failed={failed}")
    return 1 if failed else 0


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    modes = parser.add_subparsers(dest="mode", required=True)
    first = modes.add_parser("alone")
    first.add_argument("record", type=Path)
    first.add_argument("exports", type=Path, nargs="+")
    first.add_argument("--settle", type=float)
    modes.add_parser("judge").add_argument("records", type=Path, nargs="+")
    modes.add_parser("self")
    said = parser.parse_args()
    if said.mode == "self":
        return self()
    return alone(said.record, said.exports, said.settle) if said.mode == "alone" else table(said.records)


if __name__ == "__main__":
    sys.exit(main())
