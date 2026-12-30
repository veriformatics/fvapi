#!/usr/bin/env python3
"""The store's functional tests (gate stage tests-store), several at a time over the current build, from the repository root.
  run.py [--jobs N] [NAME ...]   all of them, or each whose name contains a NAME; builds nothing (stage tests-store builds)
  run.py --targets               the Lake targets they need
A script of tests/store/ that is neither a row here nor named by a rule (.claude/rules/, which then says when it runs), and a
Lean file there that neither lakefile.lean, another file of the directory nor a row names, fails every run: a test nobody
runs looks like one that passes. Last line "tests-store ran=... failed=... seconds=...". rc 0 | 1 | 2 usage."""

from __future__ import annotations

import argparse
import os
import re
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
HERE = ROOT / "tests/store"
BIN = ".lake/build/bin/"
DRIVER, PROBE, WITNESS = BIN + "fvapi", BIN + "fvapi-store-active-probe", BIN + "fvapi-store-native-conform"
ENGINE = BIN + "fvapi-store-engine-probe"
LOAD = BIN + "fvapi-store-load"
SUITE = "."  # the blind suite's oracle + fixtures: TestsU4/ beside verify/profile.json
LIMIT = 900  # seconds, one test

SCRIPTS: dict[str, list[str]] = {
    "formats/a30.py": [DRIVER],
    **{f"model/{name}.py": [] for name in (
        "admission-smoke", "current-smoke", "driver-smoke", "entropy-smoke", "exit-latency", "founder-smoke", "handoff-smoke",
        "issue-entry", "no-normal-forecast", "open-smoke", "pin-selected", "queue-order", "replay-time", "root-barrier",
        "snapshot-live-root", "snapshot-smoke", "staging-lifetime")},
    **{f"model/{name}.py": [DRIVER, SUITE] for name in (
        "a1-cases", "a2-cases", "a3-cases", "a5-cases", "a6-cases", "a7-cases", "a8-cases", "certified-cases", "n26-cases",
        "policy-cases", "reuse-cases")},
    # A fault at every call, not the first of each shape alone: `faults.py DRIVER BLIND --all` (.claude/rules/store-tests.md).
    **{f"native/{name}.py": [WITNESS, SUITE] for name in ("directory", "faults")},
    "native/engine-kinds.py": [ENGINE, DRIVER, SUITE],
    "tierb/c-diff.py": ["--self-test"],
    # Each cost cell that U4A left open names a check that exists (docs/contracts/U4B-cost-cells.tsv).
    "cost/cells.py": [],
    # A store under load, small, with every window + plant; the campaign: docs/contracts/U4C-load.md § 1.
    "cost/load.py": [LOAD, "dry"],
    # A store written by one build read + gone on with by another; until a release exists both are this one.
    "compat/compat.py": [DRIVER, DRIVER, SUITE],
    # The memory rule's own terms on short histories; every scenario, seed + the native peaks: .claude/rules/active-work.md.
    "model/active-terms.py": [PROBE, SUITE, "--seed", "1", "first", "first-cross", "equal", "share", "reopened"],
}
# Executable fvapi-store-NAME, no argument.
BINARIES = ("index-parts-probe", "n26-batch-probe", "n26-writer-probe", "formats", "model-smoke", "startup-smoke",
            "resolve-smoke", "a1-seam", "a4-seam", "a5-seam", "a7-seam", "a8-seam", "engine-probe", "native-walk")
# The C bridges under ASan + UBSan + LeakSanitizer.
SHELL = ("native/lifecycle.sh",)
# Interpreted: a main over production modules.
PROGRAMS = ("model/Demand.lean", "model/Descriptions.lean", "model/Sources.lean")
FIRST = ("cost/load.py", "compat/compat.py", "index-parts-probe", "n26-batch-probe", "model/exit-latency.py", "model/active-terms.py", "engine-probe")  # the long ones
TARGETS = ("fvapi", "TestsStoreControls", "fvapi-store-active-probe", "fvapi-store-load", "fvapi-store-native-conform", "fvapi-store-snapshot-smoke",
           *(f"fvapi-store-{name}" for name in BINARIES))


def tests() -> dict[str, list[str]]:
    rows = {name: [sys.executable, "-I", f"tests/store/{name}", *args] for name, args in SCRIPTS.items()}
    rows |= {name: [f"{BIN}fvapi-store-{name}"] for name in BINARIES}
    rows |= {name: ["bash", f"tests/store/{name}"] for name in SHELL}
    rows |= {name: ["lake", "env", "lean", "--run", f"tests/store/{name}"] for name in PROGRAMS}
    return {name: rows[name] for name in (*FIRST, *(name for name in rows if name not in FIRST))}


def unplaced() -> list[str]:
    """Files of tests/store/ nothing runs or explains."""
    files = [path.relative_to(HERE).as_posix() for path in sorted(HERE.rglob("*")) if path.suffix in {".py", ".sh", ".lean"}]
    rules = "\n".join(path.read_text() for path in (ROOT / ".claude/rules").glob("*.md"))
    lean = (ROOT / "lakefile.lean").read_text() + "\n".join((HERE / name).read_text() for name in files if name.endswith(".lean"))
    placed = {"run.py", "blind.py", *SCRIPTS, *SHELL, *PROGRAMS}
    return [name for name in files if name not in placed and not re.search(rf"\b{re.escape(Path(name).name)}\b", rules)
            and not (name.endswith(".lean") and re.search(rf"\btests\.store\.{re.escape(name[:-5].replace('/', '.'))}\b", lean))]


def run(name: str, argv: list[str]) -> bool:
    start = time.monotonic()
    try:
        done = subprocess.run(argv, cwd=ROOT, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                              text=True, errors="replace", timeout=LIMIT, check=False)
        rc, output = str(done.returncode), done.stdout
    except subprocess.TimeoutExpired as late:
        seen = late.stdout or b""
        rc, output = f"none after {LIMIT} s", seen if isinstance(seen, str) else seen.decode(errors="replace")
    except OSError as failure:
        rc, output = "none", str(failure)
    tail = output.rstrip().splitlines()
    print(f"{'PASS' if rc == '0' else 'FAIL'} {name} {time.monotonic() - start:.1f}s {tail[-1][:160] if tail else ''}"
          + ("" if rc == "0" else f"\n  rc={rc}\n  " + "\n  ".join(tail[-40:])), flush=True)
    return rc == "0"


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("names", nargs="*")
    parser.add_argument("--jobs", type=int, default=os.cpu_count() or 1)
    parser.add_argument("--targets", action="store_true")
    args = parser.parse_args(argv)
    if args.targets:
        print("\n".join(TARGETS))
        return 0
    chosen = {name: row for name, row in tests().items() if not args.names or any(part in name for part in args.names)}
    if not chosen or args.jobs < 1:
        parser.error("no test has such a name, or --jobs below 1")
    start = time.monotonic()
    orphans = unplaced()
    for name in orphans:
        print(f"UNPLACED tests/store/{name}: no row in run.py, no rule names it")
    with ThreadPoolExecutor(args.jobs) as pool:
        passed = list(pool.map(run, chosen, chosen.values()))
    failed = passed.count(False)
    print(f"tests-store ran={len(passed)} failed={failed} unplaced={len(orphans)} jobs={args.jobs} "
          f"seconds={time.monotonic() - start:.0f}")
    return 1 if failed or orphans else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
