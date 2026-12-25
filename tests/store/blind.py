#!/usr/bin/env python3
"""The blind store suite (TestsU4: its cases + its runner stay the tester's, ".claude/rules/suites.md") over one driver,
several cases at a time: the suite's own runner on disjoint sets of case ids, one process each.
  blind.py DRIVER [--suite DIR] [--jobs N] [--case REGEX] [--record FILE]
DIR (default: the repository) holds TestsU4/ + verify/profile.json. The slow cases start first. --record keeps the
suite's own per-case JSON lines. Passes only when every listed case ran exactly once and passed; last line
"blind-u4 cases=… pass=… failed=… missing=… extra=… jobs=… seconds=…". rc 0 | 1 | 2 usage."""

from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
import tempfile
import time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[2]
CHUNK = 60  # cases per process: the suite builds its whole inventory first (about 1 s)
CASE_LIMIT = "1800"  # seconds one driver may take: the suite's own 60 s holds for one case at a time on a quiet host


def suite(directory: Path, *args: str) -> list[str]:
    return [sys.executable, "-I", "-B", str(directory / "TestsU4" / "suite.py"), *args]


def run(directory: Path, driver: Path, ids: list[str], record: Path) -> list[dict[str, Any]]:
    """The records of the cases IDS; a runner that dies leaves the rest of its set without one."""
    pattern = "^(?:" + "|".join(map(re.escape, ids)) + ")$"
    done = subprocess.run(suite(directory, "--driver", str(driver), "--timeout", CASE_LIMIT, "--case", pattern,
                                "--record", str(record)), cwd=directory, capture_output=True, text=True, check=False)
    rows = [json.loads(line) for line in record.read_text().splitlines()] if record.exists() else []
    if len(rows) != len(ids) or (done.returncode == 0) != all(row["status"] == "pass" for row in rows):
        print(f"blind-u4: runner rc={done.returncode} after {len(rows)} of {len(ids)} cases\n{done.stderr[-2000:]}", flush=True)
    return rows


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("driver", type=lambda p: Path(p).resolve())
    parser.add_argument("--suite", type=lambda p: Path(p).resolve(), default=ROOT)
    parser.add_argument("--jobs", type=int, default=os.cpu_count() or 1)
    parser.add_argument("--case", default=".*")
    parser.add_argument("--record", type=Path)
    args = parser.parse_args(argv)
    if args.jobs < 1:
        parser.error("--jobs below 1")
    start = time.monotonic()
    listed = subprocess.run(suite(args.suite, "--list", "--case", args.case), cwd=args.suite, capture_output=True, text=True,
                            check=False)
    if listed.returncode:
        print(f"blind-u4: no case list (rc {listed.returncode})\n{listed.stderr[-2000:]}")
        return 1
    cases = [json.loads(line) for line in listed.stdout.splitlines()]
    slow, quick = ([case["id"] for case in cases if case["slow"] is which] for which in (True, False))
    listing = slow + quick
    sets = [[ident] for ident in slow] + [quick[i:i + CHUNK] for i in range(0, len(quick), CHUNK)]
    with tempfile.TemporaryDirectory(prefix="blind-u4.") as work, ThreadPoolExecutor(args.jobs) as pool:
        jobs = [pool.submit(run, args.suite, args.driver, ids, Path(work) / f"{i}.jsonl") for i, ids in enumerate(sets)]
        rows = [row for job in jobs for row in job.result()]
    if args.record:
        args.record.parent.mkdir(parents=True, exist_ok=True)
        args.record.write_text("".join(json.dumps(row, sort_keys=True) + "\n" for row in rows))
    seen = Counter(row["id"] for row in rows)
    missing = [ident for ident in listing if not seen[ident]]
    extra = sum(seen.values()) - len(listing) + len(missing)
    failed = [row for row in rows if row["status"] != "pass"]
    for row in failed:
        print(f"{row['status'].upper()} {row['id']} {row['detail'][:300]}")
    for ident in missing[:20]:
        print(f"MISSING {ident}")
    print("slowest: " + ", ".join(f"{row['id']} {row['seconds']:.1f} s" for row in
                                  sorted(rows, key=lambda row: -row["seconds"])[:8]))
    print(f"blind-u4 cases={len(listing)} pass={len(rows) - len(failed)} failed={len(failed)} missing={len(missing)} "
          f"extra={extra} jobs={args.jobs} seconds={time.monotonic() - start:.0f}")
    return 1 if failed or missing or extra or not listing else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
