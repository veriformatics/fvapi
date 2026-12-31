"""python3 -I -B TestsU10/suite.py FVAPI HELPER [--case RE] [--seed N] [--count N] [--controls] [--real]"""
from __future__ import annotations

import argparse
import re
import shlex
import sys
import time
import traceback
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from TestsU10 import kit, route, client, real, controls  # noqa: E402,F401
from TestsU10.common import CASES, Case, Context, check_table  # noqa: E402


def grade(group: list[Case], args: argparse.Namespace, tmp: str) -> int:
    failed = 0
    for c in group:
        t = time.monotonic()
        home = Path(tmp) / c.name
        home.mkdir()
        try:
            extra = c.fn(Context(home, args.fvapi.resolve(), args.helper.resolve(), args.seed, args.count, c.name))
        except Exception as exc:
            failed += 1
            cause = " ".join(f"{Path(e.filename).name}:{e.lineno}" for e in traceback.extract_tb(exc.__traceback__)[-5:])
            replay = ["python3", "-I", "-B", *sys.argv[:3], "--case", "^" + re.escape(c.name) + "$",
                      "--seed", str(args.seed), "--count", str(args.count)]
            if args.controls:
                replay.append("--controls")
            if args.real:
                replay.append("--real")
            print(f"FAIL {c.name} [{cause}] {type(exc).__name__}: {str(exc)[:850]}\nreplay: {shlex.join(replay)}", flush=True)
        else:
            print(f"ok {c.name} {time.monotonic()-t:.2f}s {extra or ''}".rstrip(), flush=True)
    return failed


def main() -> int:
    parser = argparse.ArgumentParser(description="U10 blind suite. --real adds maker and kernel cases; --controls adds plants (use --case ^plant to isolate them).")
    parser.add_argument("fvapi", type=Path)
    parser.add_argument("helper", type=Path)
    parser.add_argument("--case", type=re.compile, default=".")
    parser.add_argument("--seed", type=int, default=23010)
    parser.add_argument("--count", type=int, default=2048, help="kit trials (routes and CLI each ceil(N/128))")
    parser.add_argument("--controls", action="store_true")
    parser.add_argument("--real", action="store_true")
    args = parser.parse_args()
    check_table()
    chosen = [c for c in CASES if args.case.search(c.name) and (args.controls or not c.name.startswith("plant."))
              and (args.real or not c.name.startswith("real."))]
    if not chosen or args.count < 1:
        parser.error("no matching cases or nonpositive count")
    t0 = time.monotonic()
    with TemporaryDirectory(prefix="u10-") as tmp:
        failed = grade([c for c in chosen if c.name.startswith("plant.")], args, tmp)
        # fork from another thread can inherit a writer to the script about to
        # be exec'd (ETXTBSY). Separate the three independent case families.
        groups = [[c for c in chosen if c.name.startswith(prefix)] for prefix in ("kit.", "live.", "cli.")]
        with ProcessPoolExecutor(3) as pool:
            futures = [pool.submit(grade, group, args, tmp) for group in groups if group]
            failed += sum(f.result() for f in futures)
        failed += grade([c for c in chosen if c.name.startswith("real.")], args, tmp)
    print(f"cases={len(chosen)} failed={failed} seed={args.seed} count={args.count} elapsed={time.monotonic()-t0:.2f}s")
    return int(failed != 0)


if __name__ == "__main__":
    sys.exit(main())
