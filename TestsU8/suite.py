"""python3 -I -B TestsU8/suite.py PROBE FVAPI [--case RE] [--seed N] [--count N] [--controls]"""
from __future__ import annotations

import argparse
import os
import re
import shlex
import sys
import tempfile
import time
from collections.abc import Iterator
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from TestsU8 import cases_a, cases_b, cases_c, cases_d, generated
from TestsU8.probe import Case, Env, check, same

TABLE = Path(__file__).with_name("cases.tsv")


def named_cases() -> Iterator[Case]:
    yield from cases_a.cases()
    yield from cases_b.cases()
    yield from cases_d.cases()
    yield from cases_c.cases()


def inventory() -> str:
    return "id\tclause\tdefect\n" + "".join(f"{c.name}\t{c.clause}\t{c.why}\n" for c in named_cases())


def run_one(case: Case, probe: Path, fvapi: Path) -> str:
    with tempfile.TemporaryDirectory(prefix="u8-") as directory:
        try:
            case.fn(Env(probe=probe, fvapi=fvapi, home=Path(directory)))
        except Exception as exc:
            return f"{type(exc).__name__}: {str(exc)[:600]}"
    return ""


def main() -> int:
    if not __debug__:
        raise SystemExit("Assertions must be on")
    os.environ["LEAN_NUM_THREADS"] = "2"
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("probe", type=Path)
    parser.add_argument("fvapi", type=Path)
    parser.add_argument("--case", default="")
    parser.add_argument("--seed", type=int, default=8081)
    parser.add_argument("--count", type=int, default=24)
    parser.add_argument("--controls", action="store_true")
    args = parser.parse_args()
    if args.count < 0:
        parser.error("--count must be nonnegative")

    start = time.monotonic()
    probe = args.probe.resolve(strict=True)
    fvapi = args.fvapi.resolve(strict=True)

    all_named = list(named_cases())
    same(len(all_named), len({c.name for c in all_named}), "duplicate case id")
    same(TABLE.read_text(encoding="utf-8"), inventory(), "cases.tsv out of sync")

    pattern = re.compile(args.case)
    selected_named = [c for c in all_named if pattern.search(c.name)]
    selected_gen = [c for c in generated.cases(args.seed, args.count) if pattern.search(c.name)]
    check(selected_named or selected_gen, "no selected cases")

    controls = 0
    if args.controls:
        from TestsU8.controls import verify
        controls = verify(args.seed)

    failures = 0

    def replay(name: str) -> str:
        return shlex.join([
            sys.executable, "-I", "-B", "TestsU8/suite.py",
            str(args.probe), str(args.fvapi),
            "--case", "^" + re.escape(name) + "$",
            "--seed", str(args.seed), "--count", str(args.count),
        ])

    # Run heavy/server cases first in parallel across 4 workers
    ordered = sorted(
        [*selected_named, *selected_gen],
        key=lambda c: (not c.server, c.name not in ("a1.size-bounds-archive", "a1.size-bounds-pack", "b1.max-manifest-size", "d1.object-bounds", "d1.export", "d1.export-pieces-strict", "d2.unpack-over-a1-bounds")),
    )
    with ThreadPoolExecutor(max_workers=4) as pool:
        tasks: dict[Any, Case] = {pool.submit(run_one, c, probe, fvapi): c for c in ordered}
        for fut in as_completed(tasks):
            err = fut.result()
            if err:
                c = tasks[fut]
                print(f"FAIL {c.name} {c.clause}: {err}; {replay(c.name)}", flush=True)
                failures += 1

    elapsed = time.monotonic() - start
    print(
        f"U8 named={len(selected_named)} generated={len(selected_gen)} "
        f"seed={args.seed} count={args.count} controls={controls} "
        f"failed={failures} seconds={elapsed:.2f}",
        flush=True,
    )
    return int(failures != 0)


if __name__ == "__main__":
    raise SystemExit(main())
