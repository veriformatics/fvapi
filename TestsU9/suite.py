"""python3 -I -B TestsU9/suite.py FVAPI HELPER [--case RE] [--seed N] [--count N] [--controls] [--real] [--without-helper]"""
from __future__ import annotations

import argparse
from collections.abc import Iterator
from concurrent.futures import ThreadPoolExecutor, as_completed
import os
from pathlib import Path
import re
import shlex
import shutil
import sys
import tempfile
import time
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from TestsU9 import cases_a, cases_b, cases_c, cases_d, cases_e, cases_f, cases_real, generated
from TestsU9.cases_a import Case, Ctx, check, same
from TestsU9.server import CertBundle, make_certs

TABLE = Path(__file__).with_name("cases.tsv")


def named_cases() -> Iterator[Case]:
    yield from cases_a.cases()
    yield from cases_b.cases()
    yield from cases_c.cases()
    yield from cases_d.cases()
    yield from cases_e.cases()
    yield from cases_f.cases()
    yield from cases_real.cases()


def inventory() -> str:
    return "id\tclause\tdefect\n" + "".join(f"{c.name}\t{c.clause}\t{c.why}\n" for c in named_cases())


def run_one(case: Case, fvapi: Path, helper: Path | None, certs: CertBundle, *, without_helper: bool) -> str:
    with tempfile.TemporaryDirectory(prefix="u9-") as directory:
        try:
            case.fn(Ctx(fvapi=fvapi, helper=helper, home=Path(directory), certs=certs, without_helper=without_helper))
        except Exception as exc:
            return f"{type(exc).__name__}: {str(exc)[:600]}"
    return ""


def main() -> int:
    if not __debug__:
        raise SystemExit("Assertions must be on")
    os.environ["LEAN_NUM_THREADS"] = "2"

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fvapi", type=Path)
    parser.add_argument("helper", type=str)
    parser.add_argument("--case", default="")
    parser.add_argument("--seed", type=int, default=9091)
    parser.add_argument("--count", type=int, default=24)
    parser.add_argument("--controls", action="store_true")
    parser.add_argument("--real", action="store_true")
    parser.add_argument("--without-helper", action="store_true")
    args = parser.parse_args()
    if args.count < 0:
        parser.error("--count must be nonnegative")
    if args.without_helper and not args.real:
        parser.error("--without-helper requires --real")

    start = time.monotonic()
    fvapi = args.fvapi.resolve(strict=True)
    helper: Path | None = None
    if args.helper not in ("", "-", "none", "NONE"):
        hp = Path(args.helper)
        if hp.exists():
            helper = hp.resolve(strict=True)
        elif args.real and not args.without_helper:
            parser.error(f"HELPER not found: {args.helper}")
    if args.real and not args.without_helper and helper is None:
        parser.error("--real requires an existing HELPER executable (pass --without-helper to run leanexport/comparator checks alone)")

    all_named = list(named_cases())
    same(len(all_named), len({c.name for c in all_named}), "duplicate case id")
    same(TABLE.read_text(encoding="utf-8"), inventory(), "cases.tsv out of sync")

    pattern = re.compile(args.case)
    selected_named = [
        c for c in all_named
        if (args.real or not c.slow)
        and not (args.without_helper and c.needs_helper)
        and pattern.search(c.name)
    ]
    selected_gen = [c for c in generated.cases(args.seed, args.count) if pattern.search(c.name)]
    check(bool(selected_named or selected_gen), "no selected cases")

    cert_dir = Path(tempfile.mkdtemp(prefix="u9-ca-"))
    try:
        certs = make_certs(cert_dir)
        controls = 0
        if args.controls:
            from TestsU9.controls import verify
            controls = verify(certs, args.seed)

        failures = 0

        def replay(name: str) -> str:
            cmd = [
                sys.executable, "-I", "-B", "TestsU9/suite.py",
                str(args.fvapi), str(args.helper),
                "--case", "^" + re.escape(name) + "$",
                "--seed", str(args.seed), "--count", str(args.count),
            ]
            if args.real:
                cmd.append("--real")
            if args.without_helper:
                cmd.append("--without-helper")
            return shlex.join(cmd)

        # Schedule slower retry/slow-transfer/real cases first across 4 worker threads
        ordered = sorted(
            [*selected_named, *selected_gen],
            key=lambda c: (not c.slow, c.name != "b3.slow-transfer", not c.name.startswith("b5."), not c.name.startswith("d6.")),
        )
        with ThreadPoolExecutor(max_workers=4) as pool:
            tasks: dict[Any, Case] = {
                pool.submit(run_one, c, fvapi, helper, certs, without_helper=args.without_helper): c
                for c in ordered
            }
            for fut in as_completed(tasks):
                err = fut.result()
                if err:
                    c = tasks[fut]
                    print(f"FAIL {c.name} {c.clause}: {err}; {replay(c.name)}", flush=True)
                    failures += 1

        elapsed = time.monotonic() - start
        real_n = sum(1 for c in selected_named if c.slow)
        real_mode = "off" if not args.real else ("without-helper" if args.without_helper else "with-helper")
        print(
            f"U9 named={len(selected_named) - real_n} real={real_n} real_mode={real_mode} "
            f"generated={len(selected_gen)} seed={args.seed} count={args.count} controls={controls} "
            f"failed={failures} seconds={elapsed:.2f}",
            flush=True,
        )
        return int(failures != 0)
    finally:
        shutil.rmtree(cert_dir, ignore_errors=True)


if __name__ == "__main__":
    raise SystemExit(main())
