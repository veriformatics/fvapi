"""python3 -I -B TestsU5/code_suite.py FVAPI NEAR [--case RE] [--seed N] [--count N] [--controls]

One case = one process. Compare exit, stdout and stderr; only diagnostic prose
is unspecified. Generated failures include copyable Wasm hex and the command.
"""
from __future__ import annotations

import argparse
import json
import re
import shlex
import subprocess
import sys
import tempfile
import time
from collections.abc import Iterable, Sequence
from dataclasses import dataclass, replace
from itertools import product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from TestsU5.code_cases import Case, cases
from TestsU5.code_controls import RANKINGS, READERS, perturb
from TestsU5.code_generate import generated
from TestsU5.code_reference import Fields, Module, Refused, Report, canonical, nearest

HERE = Path(__file__).resolve().parent


@dataclass(frozen=True)
class Observation:
    status: int
    out: bytes
    err: bytes = b""


def inventory() -> list[Case]:
    tests = list(cases())
    expected = "".join(t.inventory() for t in tests).encode()
    if len({t.ident for t in tests}) != len(tests) or (HERE / "code_cases.tsv").read_bytes() != expected:
        raise ValueError("duplicate case id or code_cases.tsv inventory drift")
    return tests


def failure(cause: str, plain: bool) -> Observation:
    status = 6 if cause == "unsupported" else 2
    error = "malformed" if cause in ("missing_function", "unreadable_file") else cause
    if plain:
        return Observation(status, b"", b"...\n")
    return Observation(status, canonical({"cause": cause, "detail": "...", "error": error}))


def reply(case: Case, report: Report) -> Observation:
    assert case.raw is not None
    if case.plain:
        lines = []
        for r in report.rows:
            value = "- " + r.refused if r.refused else r.fingerprint
            label = r.name or "#" + str(r.index)
            label = re.sub(r"[\x00-\x1f\x7f-\x9f]", " ", label)
            lines.append(f"{value}  {label}\n")
        out = "".join(lines).encode()
    else:
        out = canonical(report.json(case.raw))
    return Observation(report.status(bool(case.args)), out)


def candidates(case: Case) -> list[Fields]:
    assert case.entries is not None and case.raw is not None
    entries = []
    for entry in case.entries:
        args = ["#" + x if re.fullmatch("[0-9]+", x) else x for x in entry.args]
        proven = Module(entry.raw).report(args)
        assert 1 <= len(proven.rows) <= 32 and not any(r.refused for r in proven.rows)
        entries.append((entry.ident, proven))
    return nearest(Module(case.raw).report(), entries)


def near_output(matches: list[Fields]) -> Observation:
    # The test adapter carries index values in difference triples as text.
    for match in matches:
        for pair in match["pairs"]:
            pair["differences"] = [[key, None if a is None else str(a), None if b is None else str(b)]
                                   for key, a, b in pair["differences"]]
    return Observation(0, canonical(matches))


def outcomes(case: Case, module: type[Module] = Module) -> tuple[Observation, ...]:
    if case.entries is not None:
        return (near_output(candidates(case)),)
    if case.raw is None:
        if not case.args or case.args[0].startswith("-"):
            return (failure("usage", case.plain),)
        return (failure("unreadable_file", case.plain),)
    try:
        report = module(case.raw).report(case.args)
    except Refused as exc:
        return tuple(failure(cause, case.plain) for cause in exc.causes)
    # Every choice is an entire answer. Recompute G6 status for that choice;
    # successful rows, names, indices and all the module fields stay exact.
    if not any(r.alternatives for r in report.rows):
        return (reply(case, report),)
    options = [(r, *(replace(r, refused=c) for c in r.alternatives)) for r in report.rows]
    return tuple(reply(case, Report(report.module, list(rows))) for rows in product(*options))


def normalize(case: Case, obs: Observation) -> Observation:
    if case.plain:
        if obs.err:
            if obs.err.count(b"\n") != 1 or not obs.err.endswith(b"\n") or not obs.err.decode().strip():
                raise ValueError("expected one nonempty stderr line")
            return Observation(obs.status, obs.out, b"...\n")
        return obs
    value = json.loads(obs.out.decode())
    if obs.out != canonical(value):
        raise ValueError("not J4 canonical JSON + LF")
    # G6 requires detail but specifies no phrasing. Only erase text in
    # diagnostic positions, after checking the exact wire encoding.
    if case.entries is None and isinstance(value, dict):
        items = [value] if "cause" in value else value.get("code", {}).get("functions", [])
        for item in items:
            if "detail" in item:
                d = item["detail"]
                if not isinstance(d, str) or len(d.encode()) > 65536:
                    raise ValueError("detail must be J1 text")
                item["detail"] = "..."
    return Observation(obs.status, canonical(value), obs.err)


def command(case: Case, fvapi: str, near: str) -> tuple[list[str], dict[str, bytes]]:
    files = {"own.wasm": case.raw} if case.raw is not None else {}
    if case.entries is None:
        args = [fvapi, *([] if case.plain else ["--json"]), "fingerprint", *files, *case.args]
    else:
        args = [near, "own.wasm"]
        for i, entry in enumerate(case.entries):
            path = f"entry{i}.wasm"
            files[path] = entry.raw
            args.append(f"{entry.ident}={path}#" + "#".join(entry.args))
    return args, files


def replay(cmd: list[str], files: dict[str, bytes]) -> str:
    return "\n".join([*(f"printf %s '{data.hex()}' | xxd -r -p > {path}" for path, data in files.items()),
                      shlex.join(cmd)])


def mismatch(want: Observation, got: Observation) -> str:
    parts = []
    if want.status != got.status:
        parts.append(f"exit expected={want.status} given={got.status}")
    for label, a, b in (("stdout", want.out, got.out), ("stderr", want.err, got.err)):
        if a != b:
            i = next((i for i, (x, y) in enumerate(zip(a, b, strict=False)) if x != y), min(len(a), len(b)))
            show = slice(max(i - 72, 0), i + 216)
            parts.append(f"{label} byte {i}: expected={a[show]!r} given={b[show]!r}")
    return "; ".join(parts)


def check(test: Case, fvapi: str, near: str, tmp: Path) -> bool:
    args, files = command(test, fvapi, near)
    for path, data in files.items():
        (tmp / path).write_bytes(data)
    if test.write_error:
        # The API promises only the exit when stdout cannot take the result.
        with open("/dev/full", "wb") as full:
            p = subprocess.run(args, stdin=subprocess.DEVNULL, cwd=tmp, stdout=full, stderr=subprocess.PIPE,
                               timeout=20)
        if p.returncode != 5:
            print(f"FAIL {test.ident} ({test.clause}): exit expected=5 given={p.returncode}", file=sys.stderr)
            return False
        return True
    want = outcomes(test)
    if not test.ident.startswith("generated/"):
        assert len(want) == test.choices, (test.ident, len(want), test.choices)
    try:
        p = subprocess.run(args, stdin=subprocess.DEVNULL, cwd=tmp, capture_output=True, timeout=20)
        actual = Observation(p.returncode, p.stdout, p.stderr)
        try:
            got = normalize(test, actual)
            problem = "" if got in want else " OR ".join(mismatch(w, got) for w in want)
        except (ValueError, AttributeError, TypeError) as exc:
            problem = f"{exc}: " + " OR ".join(mismatch(w, actual) for w in want)
    except subprocess.TimeoutExpired as exc:
        problem = str(exc)
    if problem:
        print(f"FAIL {test.ident} ({test.clause}): {problem}", file=sys.stderr)
        if test.ident.startswith("generated/") or sum(map(len, files.values())) <= 2048:
            print(replay(args, files), file=sys.stderr)
        return False
    return True


def controls(corpus: Iterable[Case]) -> dict[str, str]:
    caught: dict[str, str] = {}
    for case in corpus:
        if case.write_error:
            continue
        remaining = [k for k in (READERS if case.entries is None else RANKINGS) if k not in caught]
        if not remaining:
            continue
        want = outcomes(case)
        for variant in remaining:
            if case.entries is None:
                got = outcomes(case, READERS[variant])
            else:
                assert case.raw is not None
                got = (near_output(perturb(variant, case.raw, candidates(case))),)
            if all(normalize(case, obs) not in want for obs in got):
                caught[variant] = case.ident
        if len(caught) == len(READERS) + len(RANKINGS):
            break
    return caught


def main(argv: Sequence[str]) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fvapi", type=Path)
    parser.add_argument("near", type=Path)
    parser.add_argument("--case", default=".", type=re.compile)
    parser.add_argument("--seed", type=int, default=51073)
    parser.add_argument("--count", type=int, default=48)
    parser.add_argument("--controls", action="store_true")
    args = parser.parse_args(argv)
    if not __debug__ or args.count < 0:
        parser.error("enable assertions and use a nonnegative count")
    start = time.monotonic()
    fvapi, near = str(args.fvapi.resolve(strict=True)), str(args.near.resolve(strict=True))
    named = inventory()
    random: Iterable[Case] = generated(args.seed, args.count)
    failed = 0
    if args.controls:
        # Controls qualify each complete corpus even with a --case filter.
        a, b = controls(named), controls(generated(args.seed, args.count))
        for variant in (*READERS, *RANKINGS):
            print(f"control {variant}: named={a.get(variant, 'SURVIVED')} generated={b.get(variant, 'SURVIVED')}")
            failed += int(variant not in a or variant not in b)
    counts = [0, 0]
    with tempfile.TemporaryDirectory(dir=".") as temp:
        for i, corpus in enumerate((named, random)):
            for test in corpus:
                if args.case.search(test.ident):
                    counts[i] += 1
                    failed += int(not check(test, fvapi, near, Path(temp)))
    if not sum(counts):
        parser.error("no case matched")
    print(f"cf1 named={counts[0]} generated={counts[1]} seed={args.seed} failed={failed} "
          f"seconds={time.monotonic() - start:.2f}")
    return int(bool(failed))


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
