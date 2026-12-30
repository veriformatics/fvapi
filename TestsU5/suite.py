"""Blind lookup suite: python3 -I -B TestsU5/suite.py .lake/build/bin/fvapi [--controls].

One named case = one process. A generated trial uses a second, permuted shelf.
--controls substitutes wrong reference drivers; each must fail both corpora.
"""
from __future__ import annotations

import argparse
import base64
import os
import re
import resource
import selectors
import shlex
import subprocess
import sys
import time
from collections.abc import Iterable, Iterator
from itertools import zip_longest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from TestsU5.cases import ARGS, Case, cases
from TestsU5.controls import PLANTS, Wrong
from TestsU5.generate import generated
from TestsU5.reference import Shelf, lines

HERE = Path(__file__).resolve().parent
TIMEOUT = 20


def inventory() -> list[Case]:
    items = list(cases())
    rows = "".join(c.row() + "\n" for c in items).encode()
    if len({c.ident for c in items}) != len(items) or (HERE / "cases.tsv").read_bytes() != rows:
        raise ValueError("duplicate case id or cases.tsv inventory drift")
    return items


def frames(data: bytes) -> list[bytes]:
    result = [line + b"\n" for line in lines(data)]
    if data and not data.endswith(b"\n"):
        result[-1] = result[-1][:-1]
    return result


def difference(want: bytes, got: bytes) -> int | None:
    if want == got:
        return None
    return next(i for i, (a, b) in enumerate(zip_longest(frames(want), frames(got)), 1) if a != b)


def probe_eof(cmd: list[str], data: bytes) -> tuple[int, bytes, bytes]:
    # Keep stdin open while feeding more than a pipe of data. Observe stdout
    # readiness during those writes, without a sleep-based absence threshold.
    with subprocess.Popen(cmd, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                          stderr=subprocess.DEVNULL, bufsize=0) as proc, selectors.DefaultSelector() as sel:
        assert proc.stdin is not None and proc.stdout is not None
        sel.register(proc.stdin, selectors.EVENT_WRITE)
        sel.register(proc.stdout, selectors.EVENT_READ)
        sent = 0
        try:
            while sent < len(data):
                ready = sel.select(TIMEOUT)
                if not ready:
                    raise subprocess.TimeoutExpired(cmd, TIMEOUT)
                if any(mask & selectors.EVENT_READ for _, mask in ready):
                    raise AssertionError("frame/waits-for-eof: stdout ready before EOF")
                sent += os.write(proc.stdin.fileno(), data[sent:sent + 4096])
            out, _ = proc.communicate(timeout=TIMEOUT)
            return proc.returncode, out, b""
        finally:
            if proc.poll() is None:
                proc.kill()


def invoke(cmd: list[str], data: bytes) -> tuple[int, bytes, bytes]:
    p = subprocess.run(cmd, input=data, capture_output=True, timeout=TIMEOUT)
    return p.returncode, p.stdout, p.stderr


def shrink(cmd: list[str], data: bytes, failing: int, status: int = 0) -> bytes:
    # Delta debugging on complete input lines; allow removal of the entire
    # prefix. Bound retries for a defect requiring a thousand postings.
    parts = frames(data)
    budget = 64

    def wrong(subset: list[bytes]) -> bool:
        nonlocal budget
        budget -= 1
        raw = b"".join(subset)
        rc, actual, _ = invoke(cmd, raw)
        return rc == status and (rc != 0 or difference(Shelf().run(raw), actual) is not None)

    if failing < len(parts) and wrong(parts[:failing]):
        parts = parts[:failing]
    granularity = 2
    while len(parts) > 1 and budget > 0:
        width = (len(parts) + granularity - 1) // granularity
        for start in range(0, len(parts), width):
            if budget <= 0:
                break
            smaller = parts[:start] + parts[start + width:]
            if wrong(smaller):
                parts = smaller
                granularity = max(2, granularity - 1)
                break
        else:
            if granularity >= len(parts):
                break
            granularity = min(len(parts), 2 * granularity)
    return b"".join(parts)


def reproduce(cmd: list[str], data: bytes) -> str:
    command = shlex.join(cmd)
    try:
        text = data.decode()
    except UnicodeDecodeError:
        text = ""
    if text.endswith("\n") and not any(ord(c) < 32 and c not in "\n\t" for c in text):
        return command + " <<'INPUT'\n" + text + "INPUT"
    return "base64 -d <<'INPUT' | " + command + "\n" + base64.encodebytes(data).decode() + "INPUT"


def compare(driver: str, name: str, data: bytes, args: tuple[str, ...] = ARGS, *, reduce: bool = False) -> bytes:
    cmd = [driver, *args]
    launch = probe_eof if name == "frame/waits-for-eof" else invoke
    rc, got, err = launch(cmd, data)
    expected_rc = 0 if args == ARGS else 2
    if rc != expected_rc:
        if reduce:
            data = shrink(cmd, data, len(lines(data)), rc)
        raise AssertionError(f"{name}: expected exit {expected_rc}, got {rc}, stderr={err!r}\n{reproduce(cmd, data)}")
    if args != ARGS:  # L13 specifies only exit status for other arguments.
        return got
    want = Shelf().run(data)
    n = difference(want, got)
    if n is None:
        return got
    if reduce:
        small = shrink(cmd, data, n)
        rc, out, _ = invoke(cmd, small)
        expected = Shelf().run(small)
        line = difference(expected, out)
        if rc == 0 and line is not None:
            data, want, got, n = small, expected, out, line
    a, b = frames(want), frames(got)
    left = a[n - 1] if n <= len(a) else None
    right = b[n - 1] if n <= len(b) else None
    raise AssertionError(f"{name} line={n}: expected={left!r} got={right!r}\n{reproduce(cmd, data)}")


def generated_name(index: int) -> str:
    return f"generated/{index:04d}"


def trials(seed: int, count: int) -> Iterator[tuple[str, bytes]]:
    # Prefer small independent witnesses; leave the wide trial for last.
    for i in range(1, count):
        yield generated_name(i), generated(seed, i).data
    yield generated_name(0), generated(seed, 0).data


def catches(plants: list[str], corpus: Iterable[tuple[str, bytes]]) -> dict[str, str]:
    witnesses = {}
    for name, data in corpus:
        want = Shelf().run(data)
        for plant in plants:
            if plant not in witnesses:
                n = difference(want, Wrong(plant).run(data))
                if n is not None:
                    witnesses[plant] = f"{name}:{n}"
        if len(witnesses) == len(plants):
            break
    return witnesses


def controls(items: list[Case], pattern: re.Pattern[str], seed: int, count: int) -> str:
    selected = [p for p in PLANTS if pattern.search(p)]
    if not selected or count < 1:
        raise ValueError("controls need a matching plant and at least one generated trial")
    named = catches(selected, ((c.ident, c.data) for c in items if c.args == ARGS and c.ident != "frame/waits-for-eof"))
    random = catches(selected, trials(seed, count))
    for plant in selected:
        print(f"{plant} named={named.get(plant, 'SURVIVED')} generated={random.get(plant, 'SURVIVED')}")
    killed = len(named.keys() & random.keys())
    if killed != len(selected):
        raise AssertionError(f"caught by both: {killed}/{len(selected)}")
    return f"controls={killed}/{len(selected)}"


def run(driver: str, items: list[Case], pattern: re.Pattern[str], seed: int, count: int) -> str:
    named = total = 0
    for case in items:
        if pattern.search(case.ident):
            compare(driver, case.ident, case.data, case.args)
            named += 1
    for i in range(count):
        name = generated_name(i)
        if not pattern.search(name):
            continue
        trial = generated(seed, i)
        first = compare(driver, name, trial.data, reduce=True)
        second = compare(driver, name + "/permutation", trial.permutation, reduce=True)
        try:
            trial.laws(first, second)
        except AssertionError as exc:
            cmd = [driver, *ARGS]
            raise AssertionError(f"{name}: {exc}\n{reproduce(cmd, trial.data)}\n{reproduce(cmd, trial.permutation)}") from exc
        total += 1
    if not named + total:
        raise ValueError("no matching cases")
    return f"named={named} generated={total} processes={named + 2*total}"


def main() -> int:
    start = time.monotonic()
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("driver")
    p.add_argument("--case", default=".*", help="regex over case id or generated/NNNN; over plant name with --controls")
    p.add_argument("--seed", type=int, default=5013)
    p.add_argument("--count", type=int, default=64)
    p.add_argument("--controls", action="store_true", help="substitute wrong drivers and require named + generated kills")
    args = p.parse_args()
    try:
        if args.count < 0:
            raise ValueError("count must be nonnegative")
        pattern = re.compile(args.case)
        items = inventory()
        if args.controls:
            status = controls(items, pattern, args.seed, args.count)
        else:
            status = run(args.driver, items, pattern, args.seed, args.count)
    except AssertionError as exc:
        print(f"FAIL seed={args.seed} {exc}", file=sys.stderr)
        return 1
    except (ValueError, OSError, re.error, subprocess.SubprocessError) as exc:
        print(f"SETUP {exc}", file=sys.stderr)
        return 2
    # At most one child at a time. Sum of process peaks bounds combined RSS on Linux.
    peak = sum(resource.getrusage(who).ru_maxrss for who in (resource.RUSAGE_SELF, resource.RUSAGE_CHILDREN))
    print(f"lookup: {status} seed={args.seed} seconds={time.monotonic()-start:.3f} peak_kib_upper={peak}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
