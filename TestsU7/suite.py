"""python3 -I -B TestsU7/suite.py FVAPI [--controls] [--slow] [--case RE] [--seed N --count N]"""
from __future__ import annotations

import argparse
import errno
import os
import random
import re
import shlex
import sys
import tempfile
import time
from collections.abc import Generator, Iterator
from concurrent.futures import ThreadPoolExecutor, as_completed
from contextlib import contextmanager
from functools import partial
from pathlib import Path
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from TestsU7 import machine, routes, admin, life, store, events, capacity, deadlines
from TestsU7.live import Case, Run, launch
from TestsU7.machine import Stream, check, same

TABLE = Path(__file__).with_name('cases.tsv')


def drive(stream: Stream, run: Run) -> None:
    machine.run(run.exe, stream)


def cases() -> Iterator[Case]:
    for name, clause, reason, stream in machine.named():
        yield Case(name, clause, reason, partial(drive, stream))
    yield from routes.cases()
    yield from admin.cases()
    yield from life.cases()
    yield from store.cases()
    yield from events.cases()
    yield from capacity.cases()
    yield from deadlines.cases()


def inventory() -> str:
    return 'id\tclause\tdefect\n' + ''.join(f'{c.name}\t{c.clause}\t{c.why}\n' for c in cases())


@contextmanager
def workspace(prefix: str) -> Generator[Path, None, None]:
    temp = tempfile.TemporaryDirectory(prefix=prefix)
    try:
        yield Path(temp.name)
    finally:
        # U10 D5: a starting worker can still create STATE/runs
        # before it sees EOF on its orders, after the service has exited.
        deadline = time.monotonic() + 1
        while True:
            try:
                temp.cleanup()
                break
            except OSError as e:
                if e.errno != errno.ENOTEMPTY or time.monotonic() >= deadline:
                    raise
                time.sleep(.02)


def run_one(case: Case, exe: Path) -> str:
    with workspace('u7-') as directory:
        try:
            case.fn(Run(exe, directory))
        except Exception as e:
            return f'{type(e).__name__}: {str(e)[:450]}'
    return ''


def inputs(seed: int, count: int) -> Iterator[tuple[str, Stream]]:
    yield from machine.generated(seed, count)
    yield from routes.route_streams(seed, count)


def network(run: Run, seed: int, names: list[tuple[str, Stream]]) -> list[tuple[str, str]]:
    who = run.init()
    text = run.keys.read_bytes()
    failures = []
    with launch(run, init=False) as srv:
        def one(pair: tuple[str, Stream]) -> tuple[str, str]:
            name, stream = pair
            try:
                with srv.connect() as c:
                    routes.tcp(c, stream, random.Random(str(seed) + name), text, who)
            except Exception as e:
                return name, f'{type(e).__name__}: {str(e)[:450]}'
            return name, ''
        with ThreadPoolExecutor(3) as pool:
            for name, error in pool.map(one, names):
                if error:
                    failures.append((name, error))
    return failures


def main() -> int:
    if not __debug__:
        raise SystemExit('Assertions must be on')
    # B2 decimals fit a head, not necessarily a machine word. Local to this process.
    sys.set_int_max_str_digits(20000)
    os.environ['LEAN_NUM_THREADS'] = '2'
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('driver', type=Path)
    parser.add_argument('--case', default='')
    parser.add_argument('--seed', type=int, default=7081)
    parser.add_argument('--count', type=int, default=32)
    parser.add_argument('--slow', action='store_true')
    parser.add_argument('--controls', action='store_true')
    args = parser.parse_args()
    if args.count < 0:
        parser.error('--count must be nonnegative')
    start = time.monotonic()
    exe = args.driver.resolve(strict=True)
    all_cases = list(cases())
    same(len(all_cases), len({c.name for c in all_cases}), 'duplicate case id')
    same(TABLE.read_text(), inventory(), 'cases.tsv')
    pattern = re.compile(args.case)
    named = [c for c in all_cases if (args.slow or not c.slow) and pattern.search(c.name)]
    if not args.slow:
        print('not run (--slow):', ' '.join(c.name for c in all_cases if c.slow))
    streams = [(n, s) for n, s in inputs(args.seed, args.count) if pattern.search(n)]
    check(named or streams, 'no selected cases')
    failures = 0
    generated = 0
    controls = 0
    if args.controls:
        from TestsU7.controls import verify
        controls = verify()
    with workspace('u7-tcp-') as tmp, ThreadPoolExecutor(5) as pool:
        tasks: dict[Any, tuple[str, str]] = {}
        jobs = [(n, p) for n, s in streams for p in (machine.partitions(s) if n.startswith('gen.stream') else (s,))]
        tcp = pool.submit(network, Run(exe, tmp), args.seed, jobs) if jobs else None
        for c in sorted(named, key=lambda c: (not c.slow, c.name.startswith('http.'))):
            tasks[pool.submit(run_one, c, exe)] = c.name, c.clause
        for name, part in jobs:
            if name.startswith('gen.stream'):
                generated += 1
                tasks[pool.submit(run_one, Case(name, 'B', '', partial(drive, part)), exe)] = name, f'B cuts={part.cuts}'

        def replay(name: str) -> str:
            return shlex.join([sys.executable, '-I', '-B', 'TestsU7/suite.py', str(args.driver), '--case',
                               '^' + re.escape(name) + '$', '--seed', str(args.seed), '--count', str(args.count),
                               *(['--slow'] if args.slow else [])])
        for task in as_completed(tasks):
            error = task.result()
            if error:
                name, clause = tasks[task]
                print(f'FAIL {name} {clause}: {error}; {replay(name)}', flush=True)
                failures += 1
        if tcp:
            for name, error in tcp.result():
                print(f'FAIL {name} TCP: {error}; {replay(name)}')
                failures += 1
    print(f'U7 named={len(named)} slow={sum(c.slow for c in named)} generated-machine={generated} '
          f'generated-tcp={len(jobs)} seed={args.seed} controls={controls} failed={failures} '
          f'seconds={time.monotonic()-start:.2f}')
    return int(failures != 0)


if __name__ == '__main__':
    raise SystemExit(main())
