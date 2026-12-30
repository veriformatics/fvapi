"""The bars of docs/contracts/U4B-cost.md § 1 over fvapi-store-bench: python3 -I tests/store/cost/bars.py BENCH [NAME ...]

NAME = commit | open | resident | latency (default: all). Every number comes from three fresh processes; the median is graded, a
memory bar in each of them; all runs are printed. FVAPI_NATIVE_DIR = the file system (default /dev/shm). The allocator runs as
in the service (SERVICE). rc 1 = a bar is missed.
"""

import os
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
from collections.abc import Callable

RUNS = 3
SIZES = (2560, 5120, 10240)
KINDS = ("distinct", "repeated", "checkpointed")
BASE = os.environ.get("FVAPI_NATIVE_DIR", "/dev/shm")
# mimalloc's settings for a store: free pages go back to the system at once; a full page that gets a block back is left where it is until
# someone allocates (what it costs to take one back at the free, + to find one with room, grows with the pages of a long-lived store).
SERVICE = {"MIMALLOC_PURGE_DELAY": "0", "MIMALLOC_PAGE_RECLAIM_ON_FREE": "-1"}

missed = 0


def ran(bench: str, *arguments: str) -> tuple[list[dict[str, int]], str]:
    """The numbers of each line that the bench prints + the allocator's report at its end."""
    environment = {**SERVICE, **os.environ, "MIMALLOC_SHOW_STATS": "1"}
    done = subprocess.run([bench, *arguments], capture_output=True, text=True, check=False, env=environment)
    if done.returncode != 0:
        raise SystemExit(f"{' '.join(arguments)}: rc {done.returncode}: {(done.stdout + done.stderr)[-400:]}")
    print(done.stdout, end="", flush=True)
    lines = done.stdout.splitlines()
    return [{key: int(value) for key, value in re.findall(r"(\w+)=(-?\d+)", line)} for line in lines], done.stderr


def told(bench: str, *arguments: str) -> list[dict[str, int]]:
    return ran(bench, *arguments)[0]


def pages_left(report: str) -> float:
    """The allocator's pages in use at the process' end: `pages : PEAK TOTAL CURRENT`."""
    line = re.search(r"^\s*pages\s*:(.*)$", report, re.MULTILINE)
    counts = re.findall(r"([\d.]+)(?: ([KMG]))?", line.group(1)) if line else []
    if len(counts) < 3:
        raise SystemExit(f"no page count in the allocator's report: {report[:400]}")
    value, unit = counts[2]
    return float(value) * {"": 1, "K": 1e3, "M": 1e6, "G": 1e9}[unit]


def bar(name: str, value: float, limit: float, unit: str) -> None:
    global missed
    held = value <= limit
    missed += not held
    print(f"{'PASS' if held else 'MISS'} {name}: {value:g} {unit}, at most {limit:g}", flush=True)


def commit(bench: str) -> None:
    last = [told(bench, "commits", "2560")[-1] for _ in range(RUNS)]
    bar("K-commit", statistics.median(run["cpu_us"] for run in last) / 1000, 10, "ms")
    bar("K-child", statistics.median(run["ns_per_child"] for run in last) / 1000, 10, "us a child")


def opening(bench: str) -> None:
    directory = tempfile.mkdtemp(prefix="fvapi-bars-", dir=BASE)
    try:
        for kind in KINDS:
            times: list[float] = []
            for size in SIZES:
                store = f"{directory}/{kind}-{size}"
                told(bench, "fill", store, kind, str(size))
                runs = [told(bench, "open", store, kind)[0] for _ in range(RUNS)]
                times.append(statistics.median(run["cpu_ms"] for run in runs))
                shutil.rmtree(store)
                if size == SIZES[-1]:
                    for run in runs:
                        bar(f"K-open-peak {kind}", run["above_the_start"] / 100, 7, "x")
            for size, small, large in zip(SIZES, times, times[1:], strict=False):
                bar(f"K-open {kind} {size} -> {2 * size}", large / small, 2.4, "x")
            if kind == "distinct":
                bar("K-open distinct", times[-1] / SIZES[-1], 2.5, "ms a request")
    finally:
        shutil.rmtree(directory)


def resident(bench: str) -> None:
    for _ in range(RUNS):
        parts, report = ran(bench, "resident", "10240")
        for number, part in enumerate(parts[1:], 2):
            bar(f"K-resident part {number}", part["ratio"] / 100, 4, "x")
        bar("K-resident, left once the engine is closed", pages_left(report), 64, "pages")


def latency(bench: str) -> None:
    for _ in range(RUNS):
        told(bench, "latency", "2560")


NAMED: dict[str, Callable[[str], None]] = {"commit": commit, "open": opening, "resident": resident, "latency": latency}


def main() -> int:
    bench, names = os.path.abspath(sys.argv[1]), sys.argv[2:] or list(NAMED)
    print(f"{BASE}, load {os.getloadavg()[0]:.1f}", flush=True)
    for name in names:
        NAMED[name](bench)
    print(f"bars missed={missed}, load {os.getloadavg()[0]:.1f}")
    return 1 if missed else 0


if __name__ == "__main__":
    sys.exit(main())
