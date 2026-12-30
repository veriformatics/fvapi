#!/usr/bin/env python3
"""What the processes of one command cost (docs/contracts/U2-trust.md L9, docs/contracts/U9-client.md H3): every process
of its control group, read from /proc every 20 ms. A program that a process turns into by exec counts as one of its own.

usage: measure.py [--record FILE] [--label TEXT] [--settle LOAD] COMMAND ARG...
--settle = wait until the machine's load is at most this; exit 3 where it is not within ten minutes.
"""

from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
import time
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Any

PAUSE = 0.02
TICK = os.sysconf("SC_CLK_TCK")


@dataclass
class Seen:
    """One program: when it was seen, in seconds from the start, the greatest figures that the kernel told of it."""

    pid: int
    parent: int
    words: str
    first: float
    last: float = 0.0
    before: float = 0.0  # CPU that the process had used as another program
    cpu: float = 0.0
    space: int = 0  # VmPeak in KiB
    resident: int = 0  # VmHWM in KiB
    threads: int = 0


def group() -> Path:
    """The list of the processes that share this one's control group: a run of tools/vflab-run has one of its own."""
    own = next(line[3:] for line in Path("/proc/self/cgroup").read_text().splitlines() if line.startswith("0::"))
    return Path("/sys/fs/cgroup") / own.lstrip("/") / "cgroup.procs"


def fields(pid: int) -> tuple[tuple[int, str], dict[str, int]] | None:
    """What /proc says of a process that has a memory of its own, behind its birth + its program's name (exec changes the
    second); None for one that has gone or is going."""
    try:
        text = Path(f"/proc/{pid}/status").read_text()
        stat = Path(f"/proc/{pid}/stat").read_text().rsplit(")", 1)[1].split()
    except (FileNotFoundError, ProcessLookupError):
        return None
    lines = dict(line.split(":", 1) for line in text.splitlines() if ":" in line)
    if "VmPeak" not in lines:
        return None
    told = {name: int(lines[name].split()[0]) for name in ("PPid", "VmPeak", "VmHWM", "VmRSS", "Threads")}
    return (int(stat[19]), lines["Name"].strip()), {**told, "ticks": int(stat[11]) + int(stat[12])}


def words(pid: int) -> str:
    try:
        return Path(f"/proc/{pid}/cmdline").read_bytes().replace(b"\0", b" ").decode(errors="replace").strip()
    except (FileNotFoundError, ProcessLookupError):
        return ""


def settled(load: float) -> bool:
    end = time.monotonic() + 600
    while os.getloadavg()[0] > load:
        if time.monotonic() > end:
            return False
        time.sleep(5)
    return True


def watch(argv: list[str], label: str, **more: Any) -> dict[str, Any]:
    """Run it (`more` = what Popen takes beside the command), tell what each of its programs came to."""
    procs = group()
    here = {int(line) for line in procs.read_text().split()}
    load = os.getloadavg()[0]
    start = time.monotonic()
    child = subprocess.Popen(argv, **more)
    now: dict[int, tuple[tuple[int, str], Seen]] = {}
    every: list[Seen] = []
    together = samples = 0
    while child.poll() is None:
        at, resident = time.monotonic() - start, 0
        for pid in {int(line) for line in procs.read_text().split()} - here:
            read = fields(pid)
            if read is None:
                continue
            program, told = read
            resident += told["VmRSS"]
            known, seen = now.get(pid, (None, None))
            if seen is None or known != program:
                seen = Seen(pid, told["PPid"], words(pid), round(at, 3), before=told["ticks"] / TICK)
                every.append(seen)
                now[pid] = (program, seen)
            seen.last, seen.cpu = round(at, 3), round(told["ticks"] / TICK - seen.before, 2)
            seen.space, seen.resident = max(seen.space, told["VmPeak"]), max(seen.resident, told["VmHWM"])
            seen.threads = max(seen.threads, told["Threads"])
        together, samples = max(together, resident), samples + 1
        rest = PAUSE - (time.monotonic() - start - at)
        if rest > 0:
            time.sleep(rest)
    own = os.times()
    return {"label": label, "command": argv, "exit": child.returncode, "wall": round(time.monotonic() - start, 2),
            "load": [round(load, 2), round(os.getloadavg()[0], 2)], "resident_together": together, "samples": samples,
            "watcher_cpu": round(own.user + own.system, 2), "programs": [asdict(one) for one in every]}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--record", type=Path)
    parser.add_argument("--label", default="")
    parser.add_argument("--settle", type=float)
    parser.add_argument("command", nargs=argparse.REMAINDER)
    said = parser.parse_args()
    if said.settle is not None and not settled(said.settle):
        print(f"measure.py: the load stays above {said.settle}", file=sys.stderr)
        return 3
    told = watch(said.command, said.label)
    if said.record:
        with said.record.open("a") as out:
            out.write(json.dumps(told, separators=(",", ":")) + "\n")
    programs = told["programs"]
    for one in sorted(programs, key=lambda one: -one["space"])[:12]:
        print(f"{one['space'] / 1048576:8.2f} GiB space {one['resident'] / 1048576:7.2f} GiB resident {one['cpu']:9.1f} s CPU "
              f"{one['last'] - one['first']:9.1f} s  {one['words'][:120]}", file=sys.stderr)
    print(f"measured {said.label}: exit {told['exit']}, {told['wall']} s, load {told['load']}, "
          f"{len(programs)} programs, {told['samples']} samples", file=sys.stderr)
    return told["exit"] if isinstance(told["exit"], int) else 1


if __name__ == "__main__":
    sys.exit(main())
