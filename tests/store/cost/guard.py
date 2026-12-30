#!/usr/bin/env python3
"""SW-N8's guard time (contract docs/contracts/U4B-cost.md § 4; user ruling "Accept and measure"): the longest CPU time one admission check
can take. The check walks a command's whole closure; the envelope in front of it (E-A40) admits only closures up to a size ⇒ for each
shape of closure the largest one that the envelope still admits, asked for five times as a ticket and as a batch, each call of the check
timed by itself (sudo bpftrace: the thread's CPU time from its entry to its return). BUDGET = 10 s of CPU for one call, fixed before the
first run; more = a finding that goes to the user. frame_s = the whole frames, held to the same time: envelope, check, for a batch the decision
too; a reference costs them no more at the larger limit (STEEPER).
usage: guard.py PROBE BLIND [SHAPE ...]   (PROBE = fvapi-store-active-probe, bare: the shipped serve loop + a refill of its id tape)"""

from __future__ import annotations

import argparse
import hashlib
import importlib
import json
import os
import statistics
import sys
import tempfile
from collections.abc import Callable
from pathlib import Path
from typing import Any

sys.path[:0] = [str(Path(__file__).resolve().parent), str(Path(__file__).resolve().parents[1] / "model")]
grade = importlib.import_module("grade")
work = grade.work

BUDGET = 10.0
LIMITS = (64 << 20, 128 << 20)  # the test driver's default, a service's (§ 3)
TIMES = 5
SEGMENT = 1024
EXPORT = 15_000_000  # bytes: what one frame can bring
CHECKS = ("admissionBytesCut", "chargedBytesCut")  # a ticket's, a batch's
SYMBOL = "lp_fvapi_Fvapi_Store_DevBudget_"
PROGRAM = 'BEGIN { printf("%s\\n"); }\n' % work.observe.READY + "".join(
    'uprobe:EXE:%s { @at[tid] = curtask->se.sum_exec_runtime; }\nuretprobe:EXE:%s /@at[tid]/ { printf("%s %%lu\\n", curtask->se.sum_exec_runtime - @at[tid]); delete(@at[tid]); }\n'
    % (SYMBOL + name, SYMBOL + name, name) for name in CHECKS)


def spent(s: Any) -> float:
    """The driver's CPU seconds so far, all threads."""
    tasks = Path(f"/proc/{s.session.process.pid}/task").iterdir()
    return sum(int((task / "schedstat").read_text().split()[0]) for task in tasks) / 1e9


def timed(s: Any, meter: Any, header: dict[str, Any]) -> tuple[str, float, int]:
    """A frame's outcome, CPU seconds + instructions, up to the driver's rest behind the reply."""
    begun, before = meter.rest(), spent(s)
    said = work.outcome(s.frame(header)[0])
    ended = meter.rest()
    return said, spent(s) - before, ended - begun


# ---- shapes: references a receipt's evidence can hang on the command

def records(s: Any, fields: Callable[[int], dict[str, Any]]) -> Callable[[int], list[dict[str, Any]]]:
    """Evidence records, each its own, with these fields."""
    one = s.catalog().draft("deep", targets=[importlib.import_module("TestsU4.candidates").target("deep", 1)]).evidence[0]
    payload, staged = s.w.oracle.objects[("evidence", one["sha256"])], list[dict[str, Any]]()

    def make(count: int) -> list[dict[str, Any]]:
        while len(staged) < count:
            staged.append(s.w.stage_record("evidence", {**payload, "at_ms": len(staged), **fields(len(staged))}))
        return staged[:count]
    return make


def distinct(s: Any) -> Callable[[int], list[dict[str, Any]]]:
    return records(s, lambda _: {})


def same(s: Any) -> Callable[[int], list[dict[str, Any]]]:
    """One record, named again and again: the check looks each name up."""
    one = distinct(s)(1)[0]
    return lambda count: [one] * count


def large(s: Any) -> Callable[[int], list[dict[str, Any]]]:
    """One large export under every record, as an admission of many targets names it: hashed for each name, it would take minutes."""
    export = s.w.stage_blob(b"\x01" * EXPORT)
    return records(s, lambda _: {"solution_export": export})


def absent(s: Any) -> Callable[[int], list[dict[str, Any]]]:
    """Exports nobody has brought: a ticket passes them, each at the longest length that a name of it claims."""
    def lost(number: int) -> dict[str, Any]:
        return {"sha256": hashlib.sha256(b"lost %d" % number).hexdigest(), "bytes": 1}
    return records(s, lambda number: {"challenge_export": lost(2 * number), "solution_export": lost(2 * number + 1)})


def stored(s: Any) -> Callable[[int], list[dict[str, Any]]]:
    """Row revisions that the store holds: each brings its origin, its request, that one's content + blobs."""
    s.cheap = False

    def make(count: int) -> list[dict[str, Any]]:
        while len(s.rows) < count:
            s.refill()
            s.batch([s.said(f"stored {len(s.rows) + i}") for i in range(min(64, count - len(s.rows)))])
        return [row["record"] for row in s.rows[:count]]
    return make


SHAPES = {"distinct": distinct, "same": same, "large": large, "absent": absent, "stored": stored}
STREAMS = {"stored": {"name": "changes"}}  # what the directory leaf of a shape says it lists, else evidence
STEEPER = 1.15  # a frame's instructions a reference at the larger limit over those at the smaller: the walks are linear


def run(ctx: Any, exe: Path, shape: str, limit: int, each: dict[str, list[float]]) -> bool:
    """One shape at one limit; `each` = its frames' instructions a reference, ticket | batch, a limit after the other."""
    s = work.Scene(ctx, exe, False, False, {"tail_operations": ctx.oracle.MAX, "batch_retained_bytes": limit}, "pure")
    meter = grade.Meter(s.session.process.pid)
    try:
        s.catalog()
        make = SHAPES[shape](s)

        def admission(count: int) -> dict[str, Any]:
            refs = make(count)
            return s.evidence(s.leaf([refs[i:i + SEGMENT] for i in range(0, count, SEGMENT)], STREAMS.get(shape)))[0]

        def asked(command: dict[str, Any]) -> tuple[str, float, int]:
            s.serial += 1
            ticket = format(1 << 91 | s.serial, "032x")
            said, cost, count = timed(s, meter, {"op": "enqueue", "ticket": ticket, "command": command})
            if said == "pending":
                s.frame({"op": "drain"})
                s.frame({"op": "release-completion", "ticket": ticket})
            return said, cost, count

        fits, over = 0, 0  # references: the largest size admitted, the smallest refused
        count = 1024
        while not over or over - fits > max(64, fits // 32):
            said, *_ = asked(admission(count))
            fits, over = (count, over) if said == "pending" else (fits, count)
            count = fits * 2 if not over else (fits + over) // 2
            if fits >= SEGMENT * SEGMENT:
                break
        command = admission(fits)
        with tempfile.TemporaryDirectory(prefix="guard.") as place:
            out = str(Path(place) / "out")
            proc = work.observe.attach_program(s.session.process.pid, PROGRAM.replace("EXE", str(exe)), out)
            queued = [asked(command) for _ in range(TIMES)]
            batched = [timed(s, meter, {"op": "batch", "commands": [command]}) for _ in range(TIMES)]
            text, problems = work.observe.detach(proc, out, 1 + 2 * len(CHECKS))
        calls = {name: [round(int(line.split()[1]) / 1e9, 3) for line in text.splitlines() if line.startswith(name + " ")] for name in CHECKS}
        good = (all(said == "pending" for said, *_ in queued) and all(said.startswith("!") for said, *_ in batched) and fits > 0 and not problems
                and all(len(found) >= TIMES for found in calls.values()))
        worst = max((cost for found in calls.values() for cost in found), default=0.0)
        for name, frames in (("ticket", queued), ("batch", batched)):
            each.setdefault(name, []).append(statistics.median(count for *_, count in frames) / max(1, fits))
        steeper = max(times[-1] / times[0] for times in each.values())
        longest = max(cost for _, cost, _ in (*queued, *batched))
        verdict = "pass" if good and max(worst, longest) <= BUDGET and steeper <= STEEPER else "FAIL"
        print(json.dumps({"shape": shape, "limit_mib": limit >> 20, "references": fits, "refused_at": over, "calls_s": calls,
                          "frame_s": [round(cost, 2) for _, cost, _ in (*queued, *batched)], "said": sorted({said for said, *_ in batched}),
                          "worst_s": worst, "steeper": round(steeper, 2), "grade": verdict, **({"problems": problems[:3]} if problems else {})}), flush=True)
        return verdict == "pass"
    finally:
        meter.close()
        s.close()


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(usage=__doc__)
    parser.add_argument("probe", type=Path)
    parser.add_argument("blind", type=Path)
    parser.add_argument("shapes", nargs="*", default=[])
    args = parser.parse_args(argv)
    os.environ["FVAPI_PROBE_BARE"] = "1"
    ctx, failed = work.m4.hp.Ctx(str(args.blind)), 0
    for shape in args.shapes or SHAPES:
        each = dict[str, list[float]]()
        for limit in LIMITS:
            failed += not run(ctx, args.probe.resolve(), shape, limit, each)
    print(f"guard: budget_s={BUDGET} failed={failed}")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
