"""Validate complete missing-Store red credit against the current blind inventory."""

from __future__ import annotations

import argparse
import copy
import gzip
import hashlib
import json
import sys
from collections import Counter
from pathlib import Path
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from TestsU4.suite import inventory
from TestsU4.transport import Case, Failure, check, equal

BASE = "a8e16bd981468017b74514cbd44829ee7889b254"


def records(path: Path) -> tuple[bytes, list[dict[str, Any]]]:
    with gzip.open(path, "rb") as stream:
        raw = stream.read()
    return raw, [json.loads(line) for line in raw.splitlines()]


def validate(rows: list[dict[str, Any]], cases: list[Case], baseline: list[dict[str, Any]], revision: str) -> dict[str, Any]:
    expected = {case.ident: case for case in cases}
    ids = [row["id"] for row in rows]
    prior = [row["id"] for row in baseline]
    equal(len(ids), len(set(ids)), "one red record per current case")
    equal(len(prior), len(set(prior)), "baseline ids are unique")
    equal(set(ids), set(expected), "red evidence covers the exact current inventory")
    check(bool(prior) and set(prior) <= set(ids), "every original case id is retained")
    for old in baseline:
        case = expected[old["id"]]
        equal((old["row"], old["source"], old["slow"]), (case.row, case.source, case.slow), "every prior grading row/source/slow value is retained")
    for row in rows:
        case = expected[row["id"]]
        equal((row["row"], row["source"], row["slow"]), (case.row, case.source, case.slow), "record identifies its current grading case")
        equal((row["revision"], row["status"], row["suite_rc"]), (revision, "fail", 1), "observed assertion-red on the exact pre-Store revision")
        check(bool(row["reproduce"]) and bool(row["detail"]), "per-case reproduction command + failure output")
        check(bool(row["invocations"]), "every case called the actual package boundary")
        for invocation in row["invocations"]:
            check(" dev store " in invocation["command"], "actual Store command recorded")
            equal(invocation["rc"], 2, "pre-Store driver rejects the absent CLI")
            equal(invocation["stdout_bytes"], 0, "absent CLI produces no protocol")
            equal(invocation["stdout_sha256"], hashlib.sha256(b"").hexdigest(), "empty protocol digest")
            check(bool(invocation["stderr"]), "positive usage diagnostic accompanies rc2")
            check(type(invocation["stdin_bytes"]) is int and invocation["stdin_bytes"] >= 0, "exact command input byte count")
            digest = invocation["stdin_sha256"]
            check(isinstance(digest, str) and len(digest) == 64 and all(c in "0123456789abcdef" for c in digest), "input digest recorded")
    return {"cases": len(rows), "baseline": len(prior), "retained": len(set(prior) & set(ids)),
            "new": sorted(set(ids) - set(prior)), "rows": dict(sorted(Counter(row["row"] for row in rows).items())),
            "statuses": dict(Counter(row["status"] for row in rows)), "revision": revision}


def controls() -> None:
    case = Case("positive-control", "T1", "P00", lambda _h: None)
    row: dict[str, Any] = {"id": case.ident, "row": case.row, "source": case.source, "slow": False, "revision": BASE,
           "status": "fail", "suite_rc": 1, "reproduce": "one command", "detail": "driver rc2",
           "invocations": [{"command": "fvapi dev store codec current", "rc": 2, "stdout_bytes": 0,
                            "stdout_sha256": hashlib.sha256(b"").hexdigest(), "stderr": "usage", "stdin_bytes": 0,
                            "stdin_sha256": hashlib.sha256(b"").hexdigest()}]}
    equal(validate([row], [case], [row], BASE)["cases"], 1, "evidence validator positive control")
    variants = [[], [row, row]]
    for field, value in (("status", "pass"), ("revision", "another"), ("invocations", []), ("source", "wrong contract")):
        bad = copy.deepcopy(row)
        bad[field] = value
        variants.append([bad])
    for bad_rows in variants:
        try:
            validate(bad_rows, [case], [row], BASE)
        except Failure:
            continue
        raise Failure("evidence validator accepted planted missing/duplicate/uncredited/wrong-source record")
    changed_baseline = {**row, "slow": True}
    try:
        validate([row], [case], [changed_baseline], BASE)
    except Failure:
        pass
    else:
        raise Failure("evidence validator accepted changed prior grading metadata")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("path", type=Path, nargs="?")
    parser.add_argument("--baseline", type=Path)
    parser.add_argument("--revision", default=BASE)
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()
    controls()
    if args.self_test:
        print("EVIDENCE controls=pass planted_failures=7")
        return
    if args.path is None or args.baseline is None:
        parser.error("path + --baseline required")
    raw, current = records(args.path)
    _, prior = records(args.baseline)
    result = validate(current, inventory(), prior, args.revision)
    result.update(raw_bytes=len(raw), raw_sha256=hashlib.sha256(raw).hexdigest(),
                  gzip_bytes=args.path.stat().st_size, gzip_sha256=hashlib.sha256(args.path.read_bytes()).hexdigest())
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
