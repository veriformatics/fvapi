#!/usr/bin/env python3
"""A30 local-codec regressions; exact synthetic bodies, real CLI decisions."""

from __future__ import annotations

import argparse
from copy import deepcopy
import json
from pathlib import Path
import subprocess
import time
from typing import Any, TypedDict

MAX = 9007199254740991
TERMS = "provisional: internal evaluation only"
INDICES = ("entries", "entry-heads", "spec", "digest", "subject", "rows", "open-miss", "idempotency")
REPORTED = {
    *(f"P-delivery-receipt-terms-{name}" for name in
      ("low", "high", "nul", "control", "space", "unicode", "nonbmp")),
    "P-row-revision-attempt_count-high",
    "P-admission-receipt-evidence-blocks-high",
    "P-segment-items-0-operation-high",
    "P-history-node-children-0-first-high",
    "P-history-node-children-0-last-high",
    *(f"P-generation-views-{name}-tail_bytes-high" for name in INDICES),
}


class Case(TypedDict):
    id: str
    kind: str
    payload: dict[str, Any]
    expected: str


def load_cases() -> list[Case]:
    data = json.loads(Path(__file__).with_suffix(".json").read_text())
    if data.get("format") != "fvapi.test.store-a30.v1":
        raise ValueError("a30: fixture format")
    cases: list[Case] = data["cases"]
    if len(cases) != len(REPORTED) or {case["id"] for case in cases} != REPORTED:
        raise ValueError("a30: complete unique reported case set required")
    for case in cases:
        if set(case) != {"id", "kind", "payload", "expected"}:
            raise ValueError("a30: fixture fields")
        if not isinstance(case["payload"], dict) or case["expected"] not in {"ok", "corrupt_payload"}:
            raise ValueError("a30: fixture payload/outcome")
    return cases


def controls(cases: list[Case]) -> list[Case]:
    source = {case["id"]: case["payload"] for case in cases}
    result: list[Case] = []

    def add(name: str, kind: str, payload: dict[str, Any], expected: str) -> None:
        result.append({"id": name, "kind": kind, "payload": payload, "expected": expected})

    receipt = deepcopy(source["P-delivery-receipt-terms-low"])
    receipt["terms"] = TERMS
    receipt["offered"][0]["bytes"] = receipt["scope"]["bytes"] = receipt["policy"]["bytes"] = 0
    add("control-zero-blob-refs-local", "delivery-receipt", receipt, "ok")

    row = deepcopy(source["P-row-revision-attempt_count-high"])
    node_ref = {**row["origin"], "kind": "history-node"}
    row["attempt_count"] = row["attempt_events"] = MAX
    row["attempts"] = {"count": MAX, "blocks": MAX, "level": 5, "root": node_ref}
    add("control-max-counts-local", "row-revision", row, "ok")
    for name, count, blocks, level in (
        ("control-head-blocks-over-count", 1, 2, 0),
        ("control-head-level-capacity", 1025, 1025, 0),
        ("control-head-minimal-level", 2, 2, 1),
        ("control-head-level-MAX", 1, 1, MAX),
    ):
        invalid = deepcopy(row)
        invalid["attempt_count"] = 1
        invalid["attempt_events"] = count
        invalid["attempts"] = {"count": count, "blocks": blocks, "level": level, "root": node_ref}
        add(name, "row-revision", invalid, "corrupt_payload")

    history = deepcopy(source["P-history-node-children-0-first-high"])
    history["first"] = history["last"] = MAX
    history["children"][0]["first"] = history["children"][0]["last"] = MAX
    add("control-max-ordinal-local", "history-node", history, "ok")
    edge = history["children"][0]
    for name, ordinals, last in (
        ("control-child-adjacency", (1, 3, 3), 3),
        ("control-child-endpoints", (2, 3), 2),
    ):
        invalid = deepcopy(history)
        invalid.update(first=1, last=last, count=len(ordinals), blocks=len(ordinals))
        invalid["children"] = [{**edge, "first": n, "last": n} for n in ordinals]
        add(name, "history-node", invalid, "corrupt_payload")

    segment = deepcopy(source["P-segment-items-0-operation-high"])
    segment["first"] = segment["last"] = MAX
    add("control-max-operation-local", "segment", segment, "ok")

    genesis = deepcopy(source["P-generation-views-entries-tail_bytes-high"])
    for view in genesis["views"].values():
        view["tail_bytes"] = 0
    checkpoint_ref = {**node_ref, "kind": "index-checkpoint"}
    with_checkpoint = deepcopy(genesis)
    with_checkpoint["views"]["entries"]["checkpoint"] = checkpoint_ref
    add("control-genesis-view-checkpoint", "generation", with_checkpoint, "corrupt_payload")
    nonempty = deepcopy(genesis)
    nonempty.update(number=1, previous={**node_ref, "kind": "generation"}, last_operation=1)
    nonempty["authority"] = {"count": 1, "blocks": 1, "level": 0, "root": node_ref}
    for view in nonempty["views"].values():
        view.update(checkpoint=checkpoint_ref, covered_operation=1, tail_count=0, tail_bytes=0)
    nonempty["views"]["entries"]["tail_bytes"] = 1
    add("control-nongenesis-empty-tail-bytes", "generation", nonempty, "corrupt_payload")
    return result


def run(binary: Path, cases: list[Case]) -> int:
    failed = 0
    timings: list[tuple[float, str]] = []
    start = time.monotonic()
    for case in cases:
        envelope = {"format": "fvapi.store.v1", "kind": case["kind"], "version": 1,
                    "requires": [], "payload": case["payload"]}
        # J4 follows jq: DEL uses a Unicode escape; stdlib JSON leaves it literal.
        encoded = json.dumps(envelope, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
        encoded_bytes = encoded.replace("\x7f", r"\u007f").encode()
        then = time.monotonic()
        process = subprocess.run([str(binary), "dev", "store", "codec", "record", case["kind"]],
                                 input=encoded_bytes, capture_output=True, timeout=30, check=False)
        timings.append((time.monotonic() - then, case["id"]))
        actual = json.loads(process.stdout) if process.returncode == 0 else None
        expected = ({"ok": case["payload"]} if case["expected"] == "ok" else
                    {"error": {"tag": "corrupt", "stage": "payload"}})
        accepted = process.returncode == 0 and actual == expected
        failed += not accepted
        error = actual.get("error", {}) if isinstance(actual, dict) else {}
        tag = "ok" if isinstance(actual, dict) and "ok" in actual else f"{error.get('tag')}:{error.get('stage')}"
        print(f"a30: {case['id']} {'pass' if accepted else 'fail'} actual={tag} rc={process.returncode}")
        if process.returncode != 0:
            print(process.stderr.decode(errors="replace"))
    print(f"a30: cases={len(cases)} pass={len(cases)-failed} fail={failed} seconds={time.monotonic()-start:.3f}")
    print("a30: slowest=" + ",".join(f"{name}:{elapsed:.3f}s" for elapsed, name in sorted(timings, reverse=True)[:3]))
    return int(failed != 0)


def main() -> int:
    parser = argparse.ArgumentParser(description="Run the store local-codec regression cases.")
    parser.add_argument("binary", type=Path, help="Path to the built fvapi executable.")
    parser.add_argument("--reported-only", action="store_true", help="Run only the 20 reported cases.")
    args = parser.parse_args()
    cases = load_cases()
    return run(args.binary.resolve(), cases if args.reported_only else cases + controls(cases))


if __name__ == "__main__":
    raise SystemExit(main())
