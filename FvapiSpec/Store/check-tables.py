#!/usr/bin/env python3
"""U4 review-1 structural table controls; semantic adequacy stays a review judgment."""

import argparse
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[2]
OPS = {
    "configure", "clock", "init", "open", "recover", "close", "stage", "apply", "batch",
    "enqueue", "drain", "cancel", "completion", "release-completion", "pin", "release",
    "read", "page", "read-object", "faults", "cut", "crash", "continue", "observe", "export", "import", "counter",
}
COLLECTIONS = {
    "entries", "entry-heads", "spec", "digest", "subject", "rows_index", "open-miss",
    "idempotency", "requests", "changes", "catalog", "rows", "answers", "attempts",
    "other_matches", "key_matches",
}


def strings(text):
    return re.findall(r'"([^"\n]*)"', text)


def section(text, start, end):
    return text.split(start, 1)[1].split(end, 1)[0] if start in text and end in text else ""


def validate(text):
    failures = []
    source = (ROOT / "FvapiSpec/Store/Payloads.lean").read_text()
    aliases = next((line for line in text.splitlines() if line.startswith("| P00h aliases |")), "")
    for alias, definition in (("route", "routeNames"), ("kernel", "kernelNames"), ("outcome", "outcomeNames")):
        declared = re.search(rf"`{alias}=([^`]+)`", aliases)
        expected = re.search(rf"def {definition} : List String := (\[.*?\])", source, re.S)
        if not declared or not expected or strings(declared.group(1)) != strings(expected.group(1)):
            failures.append(f"F01:{alias}_registry")
    tags = next((line for line in text.splitlines() if line.startswith("| C12 tags |")), "")
    if strings(tags) != re.findall(r'branch "([a-z-]+)"', source):
        failures.append("F01:effect_tags")
    ops = section(text, "### V11 Closed run-op results", "### V12 Collection/filter/item/context registry")
    actual_ops = set()
    for line in ops.splitlines():
        if line.startswith("| ") and not line.startswith("| op |"):
            actual_ops.update(item.strip() for item in line.split("|", 2)[1].split(","))
    if actual_ops != OPS:
        failures.append("F02:closed_ops")
    collections = section(text, "### V12 Collection/filter/item/context registry", "### V13 Exact page results + binding")
    actual_collections = {
        line.split("|", 2)[1].strip() for line in collections.splitlines()
        if line.startswith("| ") and not line.startswith("| collection literal |")
    }
    if actual_collections != COLLECTIONS:
        failures.append("F02:collections")
    for token in ("internal_page =", "cursor_page   =", "change_page   =", "before.<syscall_tag>",
                  "after.<syscall_tag>", "model_windows =", "call_result =", "inode_image =",
                  "owner_collection", "next_position", "collection_id", "observation_limit"):
        if token not in text:
            failures.append(f"F02:missing:{token}")
    cut = next((line for line in ops.splitlines() if line.startswith("| cut |")), "")
    crash = next((line for line in ops.splitlines() if line.startswith("| crash |")), "")
    if "persistence:V06a" in cut or "persistence:V06a" not in crash:
        failures.append("F02:cut_lookahead")
    for token in ("### V16 Constructive pause", "stopped_reply =", "V16_pending =", "stop_id:P", "image?:id128"):
        if token not in text:
            failures.append(f"F02:handoff:{token}")
    bound = next((line for line in text.splitlines() if line.startswith("| P00f |")), "")
    for token in ("id128=34", "sha256=66", "profile_id=73", "rc≤11"):
        if token not in bound:
            failures.append(f"R01:missing:{token}")
    for token in ("idempotency mismatch→400 `malformed`", "idempotency_key reused with a different request"):
        if token not in text:
            failures.append("F03:idempotency_mapping")
    return failures


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--tables", default=str(ROOT / "docs/contracts/U4-tables.md"))
    parser.add_argument("--probe", action="store_true")
    args = parser.parse_args()
    text = sys.stdin.read() if args.tables == "-" else Path(args.tables).read_text()
    failures = validate(text)
    if failures:
        print("\n".join(failures))
        return 1
    if args.probe:
        probes = {
            "F01:effect_tags": text.replace('"request-created"', '"request-created-bad"'),
            "F02:closed_ops": text.replace("| pin |", "| pin-missing |"),
            "F02:collections": text.replace("| other_matches |", "| other_matches-missing |"),
            "F02:missing:before.<syscall_tag>": text.replace("before.<syscall_tag>", "before-MISSING"),
            "R01:missing:sha256=66": text.replace("sha256=66", "sha256=386"),
            "F02:cut_lookahead": text.replace("`hook:V14,occurrence:P,role?:V14_role`", "`hook:V14,occurrence:P,role?:V14_role,persistence:V06a`"),
            "F02:handoff:stopped_reply =": text.replace("stopped_reply =", "MISSING_STOP ="),
        }
        for expected, bad in probes.items():
            if expected not in validate(bad):
                print(f"probe did not fire: {expected}")
                return 1
        print(f"table probes: {len(probes)} fired; restoration passed")
    print("U4 tables: registries/ops/collections/hooks/windows/bounds PASS")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
