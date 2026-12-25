#!/usr/bin/env python3
"""E-A38 named bad variants; compile, observe the intended failure, restore exact source + green."""

from __future__ import annotations

import argparse
import hashlib
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[3]
CATALOG = '  | "catalog" =>\n    let members := select.catalog root.state caller\n'


def variants() -> dict[str, tuple[str, list[tuple[str, str]], str, str]]:
    return {
        "ignored": ("Fvapi/Store/Read.lean", [(CATALOG,
            '  | "catalog" =>\n    let members := structuralCollectionSelector.catalog root.state caller\n')],
            "snapshot-smoke.py", "catalog.selector_order: FAIL"),
        "reversed": ("Fvapi/Store/Read.lean", [(CATALOG,
            '  | "catalog" =>\n    let members := (select.catalog root.state caller).reverse\n')],
            "snapshot-smoke.py", "catalog.selector_order: FAIL"),
        "omitted": ("Fvapi/Store/Read.lean", [(CATALOG,
            '  | "catalog" =>\n    let members := (select.catalog root.state caller).drop 1\n')],
            "snapshot-smoke.py", "catalog.callbacks: FAIL"),
        "duplicate": ("Fvapi/Store/Read.lean", [(CATALOG,
            '  | "catalog" =>\n    let original := select.catalog root.state caller\n'
            '    let members := original ++ original.take 1\n')],
            "snapshot-smoke.py", "catalog.forward: unexpected error"),
        "bridge-arguments": ("FvapiSpec/StoreModel.lean", [(
            "(value.keyMatches (fromState state) caller (fromKeys keys) name).map toEntryId",
            "(value.keyMatches (fromState state) name (fromKeys keys) caller).map toEntryId"), (
            "(value.keyMatches (toState state) caller (toKeys keys) name).map fromEntryId",
            "(value.keyMatches (toState state) name (toKeys keys) caller).map fromEntryId")],
            "snapshot-smoke.py", "bridge.key_arguments: FAIL"),
        # Before the backend split: continuations take the model (modelPage) or pure path.
        "latest-root": ("Fvapi/Store/DevRuntime.lean", [(
            "  if state.model.isSome then\n    return ← modelPage state config operation header",
            "  let state := if continuing then { state with reads := { state.reads with\n"
            "    collections := state.reads.collections.map fun bound => { bound with root } } }\n"
            "    else state\n"
            "  if state.model.isSome then\n    return ← modelPage state config operation header")],
            "snapshot-live-root.py", "AssertionError: ('snapshot-live-root',"),
        "reselect": ("Fvapi/Store/Collections.lean", [(
            "  return page pin.items position limit budget encodedSize\n",
            "  let items := if handle.isSome then\n"
            "      match pin.data with\n"
            "      | none => []\n"
            "      | some snapshot =>\n"
            "        (structuralCollectionSelector.catalog snapshot.state pin.query.caller).filterMap\n"
            "          fun identity =>\n"
            "            let reference := snapshot.address (.entry identity)\n"
            "            (snapshot.world.records reference).map fun payload =>\n"
            '              Value.object [("record", refValue reference), ("payload", payload)]\n'
            "    else pin.items\n"
            "  return page items position limit budget encodedSize\n")],
            "snapshot-smoke.py", "pin.captured_order: FAIL"),
    }


def run(command: list[str]) -> subprocess.CompletedProcess[str]:
    return subprocess.run(command, cwd=ROOT, capture_output=True, text=True, check=False)


def control(script: str) -> subprocess.CompletedProcess[str]:
    return run([sys.executable, "-I", str(ROOT / "tests/store/model" / script)])


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("name", choices=["all", *variants()])
    args = parser.parse_args()
    selected = list(variants()) if args.name == "all" else [args.name]
    build = ["lake", "build", "fvapi", "fvapi-store-snapshot-smoke"]
    for name in selected:
        relative, replacements, script, expected = variants()[name]
        target = (ROOT / relative).resolve()
        original = target.read_bytes()
        digest = hashlib.sha256(original).hexdigest()
        source = original.decode()
        for before, after in replacements:
            assert source.count(before) == 1, (name, "anchor count", source.count(before))
            source = source.replace(before, after, 1)
        fired = False
        try:
            target.write_text(source)
            compiled = run(build)
            assert compiled.returncode == 0, (name, "plant must compile", compiled.stdout, compiled.stderr)
            result = control(script)
            output = result.stdout + result.stderr
            assert result.returncode != 0 and expected in output, (
                name, "named behavioral control did not fire", result.returncode, output)
            fired = True
            print(f"snapshot-plant: {name}: FIRED rc={result.returncode} {expected}", flush=True)
        finally:
            target.write_bytes(original)
            assert hashlib.sha256(target.read_bytes()).hexdigest() == digest, (name, "restoration")
        assert fired
        restored = run(build)
        assert restored.returncode == 0, (name, "restored build", restored.stdout, restored.stderr)
        passed = control(script)
        assert passed.returncode == 0, (name, "restored control", passed.stdout, passed.stderr)
        print(f"snapshot-plant: {name}: RESTORED sha256={digest} rc=0", flush=True)


if __name__ == "__main__":
    main()
