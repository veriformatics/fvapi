#!/usr/bin/env python3
"""E-A50 named bad variants: compile, observe the intended control failure, restore exact source."""

from __future__ import annotations

import argparse
import hashlib
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[3]
RUNTIME = "Fvapi/Store/DevRuntime.lean"
SHADOW = """  match ModelOps.continuedEvaluation state program .ids request operation tickets with
  | .error .usage => .ok .noNormalHeader
"""
NORMAL = "  | .ok (some header) => .ok (.normal (headerBytes header))\n"
LIMIT = """    if ModelIO.runDiagnostics.contains name then .ok .noNormalHeader
    else .error (.capability name)
"""
DRAIN = """    | .noNormalHeader =>
      ModelOps.driveEvaluation state program .ids request "drain" tickets (noNormalHeader := true)
"""


def variants() -> dict[str, tuple[str, list[tuple[str, str]], str]]:
    return {
        # Shadow usage escapes into the live dispatch ahead of the real cut (pre-E-A50 behavior).
        "shadow-trap": (RUNTIME, [(SHADOW, SHADOW.replace(
            "=> .ok .noNormalHeader", "=> .error .usage"))],
            "driver EOF: store: invalid_transport"),
        # A normal error header forecast as zero bytes: the exact-H reply guard never refuses.
        "h-zero": (RUNTIME, [(NORMAL, "  | .ok (some _) => .ok (.normal 0)\n")],
                   "normal entropy_unavailable header has no positive size"),
        # Every run predicted header-free: the runtime guard must stop the unreserved normal reply.
        "always-no-normal": (RUNTIME, [(NORMAL, "  | .ok (some _) => .ok .noNormalHeader\n")],
                             "store: unavailable model_forecast_unsound"),
        # A genuine run diagnostic thrown by the forecast ahead of the real cut (E-A50 path).
        "limit-trap": (RUNTIME, [(LIMIT, "    .error (.capability name)\n")],
                       "forecast trapped ahead of the real cut"),
        # A header-free drain treated as a misfit: accepted tickets dropped from the prefix.
        "drain-drop": (RUNTIME, [(DRAIN, """    | .noNormalHeader =>
      modelDrainPrefix fuel state config root request selected.dropLast
""")], "store: unavailable accepted_reply_reservation"),
    }


def run(command: list[str]) -> subprocess.CompletedProcess[str]:
    return subprocess.run(command, cwd=ROOT, capture_output=True, text=True, check=False)


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("name", choices=["all", *variants()])
    args = parser.parse_args()
    selected = list(variants()) if args.name == "all" else [args.name]
    control = [sys.executable, "-I", str(ROOT / "tests/store/model/no-normal-forecast.py")]
    for name in selected:
        relative, replacements, expected = variants()[name]
        target = ROOT / relative
        original = target.read_bytes()
        digest = hashlib.sha256(original).hexdigest()
        source = original.decode()
        for before, after in replacements:
            assert source.count(before) == 1, (name, "anchor count", source.count(before))
            source = source.replace(before, after, 1)
        try:
            target.write_text(source)
            compiled = run(["lake", "build", "fvapi"])
            assert compiled.returncode == 0, (name, "plant must compile", compiled.stdout[-2000:])
            result = run(control)
            output = result.stdout + result.stderr
            assert result.returncode != 0 and expected in output, (
                name, "named control did not fire", result.returncode, output[-2000:])
            print(f"forecast-plant: {name}: FIRED rc={result.returncode} {expected}", flush=True)
        finally:
            target.write_bytes(original)
            assert hashlib.sha256(target.read_bytes()).hexdigest() == digest
    restored = run(["lake", "build", "fvapi"])
    assert restored.returncode == 0, restored.stdout[-2000:]
    clean = run(control)
    assert clean.returncode == 0, (clean.stdout + clean.stderr)[-2000:]
    print(f"forecast-plants: {len(selected)} fired, restored control PASS", flush=True)


if __name__ == "__main__":
    main()
