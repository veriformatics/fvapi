#!/usr/bin/env python3
"""Drive the compiled snapshot library on the model writer's exported admitted bytes."""

from __future__ import annotations

import runpy
import subprocess
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
HERE = Path(__file__).parent
HELPERS = runpy.run_path(str(HERE / "handoff-smoke.py"))
ADMISSION = runpy.run_path(str(HERE / "admission-smoke.py"))


def main() -> None:
    started = time.monotonic()
    fixture, attachments = ADMISSION["run_fixture"](True)
    packet = HELPERS["encode_frame"]({"op": "import", **fixture}, attachments)
    result = subprocess.run([str(ROOT / ".lake/build/bin/fvapi-store-snapshot-smoke")],
        input=packet, capture_output=True, timeout=120, check=False)
    assert result.returncode == 0, (result.returncode, result.stdout.decode(), result.stderr.decode())
    assert result.stderr == b"", result.stderr
    output = result.stdout.decode()
    assert "store-snapshot: catalog.callbacks: PASS" in output
    assert "store-snapshot: rows.callbacks: PASS" in output
    assert "store-snapshot: expiry.before_capacity: PASS" in output
    print(output, end="")
    print(f"store-snapshot: controls={output.count(': PASS')} wall={time.monotonic() - started:.3f}s")


if __name__ == "__main__":
    main()
