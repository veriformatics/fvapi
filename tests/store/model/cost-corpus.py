#!/usr/bin/env python3
"""E-A40 record corpus: the store image an admission session leaves (`admission-smoke.py`
`run_fixture(export=True)`), every regular file written under OUT (default `.lake/cost-corpus`,
which survives `tools/vflab-run`'s workspace reset) at its store path; prints the file count.
"""

from __future__ import annotations

import runpy
import sys
from pathlib import Path

ADMISSION = runpy.run_path(str(Path(__file__).with_name("admission-smoke.py")))


def main() -> int:
    out = Path(sys.argv[1] if len(sys.argv) > 1 else ".lake/cost-corpus")
    captured = ADMISSION["run_fixture"](True)
    if captured is None:
        print("cost-corpus: no export")
        return 1
    fixture, blobs = captured
    count = 0
    for node in fixture["nodes"]:
        if node["kind"] != "regular":
            continue
        target = out / node["path"].lstrip("/")
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(blobs[node["data"]])
        count += 1
    print(f"cost-corpus: {count} files under {out}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
