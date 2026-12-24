#!/usr/bin/env python3
"""The build targets the mutation stages name, for the gate's lean-build stage."""

import importlib.util
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent.parent
SPEC = importlib.util.spec_from_file_location("mutation_key", ROOT / "tools/mutation-key.py")
if SPEC is None or SPEC.loader is None:
    raise ValueError("mutation registry loader unavailable")
K = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(K)

if __name__ == "__main__":
    try:
        print("\n".join(sorted({target for stage in K.load_stages(ROOT).values() for target in stage["targets"]})))
    except (ValueError, KeyError, OSError) as error:
        print(f"mutation-targets: {error}", file=sys.stderr)
        raise SystemExit(2) from error
