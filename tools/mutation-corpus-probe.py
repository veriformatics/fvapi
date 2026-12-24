#!/usr/bin/env python3
"""P7 corpus cache controls: byte poison fails; input edit gets a new generated corpus."""

import argparse
import importlib.util
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent.parent


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", choices=("poison", "stale"))
    args = parser.parse_args()
    spec = importlib.util.spec_from_file_location("fvapi_mutation_corpus", ROOT / "tools/mutation-corpus.py")
    if spec is None or spec.loader is None:
        raise ValueError("corpus helper unavailable")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    before = module.prepare()
    if (ROOT / ".planted").exists():
        if args.case == "poison":
            path = before / "json.tsv"
            path.write_bytes(path.read_bytes() + b"poison\n")
        else:
            path = ROOT / "TestsU3/corpus.py"
            path.write_bytes(path.read_bytes() + b"\n# mutation cache input control\n")
    after = module.prepare()
    if before != after:
        print("mutation-corpus: corpus input key changed; rebuilt + validated")
        return 1
    print("mutation-corpus: current content key + four output hashes valid")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, ValueError) as error:
        print(f"mutation-corpus: {error}", file=sys.stderr)
        sys.exit(1)
