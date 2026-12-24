#!/usr/bin/env python3
"""A probe catalog that fails after it printed valid names fails the gate's probe run."""

import argparse
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--revision", help="unfixed probe registry for the red control")
    args = parser.parse_args()
    source = subprocess.check_output(["git", "show", args.revision + ":tools/gate-probe.sh"], cwd=ROOT).decode() \
        if args.revision else (ROOT / "tools/gate-probe.sh").read_text()
    start = source.index("    mutation_names=")
    block = source[start:source.index("    first=$((n + 1))", start)]
    with tempfile.TemporaryDirectory(prefix="mutation-probe-registry-") as temporary:
        root = Path(temporary)
        (root / "tools").mkdir()
        catalog, script = root / "tools/mutation-probe.py", root / "inventory.sh"
        script.write_text("#!/usr/bin/env bash\nset -uo pipefail\n" + block + "printf 'inventory-ready\\n'\n")
        clean = 'print("positive-probe")\n'
        for text, want in ((clean, 0), (clean + "raise SystemExit(2)\n", 2), ("", 2), (clean, 0)):
            catalog.write_text(text)
            result = subprocess.run(["bash", str(script)], cwd=root, capture_output=True, text=True)
            if result.returncode != want or want and "mutation probes unavailable" not in result.stderr:
                raise SystemExit(f"catalog {text!r}: rc {result.returncode}, wanted {want}: {result.stderr}")
    print("mutation-probe-registry: a catalog that fails or is empty is refused; clean + restored pass")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
