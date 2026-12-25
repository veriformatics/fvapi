#!/usr/bin/env python3
"""M4 §9 R14 (g) ARMPLANT recipe: both allocators evaluate membership only for the sentinel candidate `f`×32 (valid
lowercase hex, outside the fixture tape, oracle ids 1…1024), so U = `allocatedHas` + B = `allocatedHas___boxed` stay
compiled + reachable (the closure + the answer-draw lambda unchanged) yet are never entered on the fixtures; replies
are unchanged while the tape draws no collision.
  m4-armplant.py apply ROOT — edit ROOT's Fvapi/Store/{Allocation,EntropyDemand}.lean in place (rc 1 unless each
    anchor occurs exactly once); check ROOT — rc 0 iff both files carry the gate.
Build the plant with `lake build fvapi` alone: FvapiProof's allocator proofs do not hold for it. Restore = the
tree's own files (git checkout), then the rebuilt driver must hash to the clean arm's."""

from __future__ import annotations

import sys
from pathlib import Path

SENTINEL = "f" * 32
EDITS = {"Fvapi/Store/Allocation.lean": "    else if used candidate then\n",
         "Fvapi/Store/EntropyDemand.lean": "      else if used candidate then\n"}


def gated(anchor: str) -> str:
    return anchor.replace("if used candidate", f'if candidate == "{SENTINEL}" && used candidate')


def main(argv: list[str]) -> int:
    if len(argv) != 2 or argv[0] not in ("apply", "check"):
        print(__doc__, file=sys.stderr)
        return 2
    root, bad = Path(argv[1]), 0
    for rel, anchor in EDITS.items():
        path = root / rel
        text = path.read_text(encoding="utf-8")
        if argv[0] == "check":
            ok = text.count(gated(anchor)) == 1 and text.count(anchor) == 0
        else:
            ok = text.count(anchor) == 1
            if ok:
                path.write_text(text.replace(anchor, gated(anchor)), encoding="utf-8")
        print(f"armplant {argv[0]} {rel} {'ok' if ok else 'FAIL'}")
        bad += not ok
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
