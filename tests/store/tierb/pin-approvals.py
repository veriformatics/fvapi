#!/usr/bin/env python3
"""Pin every APPROVED name's binding (last) row to its declaration in NEW (`kind:typehash:bodyhash`, or `removed`), in place:
reversal.py then flags any later change to an approved declaration as a stale approval. Rows already pinned keep their pin
unless --repin. Usage: pin-approvals.py NEW APPROVED [--repin]; prints the count of rows pinned. rc 0 | 2 = usage."""
from __future__ import annotations

import sys
from pathlib import Path


def main(argv: list[str]) -> int:
    if len(argv) < 2:
        print(__doc__, file=sys.stderr)
        return 2
    new: dict[str, tuple[str, str, str]] = {}
    for line in Path(argv[0]).read_text().splitlines():
        cells = line.split("\t")
        if cells[0] == "decl" and len(cells) == 6:
            new[cells[1]] = (cells[2], cells[3], cells[4])
    if not new:
        print("pin-approvals: empty NEW manifest", file=sys.stderr)
        return 2
    repin = "--repin" in argv[2:]
    lines = Path(argv[1]).read_text().splitlines()
    last: dict[str, int] = {}
    for i, line in enumerate(lines):
        cells = line.split("\t")
        if line.strip() and not line.startswith("#") and len(cells) >= 2 and cells[1].strip():
            last[cells[0]] = i
    count = 0
    for name, i in last.items():
        cells = lines[i].split("\t")
        if len(cells) >= 4 and cells[3].strip() and not repin:
            continue
        pin = ":".join(new[name]) if name in new else "removed"
        lines[i] = "\t".join(cells[:3] + [pin])
        count += 1
    Path(argv[1]).write_text("\n".join(lines) + "\n")
    print(f"pin-approvals pinned={count} names={len(last)}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
