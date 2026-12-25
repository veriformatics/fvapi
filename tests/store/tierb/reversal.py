#!/usr/bin/env python3
"""U4A Tier B reversal gate R-a + R-b (`docs/contracts/U4A-tierb.md`): BASE + NEW = StatementClosure.lean manifests
(`root`/`decl` rows, keyed by full constant name); APPROVED = TSV `name<TAB>equivalence theorem<TAB>reason[<TAB>pin]` (# comments;
the last row per name binds). R-a: a base root missing from NEW, or a changed / removed / added closure declaration (kind, type
hash or body hash) without an APPROVED row, or whose row's pin (`kind:typehash:bodyhash` of the approved NEW declaration, or
`removed`) differs from NEW: a name-only approval would pass a later re-change unflagged (SW-N22: 14 such names).
R-b (`--spec SUMS`): a file under FvapiSpec/Store/ whose bytes differ from SUMS (`sha256sum` listing at the base,
`spec-base.sha256`), missing, or absent from SUMS (run from the repo root; no git needed).
R-c (`--census CBASE CNEW`): a StateCensus.lean row (holder of `Fvapi.Store.State` or a State-shaped `repr`) in CNEW
but not in CBASE whose type has no APPROVED row (CBASE = `census-base.tsv`, the M3 allowlist).
Usage: reversal.py BASE NEW APPROVED [--spec SUMS] [--census CBASE CNEW]. rc 0 = no finding; 1 = findings (listed);
2 = usage.
Approved theorems must still exist + pass the axiom audit: a separate check (AxiomAudit `+Name`)."""
from __future__ import annotations

import hashlib
import sys
from pathlib import Path


def manifest(path: str) -> tuple[dict[str, str], dict[str, tuple[str, str, str]]]:
    roots: dict[str, str] = {}
    decls: dict[str, tuple[str, str, str]] = {}
    for line in Path(path).read_text().splitlines():
        cells = line.split("\t")
        if cells[0] == "root" and len(cells) == 3:
            roots[cells[1]] = cells[2]
        elif cells[0] == "decl" and len(cells) == 6:
            decls[cells[1]] = (cells[2], cells[3], cells[4])
    return roots, decls


def approved(path: str) -> dict[str, tuple[str, str | None]]:
    rows: dict[str, tuple[str, str | None]] = {}
    for line in Path(path).read_text().splitlines():
        if line.strip() and not line.startswith("#"):
            cells = line.split("\t")
            if len(cells) >= 2 and cells[1].strip():
                pin = cells[3].strip() if len(cells) >= 4 and cells[3].strip() else None
                rows[cells[0]] = (cells[1], pin)
    return rows


def pin_of(new: dict[str, tuple[str, str, str]], name: str) -> str:
    return ":".join(new[name]) if name in new else "removed"


def main(argv: list[str]) -> int:
    opts: dict[str, list[str]] = {}
    rest = argv[3:]
    while rest:
        flag, n = rest[0], {"--spec": 1, "--census": 2}.get(rest[0], -1)
        if n < 0 or len(rest) < n + 1 or flag in opts:
            print(__doc__, file=sys.stderr)
            return 2
        opts[flag], rest = rest[1:n + 1], rest[n + 1:]
    if len(argv) < 3:
        print(__doc__, file=sys.stderr)
        return 2
    base_roots, base = manifest(argv[0])
    new_roots, new = manifest(argv[1])
    ok = approved(argv[2])
    if not base_roots or not base:
        print("reversal: empty base manifest", file=sys.stderr)
        return 2
    findings: list[str] = []
    findings += [f"R-a missing root {r}" for r in base_roots if new_roots.get(r) != "found"]
    changed = sorted(n for n in base.keys() & new.keys() if base[n] != new[n])
    removed = sorted(base.keys() - new.keys())
    added = sorted(new.keys() - base.keys())
    for what, names in (("changed", changed), ("removed", removed), ("added", added)):
        for n in names:
            if n not in ok:
                findings.append(f"R-a {what} {n} (no approved equivalence)")
                continue
            theorem, pin = ok[n]
            now = pin_of(new, n)
            if pin is not None and pin != now:
                findings.append(f"R-a {what} {n} (stale approval: pinned {pin}, now {now})")
            else:
                print(f"approved {what} {n} via {theorem}")
    if "--spec" in opts:
        sums: dict[str, str] = {}
        for line in Path(opts["--spec"][0]).read_text().splitlines():
            if line.strip():
                digest, path = line.split(None, 1)
                sums[path] = digest
        if not sums:
            findings.append("R-b empty spec sums")
        for path, want in sorted(sums.items()):
            f = Path(path)
            got = hashlib.sha256(f.read_bytes()).hexdigest() if f.is_file() else "missing"
            if got != want:
                findings.append(f"R-b spec edit {path} ({'missing' if got == 'missing' else 'bytes differ'})")
        findings += [f"R-b spec file added {f}" for f in sorted(str(x) for x in Path("FvapiSpec/Store").rglob("*")
                                                                  if x.is_file()) if f not in sums]
    if "--census" in opts:
        cbase, cnew = (set(Path(f).read_text().splitlines()) for f in opts["--census"])
        if not cbase:
            findings.append("R-c empty census base")
        for row in sorted(cnew - cbase):
            cells = row.split("\t")
            if len(cells) < 2 or cells[1] not in ok:
                findings.append(f"R-c new {row}")
            else:
                print(f"approved census {row} via {ok[cells[1]][0]}")
    for f in findings:
        print(f)
    print(f"reversal base={len(base)} new={len(new)} changed={len(changed)} removed={len(removed)} "
          f"added={len(added)} findings={len(findings)}")
    return 1 if findings else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
