#!/usr/bin/env python3
"""The cost cells that U4A left open (docs/contracts/U4A-close.md § 4) + what grades each of them on the packed store: does every row name a
target that exists? usage: python3 -I tests/store/cost/cells.py [FILE], from the repo root; rc 1 = a problem.
FILE (docs/contracts/U4B-cost-cells.tsv) = `cell TAB targets TAB why`, targets joined by "; ":
  grade:work|peak|kept:LABEL   how much a frame grows with the store, LABEL as grade.py prints it
  many:LABEL                   how the work of a batch grows with its commands (grade.py many, LABEL without the size)
  bar:NAME                     a bar of docs/contracts/U4B-cost.md § 1 (bars.py, disk.py)
  guard:SHAPE                  the time of one admission check (guard.py)
  T1:CELL | T3:SCENARIO        the memory rule (tests/store/model/active-work.py | active-terms.py)
  plant:NAME                   a planted defect of this sort that one of those checks reports (grade-plants.sh, active-work-plants.sh)
  theorem:FULL.NAME            states what the cell asks for: the cost, the owner or, where it asks for a result, the result
  runner:PATH                  another committed check
  gone:WHAT                    neither the driver nor the engine runs what the cell bound, or it bound a part of the old way of measuring (what a
                               symbol reaches, how often a call is made, one phase alone); the next targets grade what does its work, if anything
  driver:WHAT                  the test driver alone runs it (its simulated file system, fixtures, forecast, export + import): no service
                               rests on its cost; the next targets = what holds it all the same, if anything
  ruled:NAME                   the user's ruling of this name (.agent/spec.md) takes this cost as it is; the next targets show how much it is
  small:WORDS                  no check would see it + none has to: WORDS = the most that it can cost
  deferred:WORDS               words of its row in .agent/deferred.md"""

import importlib
import re
import subprocess
import sys
from collections.abc import Callable
from pathlib import Path

HERE, CELLS = Path("tests/store/cost"), 440
sys.path.insert(0, str(HERE.resolve()))
grade = importlib.import_module("grade")
KIND, SENT = "|".join([*grade.KINDS, *grade.MORE]), "(batch|enqueue|drain)"
FRAME = rf"(({KIND})/{SENT}|turn/rest|queue/release-completion|stage/(blob|record)|read/(pin|read-object|release)|(first|next) [a-z]+/page)"
MANY = rf"(({'|'.join({*grade.MIX, 'noop', 'same', *grade.ONES})})/{SENT}|queue/release-completion)"


def text(*paths: str) -> str:
    return "\n".join(Path(path).read_text(encoding="utf-8") for path in paths)


def proved(name: str) -> bool:
    last = re.escape(name.rpartition(".")[2])
    return subprocess.run(["git", "grep", "-qE", rf"^(@\[[^]]*\] *)?theorem ([A-Za-z0-9_.]*\.)?{last}( |$)", "--", "FvapiProof", "Fvapi"], check=False).returncode == 0


def planted(name: str) -> bool:
    """A plant has its name from its own line, from the helper named by its first word, or from a loop over its last one."""
    scripts = text("tests/store/cost/grade-plants.sh", "tests/store/model/active-work-plants.sh")
    head, _, last = (re.escape(part) for part in name.rpartition("-"))
    looped = rf'(?ms)^for kind in ([a-z]+ )*{last}\b[^\n]*; do\n  plant "{head}-\$kind" '
    return any(re.search(line, scripts) for line in (rf"(?m)^\s*(plant|fed) {re.escape(name)}\s", rf"(?m)^{re.escape(name.replace('-', ' '))}\s", looped))


HELD: dict[str, Callable[[str], bool]] = {
    "grade": lambda t: bool(re.fullmatch(rf"(work|peak|kept):{FRAME}", t)),
    "many": lambda t: bool(re.fullmatch(MANY, t)),
    "bar": lambda t: f"| {t} |" in text("docs/contracts/U4B-cost.md"),
    "guard": lambda t: f'"{t}"' in text("tests/store/cost/guard.py"),
    "T1": lambda t: f'"{t}"' in text("tests/store/model/active-work.py"),
    "T3": lambda t: f'"{t}"' in text("tests/store/model/active-terms.py"),
    "plant": planted,
    "theorem": proved,
    "runner": lambda t: Path(t.split(" ")[0]).is_file(),
    "gone": lambda t: len(t) > 3,
    "driver": lambda t: len(t) > 3,
    "ruled": lambda t: f"- {t} (user ruling" in text(".agent/spec.md"),
    "small": lambda t: bool(re.search(r"\d", t)),
    "deferred": lambda t: len(t) > 8 and t in text(".agent/deferred.md")}


def main() -> int:
    path = Path(sys.argv[1] if len(sys.argv) > 1 else "docs/contracts/U4B-cost-cells.tsv")
    head, *rows = [line.split("\t") for line in path.read_text(encoding="utf-8").splitlines()]
    bad = [] if head == ["cell", "targets", "why"] else [f"head: {head}"]
    known = dict[str, bool]()
    for number, row in enumerate(rows, 2):
        if len(row) != 3 or not all(cell.strip() for cell in row):
            bad.append(f"line {number}: {len(row)} columns or an empty one")
            continue
        targets = row[1].split("; ")
        for target in targets:
            kind, _, rest = target.partition(":")
            if target not in known:
                known[target] = kind in HELD and HELD[kind](rest)
            if not known[target]:
                bad.append(f"line {number}: {row[0]}: no such target: {target}")
    cells = [row[0] for row in rows]
    bad += [f"{cell}: twice" for cell in sorted({cell for cell in cells if cells.count(cell) > 1})]
    if len(rows) != CELLS:
        bad.append(f"{len(rows)} cells, {CELLS} wanted")
    print(*bad[:60], sep="\n")
    print(f"cost cells: {len(rows)} rows, {len(known)} targets, problems={len(bad)}")
    return bool(bad)


if __name__ == "__main__":
    sys.exit(main())
