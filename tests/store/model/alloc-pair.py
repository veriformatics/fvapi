"""Pair `alloc-observe.sh` windows with a probe's rows and grade each row's model charge.

Usage: alloc-pair.py LOG PREFIX. A row = a LOG line starting with PREFIX that carries
`heartbeats=` (it consumed one window, in order); `model=O/X/B` = the charge's ctor objects,
other allocations, bytes. Observed: ctor objects = `small` count, others = Σ mimalloc + libc
entry counts, bytes = small bytes + Σ their bytes. Exit 1 when a modelled row is unsound (any
observed column above its model), a row's heartbeat delta differs from its window's `small`
count (allocator routing left the observed partition: e.g. a constructor above mimalloc's small
size reaches `mi_malloc` with a heartbeat), the row and window counts differ, no row was
written, or the probe did not exit 0 (`alloc-exit`: a crashed probe leaves rows unwritten).
A row's optional `bound=O/X/B` (an analyzer-side bound) must cover its model in every column; its
bound/observed ratios (objects, bytes) are printed per row and summarized (E-A40 2a criterion ii).
"""

import re
import sys


def main() -> int:
    log, prefix = sys.argv[1], sys.argv[2]
    windows: list[tuple[int, int, int, int]] = []
    rows: list[str] = []
    exits: list[int] = []
    with open(log) as handle:
        for line in handle:
            if line.startswith("alloc-window "):
                small = re.search(r"small=(\d+)/(\d+)", line)
                if small is None:
                    raise SystemExit(f"alloc-pair: no small column: {line.strip()}")
                mi = [(int(c), int(b))
                      for c, b in re.findall(r" (?:mi|libc)_\w+=(\d+)/(\d+)", line)]
                windows.append((int(small[1]), int(small[2]), sum(c for c, _ in mi),
                                sum(b for _, b in mi)))
            elif line.startswith("alloc-exit "):
                exits.append(int(line.split()[1]))
            elif line.startswith(prefix) and "heartbeats=" in line:
                rows.append(line.strip())
    if exits != [0]:
        print(f"alloc-pair: probe exit statuses {exits} (expected [0]: a crashed or killed probe"
              " leaves rows unwritten)")
        return 1
    if not rows:
        print("alloc-pair: no rows")
        return 1
    if len(rows) != len(windows):
        print(f"alloc-pair: {len(rows)} rows vs {len(windows)} windows")
        return 1
    unsound = 0
    ratios: list[tuple[float, float, str]] = []
    for row, (small, small_bytes, others, other_bytes) in zip(rows, windows, strict=True):
        label = row[len(prefix):].split(" heartbeats=")[0].strip()
        beats = re.search(r"heartbeats=(\d+)", row)
        if beats is None or int(beats[1]) != small:
            print(f"{label}: ROUTE heartbeats={beats[1] if beats else '?'} small={small}")
            unsound += 1
        observed = f"{small}/{others}/{small_bytes + other_bytes}"
        model = re.search(r"model=(\d+)/(\d+)/(\d+)", row)
        if model is None:
            print(f"{label}: observed={observed}")
            continue
        o, x, b = (int(model[1]), int(model[2]), int(model[3]))
        sound = small <= o and others <= x and small_bytes + other_bytes <= b
        exact = (small, others, small_bytes + other_bytes) == (o, x, b)
        unsound += not sound
        verdict = "exact" if exact else ("sound" if sound else "UNSOUND")
        bound = re.search(r"bound=(\d+)/(\d+)/(\d+)", row)
        tail = ""
        if bound is not None:
            bo, bx, bb = (int(bound[1]), int(bound[2]), int(bound[3]))
            covers = o <= bo and x <= bx and b <= bb
            unsound += not covers
            ratio_objects = bo / max(small, 1)
            ratio_bytes = bb / max(small_bytes + other_bytes, 1)
            ratios.append((ratio_objects, ratio_bytes, label))
            tail = (f" bound={bo}/{bx}/{bb} {'covers' if covers else 'BOUND<MODEL'}"
                    f" ratio={ratio_objects:.2f}/{ratio_bytes:.2f}")
        print(f"{label}: observed={observed} model={o}/{x}/{b} {verdict}{tail}")
    if ratios:
        worst_objects = max(ratios)
        worst_bytes = max(ratios, key=lambda r: r[1])
        loose = sum(1 for r in ratios if r[0] > 4 or r[1] > 4)
        print(f"alloc-pair: bound/observed max objects {worst_objects[0]:.2f} ({worst_objects[2]}),"
              f" max bytes {worst_bytes[1]:.2f} ({worst_bytes[2]}); rows over 4x: {loose}"
              f" of {len(ratios)}")
    return 1 if unsound else 0


if __name__ == "__main__":
    sys.exit(main())
