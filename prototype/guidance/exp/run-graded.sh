#!/usr/bin/env bash
# PROTOTYPE: the graded module set (README "the graded set"): 7 tasks × 2 arms × 2 replicates,
# shuffled by the fixed seed, 4 agent runs at a time. Existing run dirs are skipped (a run is never
# overwritten). Spends Claude usage (Haiku 5.5 ≈ $0.5 per run).
set -uo pipefail
cd "$(git -C "$(dirname "$0")" rev-parse --show-toplevel)" || exit 2
python3 - <<'PY' | xargs -P 4 -L 1 python3 prototype/guidance/exp/exp.py --set module run
import random
cells = [(f"m{k:02d}", arm, f"r{rep}-") for k in range(1, 8) for arm in ("bare", "guided") for rep in (1, 2)]
random.Random(20261208).shuffle(cells)
for task, arm, tag in cells:
    print(task, arm, "--tag", tag)
PY
python3 prototype/guidance/exp/exp.py --set module summary
