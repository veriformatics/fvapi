#!/usr/bin/env python3
"""Program identity of a hist-probe.py edit (`.claude/rules/hist-probe.md` change law): OLD = a previous
hist-probe.py (e.g. `git show <sha>:tests/store/model/hist-probe.py > /tmp/old.py`), loaded beside copies of this
directory's other modules; NEW = this directory's hist-probe.py. Per map (the stock map built in + each MAP), the
graded + count-mode observer windows must be equal; CONTROL = a map whose graded windows must differ (the check can
fail). Run from the repo root: python3 tests/store/model/hist-probe-ident.py OLD CONTROL [MAP ...].
rc 0 = every map equal + the control differs, 1 = a difference or a control that matched, 2 = usage."""

from __future__ import annotations

import importlib.util
import shutil
import sys
import tempfile
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent


def load(name: str, path: Path) -> Any:
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def main(argv: list[str]) -> int:
    if len(argv) < 2:
        print(__doc__, file=sys.stderr)
        return 2
    old_file, control, maps = argv[0], argv[1], argv[2:]
    with tempfile.TemporaryDirectory(prefix="hist-ident.") as work:
        for f in HERE.glob("*.py"):
            shutil.copy(f, Path(work) / f.name)
        shutil.copy(old_file, Path(work) / "hist-probe.py")
        old = load("hist_probe_old", Path(work) / "hist-probe.py")
        new = load("hist_probe_new", HERE / "hist-probe.py")
        bad = 0
        for label, path in [("stock", "")] + [(m, m) for m in maps]:
            so, sn = old.symbols(path), new.symbols(path)
            same = old.graded(so) == new.graded(sn) and old.counted(so) == new.counted(sn)
            print(f"ident {label} graded+counted {'equal' if same else 'DIFF'}")
            bad += not same
        differs = old.graded(old.symbols("")) != new.graded(new.symbols(control))
        print(f"ident control {control} {'differs' if differs else 'EQUAL (control failed)'}")
        bad += not differs
    print(f"ident bad={bad}")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
