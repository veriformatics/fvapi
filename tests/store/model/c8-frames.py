"""E-A40 C8a-2 coverage map (law `.claude/rules/cost-frame.md`): runs `C1Roots.lean --frames` over the
compiled store driver + `C8Kinds.lean` over CostFrame and grades the pass line. vflab, from the repo root:
`tools/vflab-run python3 -I tests/store/model/c8-frames.py` (`--record` prints the lines to pin). rc 0 iff
- pins: sha256 of `FvapiRef/Store/CostFrame.lean` == COSTFRAME_SHA (the statement-reviewed bytes the kinds
  conformance speaks about); `C1Roots.lean` without its C8a-2 blocks == C1_BASE_SHA (C1's code unchanged);
- old modes: stdout + rc of that stripped base == the full file's, for (default), `--census`, `--closure`,
  `--closure --plant`;
- real IR: `--frames --kinds` prints `FRAMES OK`; its EXIT/EXTENT/SITE/FINISH/PRELUDE/REPLAY/FRAME/NOKINDS
  lines (FRAME without `steps=`) == RECORDED (`c8-frames.recorded`, taken from the first clean run);
- kinds: the map's KINDS lines == `C8Kinds.lean`'s (same keys, same tokens);
- plants: each `--frames --kinds --plant K` FAIL-cause set (+ `costframe` when its KINDS differ) == PLANTS[K].
"""

import hashlib
import re
import subprocess
import sys
from pathlib import Path

CHECK = "tests/store/model/C1Roots.lean"
KINDS = "tests/store/model/C8Kinds.lean"
RECORDED = Path("tests/store/model/c8-frames.recorded")
BASE = Path(".lake/C1RootsBase.lean")
COSTFRAME_SHA = "2fdacb049dcd8e70f88801a9f0b19b16e7ced187a54f13d04b745dfc10076ac2"
C1_BASE_SHA = "13a0777517409faeb1eed31cd8cdc26456a9bbdf897930230b4750376ae64120"
OLD_MODES: list[list[str]] = [[], ["--census"], ["--closure"], ["--closure", "--plant"]]
PINNED = ("EXIT ", "EXTENT ", "SITE ", "FINISH ", "PRELUDE ", "REPLAY ", "FRAME ", "NOKINDS ")
PLANTS: dict[str, set[str]] = {
    "unassigned": {"unassigned"},
    "freshleaf": {"unassigned"},
    "control": set(),
    "childwork": {"unassigned"},
    "reorder": {"order"},
    "extra": {"order"},
    "crossed": {"boundary"},
    "loop": {"loop"},
    # finish closure: an extra capture; the pap target → closeStore (finish target + undeclared site); a wrapper over
    # the initializer's pap; a shim returning other than its lambda's result
    "arity": {"unmapped"},
    "target2": {"unmapped"},
    "wrapfinish": {"unmapped"},
    "shimret": {"unmapped"},
    # a self-call with RC work before its ret = no EmitC tail call; a self `pap` returned = a closure
    "nontail": {"loop"},
    "selfpap": {"loop"},
    # Nat.sub of a small literal + a parameter in the S token
    "subleaf": {"unassigned"},
    "missing": {"missing"},
    "overflow": {"overflow"},
    "biglit": {"unassigned"},
    "smalllit": set(),
    "tailwork": {"unassigned"},
    "cycle": {"cycle"},
    "unsupported": {"unsupported"},
    "provenance": {"provenance"},
    # the cap drops the cell candidate; the iterate/settle candidates then reject the ret
    "twocells": {"undeclared"},
    "ambiguous": {"ambiguous"},
    "replay": {"boundary"},
    "moved": {"boundary"},
    "omitted": {"undeclared"},
    "exitr": {"exit r", "costframe"},
    "unmapped": {"unmapped"},
    "kind": {"costframe"},
    # closeQueue's settle final cell kind (class-valid own16@9); M-F's class part → HOLD under its released kind
    "settlekind": {"costframe"},
    "mfhold": {"costframe"},
    # a jp reading an alias whose root's provenance differs by arm (memo key)
    "memo": {"undeclared"},
}
FRAMES = re.compile(r"^FRAMES (OK|FAIL) fails=\d+ causes=\[(.*)\]$", re.M)


def lean(path: str, *args: str) -> tuple[int, str]:
    proc = subprocess.run(["lake", "env", "lean", "--run", path, *args], capture_output=True, text=True,
                          check=False)
    return proc.returncode, proc.stdout + proc.stderr


def sha(text: str) -> str:
    return hashlib.sha256(text.encode()).hexdigest()


def strip(src: str) -> str:
    src = re.sub(r"-- C8a-2 BEGIN\n.*?-- C8a-2 END\n\n", "", src, flags=re.S)
    return re.sub(r"  -- C8a-2 main BEGIN\n.*?  -- C8a-2 main END\n", "", src, flags=re.S)


def kinds(out: str) -> dict[str, str]:
    return {k: v for k, _, v in (ln[len("KINDS "):].partition(" ") for ln in out.splitlines()
                                  if ln.startswith("KINDS "))}


def causes(out: str) -> set[str] | None:
    m = FRAMES.search(out)
    if m is None:
        return None
    return {c.strip() for c in m.group(2).split(",") if c.strip()}


def pinned(out: str) -> list[str]:
    lines = [ln for ln in out.splitlines() if ln.startswith(PINNED)]
    return sorted(re.sub(r" steps=\d+", "", ln) for ln in lines)


def grade_pins() -> list[str]:
    bad = []
    got = sha(Path("FvapiRef/Store/CostFrame.lean").read_text())
    if got != COSTFRAME_SHA:
        bad.append(f"pin: CostFrame.lean sha {got} != {COSTFRAME_SHA} (re-review its statements, re-pin)")
    base = strip(Path(CHECK).read_text())
    if sha(base) != C1_BASE_SHA:
        bad.append(f"pin: C1Roots.lean without the C8a-2 blocks sha {sha(base)} != {C1_BASE_SHA}")
        return bad
    BASE.write_text(base)
    for mode in OLD_MODES:
        old, new = lean(str(BASE), *mode), lean(CHECK, *mode)
        if old != new:
            bad.append(f"old mode {mode or ['(default)']}: rc {old[0]} vs {new[0]}, output differs")
    BASE.unlink()
    return bad


def grade_real(record: bool) -> tuple[list[str], dict[str, str]]:
    rc, out = lean(CHECK, "--frames", "--kinds")
    got = pinned(out)
    if record:
        print("\n".join(got))
    bad = []
    if rc != 0 or causes(out) != set():
        bad.append(f"real IR: rc {rc}, causes {causes(out)}\n" +
                   "\n".join(ln for ln in out.splitlines() if ln.startswith("FAIL"))[:4000])
    want = RECORDED.read_text().splitlines() if RECORDED.exists() else []
    if not record and got != want:
        extra, missing = sorted(set(got) - set(want)), sorted(set(want) - set(got))
        bad.append(f"recorded lines differ: +{extra[:20]} -{missing[:20]}")
    return bad, kinds(out)


def grade_kinds(mapped: dict[str, str]) -> tuple[list[str], dict[str, str]]:
    rc, out = lean(KINDS)
    frame = kinds(out)
    bad = []
    if rc != 0 or not frame:
        bad.append(f"C8Kinds: rc {rc}\n{out[-2000:]}")
    if mapped.keys() != frame.keys():
        bad.append(f"kinds keys: map-only {sorted(mapped.keys() - frame.keys())}, "
                   f"CostFrame-only {sorted(frame.keys() - mapped.keys())}")
    for k in sorted(mapped.keys() & frame.keys()):
        if mapped[k] != frame[k]:
            bad.append(f"kinds {k}: map '{mapped[k]}' != CostFrame '{frame[k]}'")
    return bad, frame


def grade_plants(frame: dict[str, str]) -> list[str]:
    bad = []
    for plant, want in PLANTS.items():
        _, out = lean(CHECK, "--frames", "--kinds", "--plant", plant)
        got = causes(out)
        if got is None:
            bad.append(f"plant {plant}: no FRAMES line\n{out[-1500:]}")
            continue
        if kinds(out) != frame:
            got = got | {"costframe"}
        verdict = "OK" if got == want else "WRONG"
        print(f"plant {plant}: {sorted(got)} (want {sorted(want)}) {verdict}")
        if got != want:
            bad.append(f"plant {plant}: causes {sorted(got)} != {sorted(want)}")
    return bad


def main() -> int:
    record = "--record" in sys.argv
    build = subprocess.run(["lake", "build", "Fvapi.Store.DevRuntime", "FvapiRef.Store.CostFrame"],
                           capture_output=True, text=True, check=False)
    if build.returncode != 0:
        print(f"build rc={build.returncode}\n{build.stdout[-2000:]}{build.stderr[-2000:]}")
        return 1
    real, mapped = grade_real(record)
    kind_bad, frame = grade_kinds(mapped)
    problems = grade_pins() + real + kind_bad + grade_plants(frame)
    for p in problems:
        print(f"FAIL {p}")
    print(f"c8-frames rc={1 if problems else 0}")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
