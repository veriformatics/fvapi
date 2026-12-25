"""E-A40 C1 roots check (law `.claude/rules/c1-roots.md`): runs `C1Roots.lean` over the compiled store
driver and grades every mode. vflab, from the repo root: `tools/vflab-run python3 -I
tests/store/model/c1-roots.py` (builds `fvapi` first: the emitted C `.lake/build/ir/Fvapi/Store/DevRuntime.c`
is the pin's input). rc 0 iff
- E2: every row OK, its release-point counts == EXPECTED, every plant FIRES (NO-SITE / expect N/A only
  for the rows named below);
- E1: the closure is OK, and the planted closure (roots `Thunk.map` + `IO.mkRef`) fails naming
  `Thunk.get`, `ST.Prim.mkRef`, `IO.mkRef`;
- pin: each frame function's RC census (IR) == its emitted C function; a perturbed census DIFFs.
"""

import re
import subprocess
import sys
from pathlib import Path

CHECK = "tests/store/model/C1Roots.lean"
C_FILE = ".lake/build/ir/Fvapi/Store/DevRuntime.c"
PLANTS = ["dec", "ctor", "pap", "jp", "set", "aset", "setarr", "sibling", "contain"]
NO_SITE = {"S/modelBatch", "M-P", "S/drain", "S/closeStore", "S/batch", "S/apply", "S/enqueue"}
EXPECT_NA = {"M-A", "M-F", "P-G/batch", "P-G/apply"}
EXPECTED = {
    "S/modelBatch": {"ret": 1, "stop DevRuntime.batchEvaluation": 2, "stop DevRuntime.failure": 4,
                     "stop DevRuntime.invalid": 2},
    "S-W/modelBatch": {"ret": 2, "ret trap": 2, "stop DevRuntime.ModelOps.driveEvaluation": 4,
                       "stop DevRuntime.failure": 8, "stop DevRuntime.invalid": 2},
    "M-A": {"ret": 1, "stop DevRuntime.batchEvaluation": 2, "stop DevRuntime.failure": 4,
            "stop DevRuntime.invalid": 2},
    "M-P": {"stop DevRuntime.forecast": 2},
    "M-F": {"ret": 1, "ret trap": 2, "stop DevRuntime.ModelOps.driveEvaluation": 4,
            "stop DevRuntime.failure": 4},
    "D-I": {"ret": 3, "ret trap": 2, "stop DevRuntime.ModelOps.driveEvaluation": 2,
            "stop DevRuntime.modelDrainPrefix": 2},
    "S/drain": {"ret": 1, "stop DevRuntime.batch": 2, "stop DevRuntime.invalid": 2,
                "stop DevRuntime.modelDrainPrefix": 2, "stop DevRuntime.success": 4},
    "S/closeStore": {"ret": 1, "stop DevRuntime.closeQueue": 2, "stop DevRuntime.failure": 2,
                     "stop DevRuntime.invalid": 2},
    "S/batch": {"ret": 1, "stop DevRuntime.failure": 4, "stop DevRuntime.invalid": 2,
                "stop decideBatchPrepared._redArg": 2},
    "P-A/batch": {"ret": 1, "stop DevRuntime.failure": 4, "stop DevRuntime.invalid": 2,
                  "stop decideBatchPrepared._redArg": 2},
    "P-G/batch": {"decision Nat.decLt": 4},
    "S/apply": {"ret": 1, "stop DevRuntime.commandParser": 4, "stop DevRuntime.failure": 4,
                "stop DevRuntime.invalid": 2},
    "P-A/apply": {"ret": 1, "stop DevRuntime.commandParser": 4, "stop DevRuntime.failure": 4,
                  "stop DevRuntime.invalid": 2},
    "P-G/apply": {"decision Nat.decLt": 16},
    "S/enqueue": {"ret": 3, "stop DevRuntime.commandParser": 2, "stop DevRuntime.invalid": 2},
    "S-W/enqueue": {"ret": 5, "stop DevRuntime.failure": 16, "stop DevRuntime.invalid": 2,
                    "stop DevRuntime.success": 4, "stop enqueueTicket": 16},
    "E-P": {"ret": 2, "stop DevRuntime.success": 4,
            "stop List.mapTR.loop._at_.DevRuntime.modelDrainPrefix.spec_0": 4},
    "E-A": {"stop DevReply.reservation": 16},
}
COUNTS = {
    "inc": r"\blean_inc(_ref)?(_n)?\(",
    "dec": r"\blean_dec(_ref)?(_known)?\(",
    "del": r"\blean_(del|free)_object\(",
    "shared": r"\blean_is_exclusive\(",
}
START = re.compile(r"^(LEAN_EXPORT |static )?[A-Za-z_][A-Za-z0-9_]*\*? ([A-Za-z0-9_]+)\(.*\)\{$")


def lean(*args: str) -> tuple[int, str]:
    proc = subprocess.run(["lake", "env", "lean", "--run", CHECK, *args], capture_output=True,
                          text=True, check=False)
    return proc.returncode, proc.stdout + proc.stderr


def parse_rows(out: str) -> dict[str, dict]:
    rows: dict[str, dict] = {}
    cur = None
    mode = None
    for ln in out.splitlines():
        m = re.match(r"^(\S+) (OK|BAD|MISSING\S*|OVERFLOW) steps=", ln)
        if m:
            cur = m.group(1)
            rows[cur] = {"status": m.group(2), "kinds": {}, "plants": {}}
            mode = None
            continue
        if cur is None:
            continue
        if ln.strip() == "kinds:":
            mode = "kinds"
        elif ln.strip() in ("roots:", "bad:"):
            mode = None
        elif mode == "kinds" and (m := re.match(r"^\s+(\d+)× (.+)$", ln)):
            rows[cur]["kinds"][m.group(2)] = int(m.group(1))
        elif m := re.match(r"^\s+plant (\S+)[^:]*: (\S+)", ln):
            rows[cur]["plants"][m.group(1)] = m.group(2)
        elif ln.strip().startswith("plants: NO-SITE"):
            rows[cur]["plants"]["site"] = "NO-SITE"
    return rows


def grade_e2() -> list[str]:
    rc, out = lean()
    problems = [] if rc == 0 else [f"E2 rc={rc}"]
    rows = parse_rows(out)
    for rid, kinds in EXPECTED.items():
        row = rows.get(rid)
        if row is None:
            problems.append(f"{rid}: missing")
            continue
        if row["status"] != "OK":
            problems.append(f"{rid}: {row['status']}")
        if row["kinds"] != kinds:
            problems.append(f"{rid}: release points {row['kinds']} != {kinds}")
        plants = row["plants"]
        if rid in NO_SITE:
            if plants.get("site") != "NO-SITE":
                problems.append(f"{rid}: expected NO-SITE, plants {plants}")
        else:
            for kind in PLANTS:
                if plants.get(kind) != "FIRES":
                    problems.append(f"{rid}: plant {kind} = {plants.get(kind)}")
        want = "N/A" if rid in EXPECT_NA else "FIRES"
        if plants.get("expect") != want:
            problems.append(f"{rid}: plant expect = {plants.get('expect')} != {want}")
    for rid in rows:
        if rid not in EXPECTED:
            problems.append(f"{rid}: unexpected row")
    print(f"E2 rows={len(rows)} problems={len(problems)}")
    return problems


def grade_e1() -> list[str]:
    problems = []
    rc, out = lean("--closure")
    if rc != 0 or "E1 OK" not in out:
        problems.append(f"E1 clean rc={rc}: {out.strip().splitlines()[:6]}")
    rc, out = lean("--closure", "--plant")
    for name in ("Thunk.get", "ST.Prim.mkRef", "IO.mkRef"):
        if f"FORBIDDEN {name}" not in out:
            problems.append(f"E1 plant: {name} not flagged")
    if rc != 1:
        problems.append(f"E1 plant rc={rc} != 1")
    print(f"E1 problems={len(problems)}")
    return problems


def mangle(name: str) -> str:
    return "lp_fvapi_" + "_".join(c + "_" if c.isdigit() else c.replace("_", "__")
                                  for c in name.split("."))


def c_counts(src: list[str], cname: str) -> tuple[int, ...] | None:
    idx = [i for i, ln in enumerate(src) if (m := START.match(ln)) and m.group(2) == cname]
    if len(idx) != 1:
        return None
    i = idx[0]
    j = next((k for k in range(i + 1, len(src)) if START.match(src[k])), len(src))
    text = "\n".join(src[i:j])
    return tuple(len(re.findall(p, text)) for p in COUNTS.values())


def pin(census: dict[str, tuple[int, ...]], src: list[str]) -> list[str]:
    problems = []
    for name, ir in census.items():
        got = c_counts(src, mangle(name))
        if got != ir:
            problems.append(f"pin {name}: ir={ir} c={got}")
    return problems


def grade_pin() -> list[str]:
    rc, out = lean("--census")
    census = {}
    for ln in out.splitlines():
        if m := re.match(r"IRCOUNT (\S+) inc=(\d+) dec=(\d+) del=(\d+) shared=(\d+)", ln):
            census[m.group(1)] = tuple(int(x) for x in m.groups()[1:])
    problems = [] if rc == 0 and len(census) == 7 else [f"census rc={rc} functions={len(census)}"]
    src = Path(C_FILE).read_text(encoding="utf-8").splitlines()
    problems += pin(census, src)
    first = next(iter(census), None)
    if first is not None:
        planted = dict(census)
        counts = list(planted[first])
        counts[1] += 1
        planted[first] = tuple(counts)
        if not pin(planted, src):
            problems.append("pin plant: a perturbed census matched")
    print(f"pin functions={len(census)} problems={len(problems)}")
    return problems


def main() -> int:
    build = subprocess.run(["lake", "build", "fvapi"], capture_output=True, text=True, check=False)
    if build.returncode != 0:
        print(f"build rc={build.returncode}\n{build.stdout[-2000:]}{build.stderr[-2000:]}")
        return 1
    problems = grade_e2() + grade_e1() + grade_pin()
    for p in problems:
        print(f"FAIL {p}")
    print(f"c1-roots rc={1 if problems else 0}")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
