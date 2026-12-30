#!/usr/bin/env python3
"""P7 zero-site controls: exact exit serialization + kernel argv/config placeholder binding."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from typing import Any

ROOT = Path(__file__).resolve().parents[2]
BINARY = ROOT / ".lake/build/bin/fvapi"


class SetupError(Exception):
    pass


class SubjectCrash(Exception):
    pass


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def command(argv, **kwargs):
    kwargs.setdefault("cwd", ROOT)
    return subprocess.run(argv, capture_output=True, text=True, **kwargs)


def relock(path, profile):
    path.write_text(json.dumps(profile, ensure_ascii=False) + "\n")
    canonical = command(["jq", "-S", "-c", "del(.id)", str(path)])
    if canonical.returncode:
        raise SetupError("profile canonicalizer unavailable")
    profile["id"] = "sha256:" + hashlib.sha256(canonical.stdout.encode()[:-1]).hexdigest()
    path.write_text(json.dumps(profile, ensure_ascii=False) + "\n")


def replay(case, axioms, extra_env=None, relative=False, before=()):
    env = dict(os.environ, U2_TEST_TRACE=str(case / "trace.jsonl"))
    env.update(extra_env or {})
    path = lambda name: name if relative else str(case / name)
    result = command([*before, str(BINARY), "dev", "replay", "--package", path("package"),
                      "--inventory", path("package/verify/claims.json"), "--profile",
                      path("profile.json"), "--expected-source", path("expected-source"),
                      "--axioms", ",".join(axioms), "--json"], env=env,
                     cwd=case if relative else ROOT)
    if result.returncode < 0 or result.returncode >= 128:
        raise SubjectCrash(f"replay binary died: rc={result.returncode}")
    try:
        records = [json.loads(line) for line in result.stdout.splitlines() if line]
    except ValueError as error:
        raise AssertionError(f"malformed replay record: {result.stdout} {result.stderr}") from error
    require(len(records) == 1 and isinstance(records[0], dict), "one replay record required")
    return result.returncode, records[0]


def kernels(record):
    rows = record.get("kernels", [])
    expected = {"leanchecker", "leanchecker-paranoid", "lean4lean", "nanoda", "con-leche", "con-ron"}
    require(isinstance(rows, list) and len(rows) == 6 and all(isinstance(r, dict) for r in rows),
            "complete kernel run set")
    require({r.get("name") for r in rows} == expected, "exact kernel ids")
    return {r["name"]: r for r in rows}


def rc_json(root):
    check = command(["lake", "env", "lean", "tests/replay/RcJson.lean"])
    if check.returncode:
        if "assertion: replay-rc-json-exact:" in check.stdout + check.stderr:
            raise AssertionError(check.stdout + check.stderr)
        raise SetupError(check.stdout + check.stderr)
    axioms = ["propext", "Classical.choice", "Quot.sound"]
    for case_id, expected in (("P3-R10-unmapped-exit", 9), ("P3-R09-signal", 143)):
        rc, record = replay(root / case_id, axioms)
        rows = kernels(record)
        require(rc == 1 and record.get("verdict") == "fail", f"{case_id}: failure verdict")
        require(rows["con-ron"].get("rc") == expected and type(rows["con-ron"].get("rc")) is int,
                f"{case_id}: exact raw rc {expected}")
        require(rows["con-ron"].get("status") == "crash", f"{case_id}: crash status")
        require(all(r.get("rc") == 0 for k, r in rows.items() if k != "con-ron"), "other raw exits zero")
    # D131: an absent exit = the package's deadline end: null, never the supervisor's status.
    rc, record = replay(root / "P3-R08-timeout-tree", axioms)
    rows = kernels(record)
    require(rc == 1 and record.get("verdict") == "fail", "P3-R08-timeout-tree: failure verdict")
    require(rows["con-ron"].get("status") == "timeout", "P3-R08-timeout-tree: timeout status")
    require("rc" in rows["con-ron"] and rows["con-ron"]["rc"] is None,
            "absent kernel exit must be null, not the supervisor's status or invented zero")
    # D131 R3: a launch the package cannot complete = no run for that kernel (no fabricated row),
    # the others kept, kernel_missing + the launch diagnostic.
    case = root / "P3-R01-valid"
    trace = case / "launch.jsonl"
    path = launch_shim(case, trace, {str(case / "bin/con-ron"): {"fail": True}})
    rc, record = replay(case, axioms, {"PATH": path})
    launches = [json.loads(line) for line in trace.read_text().splitlines()] if trace.is_file() else []
    require([e["exe"] for e in launches] == [str(case / "bin/con-ron")],
            "controlled launcher must intercept the con-ron launch alone")
    rows = record.get("kernels", [])
    require(rc == 1 and record.get("verdict") == "fail" and "kernel_missing" in record["causes"],
            "a failed launch must fail the claim as kernel_missing")
    require(sorted(r.get("name") for r in rows) == sorted(n for n in NAMES if n != "con-ron") and
            all(r.get("rc") == 0 for r in rows), "no con-ron row; the other kernels kept")
    require(any("controlled launch failure" in d for d in record.get("diagnostics", [])),
            "the launch diagnostic is kept")
    print("replay-rc-json-exact: forall-some + none definition, raw 9/143, deadline null, failed launch")
    return 5


NAMES = ["leanchecker", "leanchecker-paranoid", "lean4lean", "nanoda", "con-leche", "con-ron"]

SHIM = r'''import json, os, sys
from pathlib import Path
CONFIG = json.loads({config!r})
argv = sys.argv[1:]
for exe, rule in CONFIG["rules"].items():
    if exe in argv:
        with open(CONFIG["trace"], "a") as stream:
            stream.write(json.dumps({{"exe": exe}}) + "\n")
        for path in rule.get("unlink", []):
            Path(path).unlink()
        for path in rule.get("append", []):
            with open(path, "ab") as target:
                target.write(b"\n# planted\n")
        if rule.get("fail"):
            print("fvapi-test: controlled launch failure", file=sys.stderr)
            raise SystemExit(97)
os.execv(CONFIG["real"], [CONFIG["real"], *argv])
'''

FAKE_BWRAP = r'''import json, sys
argv = sys.argv[1:]
if argv == ["--version"]:
    print("bubblewrap 0.0.0-fvapi-test")
elif argv == ["--help"]:
    print("usage: bwrap [OPTIONS...] [--] COMMAND [ARGS...]")
    print("    --disable-userns             Disable further use of user namespaces")
else:
    with open({trace!r}, "a") as stream:
        stream.write(json.dumps(argv) + "\n")
    raise SystemExit(99)
'''

# Raw writes + _exit: a buffered stream that failed under the file-size cap would fail again at
# interpreter exit and replace the exit code with 120.
CUT = r'''import os, sys
size, out, code = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[4])
text = "".join(line + "\n" for line in sys.argv[3].split("|") if line).encode()
def put(fd, data):
    while data:
        data = data[os.write(fd, data):]
try:
    put(2, text + b"." * (size - len(text)) if size else b"")
    put(1, b"o" * out)
except OSError:
    os._exit(9)
os._exit(code)
'''


def launch_shim(case, trace, rules):
    """A `prlimit` first on PATH (the package resolves its launch tools there, once per run): a
    launch naming one of RULES' executables gets that rule's file changes, then fails before its
    kernel starts ("fail") or goes on to the real prlimit. The package clears the launch
    environment, so the settings are literals. Returns the PATH to replay with."""
    real = shutil.which("prlimit")
    if real is None:
        raise SetupError("missing prlimit")
    directory = case / "shim"
    directory.mkdir(exist_ok=True)
    shim = directory / "prlimit"
    config = json.dumps({"rules": rules, "trace": str(trace), "real": real})
    shim.write_text(f"#!{sys.executable} -I\n" + SHIM.format(config=config))
    shim.chmod(0o755)
    return str(directory) + ":" + os.environ["PATH"]


def own_case(root, name):
    """A copy of P3-R01-valid whose profile names the copy's own files (fixture profiles carry
    absolute paths)."""
    base, case = root / "P3-R01-valid", root / name
    shutil.copytree(base, case)

    def moved(value: Any) -> Any:
        if isinstance(value, str) and value.startswith(str(base) + "/"):
            return str(case) + value[len(str(base)):]
        if isinstance(value, list):
            return [moved(v) for v in value]
        if isinstance(value, dict):
            return {k: moved(v) for k, v in value.items()}
        return value

    profile_path = case / "profile.json"
    profile = moved(json.loads(profile_path.read_text()))
    relock(profile_path, profile)
    return case, profile_path, profile


def pin_library(case, profile_path, profile):
    library = case / "lib/libcon-ron.so"
    library.parent.mkdir()
    library.write_bytes(b"con-ron library\n")
    kernel = next(k for k in profile["kernels"] if k["name"] == "con-ron")
    kernel["libraries"] = [{"path": str(library),
                            "sha256": hashlib.sha256(library.read_bytes()).hexdigest()}]
    relock(profile_path, profile)
    return library


def pin_causes(root):
    """D131 R3 (review F3a, F3b, G3, G11): every applicable pin cause, diagnostics kept across a
    stop, host-preflight library pins classed as the kernel's, an unsized sandbox /tmp refused."""
    axioms = ["propext", "Classical.choice", "Quot.sound"]
    case, profile_path, profile = own_case(root, "pin-causes-run")
    library = pin_library(case, profile_path, profile)
    trace = case / "launch.jsonl"
    path = launch_shim(case, trace, {
        str(case / "bin/leanchecker"): {"fail": True},
        str(case / "bin/con-leche"): {"unlink": [str(case / "bin/con-ron")], "append": [str(library)]}})
    rc, record = replay(case, axioms, {"PATH": path})
    causes, notes = record.get("causes", []), record.get("diagnostics", [])
    require(rc == 1 and record.get("verdict") == "fail", "run: failure verdict")
    require({"kernel_missing", "kernel_identity_mismatch"} <= set(causes),
            f"a missing pinned executable + a changed library: both causes, got {causes}")
    require(any("controlled launch failure" in d for d in notes),
            "the earlier launch diagnostic survives the later pin stop")
    require(any(str(case / "bin/con-ron") in d for d in notes) and any(str(library) in d for d in notes),
            "each failed pin is named")
    ran = [r.get("name") for r in record.get("kernels", [])]
    require("leanchecker" not in ran and "con-ron" not in ran and "con-leche" in ran,
            "no row for the failed launch or the stopped kernel; the others kept")
    for label, damage, cause in (("lib-changed", "append", "kernel_identity_mismatch"),
                                 ("lib-missing", "unlink", "kernel_missing")):
        case, profile_path, profile = own_case(root, "pin-causes-" + label)
        library = pin_library(case, profile_path, profile)
        if damage == "unlink":
            library.unlink()
        else:
            library.write_bytes(library.read_bytes() + b"changed\n")
        rc, record = replay(case, axioms)
        require(rc == 1 and cause in record.get("causes", []) and
                "profile_mismatch" not in record.get("causes", []),
                f"{label}: host preflight names {cause}, got {record.get('causes')}")
        require(not record.get("kernels"), f"{label}: no kernel runs")
    # Review Q3: the initial host preflight names every applicable cause (P3), not the first.
    case, profile_path, profile = own_case(root, "pin-causes-preflight-mixed")
    library = pin_library(case, profile_path, profile)
    profile["toolchain"] = "leanprover/lean4:v0.0.0"
    relock(profile_path, profile)
    (case / "bin/con-ron").unlink()
    library.write_bytes(library.read_bytes() + b"changed\n")
    rc, record = replay(case, axioms)
    want = {"kernel_missing", "kernel_identity_mismatch", "profile_mismatch"}
    require(rc == 1 and want <= set(record.get("causes", [])),
            f"preflight-mixed: every applicable cause, got {record.get('causes')}")
    require(not record.get("kernels"), "preflight-mixed: no kernel runs")
    case, profile_path, profile = own_case(root, "pin-causes-unsized-tmp")
    profile["recheck"]["mode"] = "full"
    relock(profile_path, profile)
    directory = case / "shim"
    directory.mkdir(exist_ok=True)
    trace = case / "bwrap.jsonl"
    bwrap = directory / "bwrap"
    bwrap.write_text(f"#!{sys.executable} -I\n" + FAKE_BWRAP.format(trace=str(trace)))
    bwrap.chmod(0o755)
    rc, record = replay(case, axioms, {"PATH": str(directory) + ":" + os.environ["PATH"]})
    require(rc == 1 and "kernel_missing" in record.get("causes", []), "unsized /tmp: kernel_missing")
    require(any("bwrap without --size" in d for d in record.get("diagnostics", [])),
            "the launcher's note is named")
    require(not trace.exists() and not record.get("kernels"), "unsized /tmp: no kernel launched")
    print("replay-pin-causes: both pin causes, kept diagnostics, preflight causes, sized /tmp")
    return 5


def decline_cut(root):
    """D131 R4 + R7 (review Q4, Q7): a decline needs the whole stderr (total ≤ keep_bytes and
    < output_bytes), crash patterns precede declines (on a cut stream's kept prefix too), stream
    sizes are exact, output_bytes caps a file (the write fails)."""
    axioms = ["propext", "Classical.choice", "Quot.sound"]
    legs = {"leanchecker": (64, 0, "UNSUPPORTED:widget", 3),
            "leanchecker-paranoid": (65, 0, "UNSUPPORTED:widget", 3),
            "lean4lean": (64, 0, "PANIC|UNSUPPORTED:widget", 3),
            "nanoda": (10, 100, "ok", 0),
            "con-leche": (63, 0, "UNSUPPORTED:gadget", 3),
            "con-ron": (0, 200, "", 0)}
    rows, causes = {}, {}
    for label, keep, output, legs_now in (
            ("cut", 64, 128, legs),
            ("equal", 64, 64, {"leanchecker": legs["leanchecker"]}),
            ("prefix", 64, 128, {"leanchecker": (100, 0, "PANIC|UNSUPPORTED:widget", 3)})):
        case, profile_path, profile = own_case(root, "decline-cut-" + label)
        cut = case / "bin/cut"
        cut.write_text(f"#!{sys.executable} -I\n" + CUT)
        cut.chmod(0o755)
        digest = hashlib.sha256(cut.read_bytes()).hexdigest()
        for kernel in profile["kernels"]:
            size, out, text, code = legs_now.get(kernel["name"], (0, 0, "", 0))
            kernel.update(executable=str(cut), sha256=digest,
                          args=[str(size), str(out), text, str(code), "{export}"],
                          env={"PATH": os.environ["PATH"]}, status_map={"0": "accept", "3": "decline"},
                          decline_pattern="^UNSUPPORTED:([a-z]+)$", crash_pattern="^PANIC")
            kernel.pop("config_template", None)
            kernel.pop("libraries", None)
        profile["caps"]["keep_bytes"], profile["caps"]["output_bytes"] = keep, output
        relock(profile_path, profile)
        rc, record = replay(case, axioms)
        rows[label], causes[label] = kernels(record), record.get("causes", [])
        require(rc == 1, f"{label}: failure verdict")
    require("unnamed_unsupported" in causes["cut"] and "unnamed_unsupported" in causes["equal"],
            f"a cut decline falls to unnamed_unsupported, got {causes}")
    status = {name: row.get("status") for name, row in rows["cut"].items()}
    require(status == {"leanchecker": "decline", "leanchecker-paranoid": "crash", "lean4lean": "crash",
                       "nanoda": "accept", "con-leche": "decline", "con-ron": "crash"}, f"statuses {status}")
    require(rows["cut"]["leanchecker"].get("feature") == "widget" and
            rows["cut"]["con-leche"].get("feature") == "gadget", "whole-stderr declines name their feature")
    require(rows["cut"]["nanoda"].get("stdout_bytes") == 100 and
            rows["cut"]["nanoda"].get("stderr_bytes") == 10 and
            rows["cut"]["leanchecker-paranoid"].get("stderr_bytes") == 65, "exact stream sizes")
    require(rows["cut"]["con-ron"].get("stdout_bytes") == 128 and rows["cut"]["con-ron"].get("rc") == 9,
            "output_bytes caps the file: the write past it fails")
    require(rows["equal"]["leanchecker"].get("status") == "crash" and
            rows["equal"]["leanchecker"].get("stderr_bytes") == 64,
            "total = keep_bytes = output_bytes is not whole: crash")
    prefix = rows["prefix"]["leanchecker"]
    require(prefix.get("status") == "crash" and prefix.get("stderr_bytes") == 100 and
            "kernel_crashed" in causes["prefix"] and "unnamed_unsupported" not in causes["prefix"],
            f"a cut stream whose kept prefix matches the crash pattern = crash, no fallback: {causes}")
    print("replay-decline-cut: whole vs cut stderr, crash precedence (cut prefix too), sizes, file cap")
    return 8


SAY = """import resource, sys
out, err, code, *_ = sys.argv[1:]
if code == "stack":
    code = resource.getrlimit(resource.RLIMIT_STACK)[0] != resource.RLIM_INFINITY
sys.stdout.write(out)
sys.stderr.write(err)
sys.exit(int(code))
"""


def limits(root):
    """U2 "Limits by kernel" L1-L5: the shipped profile's stack, exit codes + patterns over kernels
    that say what the real ones say (Lean 4.35.0's binaries): a limit is a crash in either stream, a
    decline is read off the first line of stderr, a stack is unlimited where the machine lets it."""
    axioms = ["propext", "Classical.choice", "Quot.sound"]
    shipped = {k["name"]: k for k in json.loads((ROOT / "verify/profile.json").read_text())["kernels"]}
    reject = "Lean default kernel rejects the solution: while replaying declaration 'x':\n(kernel) "
    fuel = "resource limit: fuel exhausted: level comparison [at def d"
    axiom = "[at axiom x, fold position 11] (--verified) t=0.1s\n"
    leche, ron = "con-leche: not implemented yet: ", "con-ron: declined: "
    yes = ("", "", 0, "accept")
    runs = {
        "limits": ({
            "leanchecker": (reject + "deterministic timeout\n", "", 1, "crash"),
            "leanchecker-paranoid": (reject + "the kernel refused a `Nat` numeral because its size "
                                     "exceeds the maximum\n", "", 1, "crash"),
            "lean4lean": ("", "uncaught exception: at PUnit: (kernel) deep recursion: "
                          "ElimNestedInductive.run.loop\n", 1, "crash"),
            "nanoda": ("", "", "stack", "accept"),
            "con-leche": ("", "INTERNAL PANIC: out of memory\n", 1, "crash"),
            "con-ron": ("", ron + "non-standard axiom " + axiom, 2, "decline")},
                   {"kernel_crashed", "insufficient_independent_kernels"}),
        "refusals": ({
            "leanchecker": ("(kernel) deterministic timeout", "INTERNAL PANIC: ", 0, "accept"),
            "leanchecker-paranoid": (reject + "declaration type mismatch\n", "", 1, "reject"),
            "lean4lean": ("", "uncaught exception: at x: (kernel) declaration type mismatch\n", 1,
                          "reject"),
            "nanoda": yes,
            # A name of the export that holds a line feed forges a second line, never the first.
            "con-leche": ("", leche + fuel + "\n" + leche + "non-standard axiom (x) " + axiom, 2, "crash"),
            "con-ron": ("", ron + fuel + "\n" + ron + "non-standard axiom " + axiom, 2, "crash")},
                     {"kernel_rejected", "kernel_crashed", "unnamed_unsupported"}),
        "streams": ({
            "leanchecker": yes, "leanchecker-paranoid": yes, "lean4lean": yes, "nanoda": yes,
            "con-leche": ("INTERNAL PANIC: x", leche + "non-standard axiom (x) " + axiom, 2, "crash"),
            "con-ron": (ron + "non-standard axiom " + axiom, "", 2, "crash")},
                    {"kernel_crashed", "unnamed_unsupported"}),
        "names": ({
            "leanchecker": yes, "leanchecker-paranoid": yes, "lean4lean": yes, "nanoda": yes,
            "con-leche": ("", leche + "non-standard axiom (a) [at axiom b\nc) [at axiom a) [at axiom b\nc, "
                          "fold position 11]\n", 2, "decline"),
            "con-ron": ("", ron + "non-standard axiom [at axiom a) [at axiom b\nc, fold position 11]\n", 2,
                        "decline")}, set())}
    count = 0
    for label, (kernels_now, causes) in runs.items():
        case, profile_path, profile = own_case(root, "limits-" + label)
        say = case / "bin/say"
        say.write_text(f"#!{sys.executable} -I\n" + SAY)
        say.chmod(0o755)
        digest = hashlib.sha256(say.read_bytes()).hexdigest()
        for kernel in profile["kernels"]:
            own = shipped[kernel["name"]]
            out, err, code, _ = kernels_now[kernel["name"]]
            for name in ("config_template", "libraries", "decline_pattern", "crash_pattern", "stack"):
                kernel.pop(name, None)
            kernel.update({name: own[name] for name in ("status_map", "decline_pattern", "crash_pattern",
                                                        "stack") if name in own},
                          executable=str(say), sha256=digest, args=[out, err, str(code), "{export}"],
                          env={"PATH": os.environ["PATH"]})
        relock(profile_path, profile)
        soft = ("prlimit", "--stack=8388608:unlimited", "--")
        rc, record = replay(case, axioms, before=soft)
        rows = kernels(record)
        status = {name: row.get("status") for name, row in rows.items()}
        require(status == {name: run[3] for name, run in kernels_now.items()}, f"{label}: statuses {status}")
        require(set(record.get("causes", [])) == causes, f"{label}: causes {record.get('causes')}")
        require((rc, record.get("verdict")) == ((0, "pass") if not causes else (1, "fail")),
                f"{label}: verdict {rc} {record.get('verdict')}")
        require(all(row.get("feature") == "non-standard axiom" for row in rows.values()
                    if row.get("status") == "decline"), f"{label}: a decline names its feature")
        count += 1
        if label == "limits":
            # The machine does not let the stack grow: no run of this kernel, + why.
            rc, record = replay(case, axioms, before=("prlimit", "--stack=8388608:8388608", "--"))
            ran = {r.get("name") for r in record.get("kernels", [])}
            require(rc == 1 and ran == set(kernels_now) - {"nanoda"} and
                    "kernel_missing" in record.get("causes", []), f"hard stack limit: {ran} {record.get('causes')}")
            require(any("STACK" in d for d in record.get("diagnostics", [])), "hard stack limit: prlimit's words")
            for kernel in profile["kernels"]:
                kernel.pop("stack", None)
            relock(profile_path, profile)
            rc, record = replay(case, axioms, before=soft)
            require(kernels(record)["nanoda"].get("rc") == 1, "no stack member: the caller's soft limit")
            count += 2
    print("replay-limits: limits in both streams, forged + shifted lines, hostile names, stack")
    return count


def relative_paths(root):
    case = root / "P3-R01-valid"
    axioms = ["propext", "Classical.choice", "Quot.sound"]
    rc_absolute, absolute = replay(case, axioms)
    rc_relative, relative = replay(case, axioms, relative=True)
    require(rc_absolute == rc_relative == 0, "absolute and relative replay must both succeed")
    for record in (absolute, relative):
        require(record.get("verdict") == "pass" and record.get("causes") == [],
                "same valid inputs keep PASS across subprocess cwd changes")
        kernels(record)
    for field in ("profile", "snapshot", "exports", "config"):
        require(absolute.get(field) == relative.get(field),
                "absolute/relative identity differs: " + field)
    print("replay-relative-paths: package/inventory/profile/snapshot relative argv keep PASS + identities")
    return 1


def exit128(root):
    case = root / "P3-R01-valid"
    path = case / "profile.json"
    profile = json.loads(path.read_text())
    executable = case / "bin/exit128"
    executable.write_text('''#!/usr/bin/env python3
import hashlib,json,os,sys
from pathlib import Path
export=Path(sys.argv[1])
Path(os.environ["EXIT128_TRACE"]).write_text(json.dumps({"export":str(export),
    "sha256":hashlib.sha256(export.read_bytes()).hexdigest()}))
raise SystemExit(128)
''')
    executable.chmod(0o755)
    trace = case / "exit128.json"
    for kernel in profile["kernels"]:
        if kernel["name"] == "con-ron":
            # D131: the package clears the kernel's environment ⇒ the trace path rides the profile.
            kernel.update(executable=str(executable), sha256=hashlib.sha256(
                executable.read_bytes()).hexdigest(), args=["{export}"],
                env={"EXIT128_TRACE": str(trace), "PATH": os.environ["PATH"]},
                status_map={"128": "accept"})
    relock(path, profile)
    rc, record = replay(case, ["propext", "Classical.choice", "Quot.sound"],
                        {"EXIT128_TRACE": str(trace)})
    require(trace.is_file(), "ordinary exit128 kernel actually ran")
    event = json.loads(trace.read_text())
    require(event["sha256"] == record["exports"]["solution_sha256"],
            "exit128 kernel read the immutable solution export")
    row = kernels(record)["con-ron"]
    require(type(row.get("rc")) is int and row["rc"] == 128, "exact ordinary exit128")
    require(row.get("status") == "accept", "normal mapped exit128 must accept")
    require(rc == 0 and record.get("verdict") == "pass" and record.get("causes") == [],
            "mapped exit128 must not fail an otherwise valid claim")
    print("replay-exit128: executed normal exit128, raw rc128, mapped accept, final PASS")
    return 1


FAKE = '''#!/usr/bin/env python3
import hashlib,json,os,sys
from pathlib import Path
name,mode=sys.argv[1:3]
args=sys.argv[3:]
config=None
raw=None
config_path=None
if mode=="config":
    config_path=Path(args[0]); raw=config_path.read_bytes(); config=json.loads(raw)
    export=Path(config["export"])
else:
    export=Path(args[0])
row={"name":name,"args":args,"config":config,
     "config_path":None if config_path is None else str(config_path),
     "config_exists":config_path is not None and config_path.exists(),
     "raw_hex":None if raw is None else raw.hex(),"cwd_files":sorted(os.listdir(".")),
     "export":str(export),"export_sha256":hashlib.sha256(export.read_bytes()).hexdigest()}
with Path(os.environ["BINDING_TRACE"]).open("a") as stream: stream.write(json.dumps(row)+"\\n")
'''


def placeholders(root):
    original = root / "P3-R01-valid"
    for label, axioms in (("nonempty", ["propext", "Classical.choice", "Quot.sound"]), ("empty", [])):
        case = root / ("placeholder-" + label)
        shutil.copytree(original, case)
        # Profiles carry absolute fixture paths: keep the original source trees, but all changed
        # executable/config traces are owned by this case and pinned again below.
        profile_path = case / "profile.json"
        profile = json.loads(profile_path.read_text())
        custom = case / "bin/binding-kernel"
        custom.write_text(FAKE)
        custom.chmod(0o755)
        digest = hashlib.sha256(custom.read_bytes()).hexdigest()
        trace = case / "binding.jsonl"
        for kernel in profile["kernels"]:
            if kernel["name"] in ("con-ron", "nanoda"):
                kernel["env"] = {"BINDING_TRACE": str(trace), "PATH": os.environ["PATH"]}
            if kernel["name"] == "con-ron":
                kernel["executable"], kernel["sha256"] = str(custom), digest
                kernel["args"] = ["con-ron", "config", "{config}", "pre:{config}:post", "{export}",
                                  "repeated:{export}|{export}", "{axioms}", "inline:{axioms}"]
                kernel["config_template"] = {"export": "{export}", "literal": "pre:{export}:post",
                    "repeat": "{export}|{export}|{config}|{config}", "self": "{config}",
                    "axioms": "{axioms}", "inline": "pre:{axioms}:post",
                    "array": ["{axioms}", "literal", None, 7, True], "empty": ""}
            elif kernel["name"] == "nanoda":
                kernel["executable"], kernel["sha256"] = str(custom), digest
                # D131: {config} without a template = the package's
                # config-reference-without-template (an invalid profile, not a dangling path).
                kernel["args"] = ["nanoda", "direct", "{export}", "{axioms}", "inline:{axioms}",
                                  "repeated:{export}|{export}"]
                kernel.pop("config_template", None)
        relock(profile_path, profile)
        rc, record = replay(case, axioms, {"BINDING_TRACE": str(trace)})
        require(rc == 0 and record.get("verdict") == "pass" and record.get("causes") == [],
                f"{label}: complete valid replay")
        rows = kernels(record)
        require(trace.is_file(), f"{label}: custom kernel trace exists")
        events = [json.loads(line) for line in trace.read_text().splitlines()]
        require(len(events) == 2 and {e["name"] for e in events} == {"con-ron", "nanoda"},
                f"{label}: both custom kernels actually run")
        for event in events:
            export, config = event["export"], event["config_path"]
            require(event["export_sha256"] == record["exports"]["solution_sha256"], "solution bytes bound")
            # D131: each kernel reads its attempt's link to the package's staged copy (mode off:
            # `export` in the attempt directory); the digest binds it to the solution bytes.
            require(export == "export", "the package's staged export")
            comma = ",".join(axioms)
            if event["name"] == "con-ron":
                # The package's names (mode off): the attempt directory holds the export link +
                # the kernel's own config alone.
                require(config == "con-ron.config" and event["cwd_files"] == ["con-ron.config", "export"],
                        "the package's config path")
                expected = {"export": export, "literal": f"pre:{export}:post",
                    "repeat": f"{export}|{export}|{config}|{config}", "self": config,
                    "axioms": axioms, "inline": f"pre:{comma}:post",
                    "array": [axioms, "literal", None, 7, True], "empty": ""}
                require(event["config"] == expected and event["config_exists"], "exact generated config")
                require(event["args"] == [config, f"pre:{config}:post", export,
                        f"repeated:{export}|{export}", *axioms, f"inline:{comma}"], "exact config argv")
                raw = bytes.fromhex(event["raw_hex"])
                canonical = subprocess.run(["jq", "-S", "-c", "."], input=json.dumps(expected).encode(),
                                           capture_output=True, check=True).stdout[:-1]
                require(raw == canonical, "exact canonical config bytes")
                require(rows["con-ron"].get("config") == "sha256:" + hashlib.sha256(raw).hexdigest(),
                        "record binds actual generated config bytes")
            else:
                require(event["config"] is None and config is None and event["cwd_files"] == ["export"]
                        and "config" not in rows["nanoda"],
                        "no template: no config file beside the kernel, no reported digest")
                require(event["args"] == [export, *axioms, f"inline:{comma}",
                        f"repeated:{export}|{export}"], "exact direct argv")
    print("replay-placeholder-substitution: nonempty/empty axioms, generated/no config, exact argv/bytes/digests")
    return 2


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", choices=("rc-json", "placeholders", "exit128", "relative", "pin-causes",
                                         "decline-cut", "limits"))
    parser.add_argument("--prebuilt", action="store_true")
    args = parser.parse_args()
    for tool in ("lake", "jq", "setsid"):
        if not shutil.which(tool):
            raise SetupError(f"missing {tool}")
    if not args.prebuilt:
        build = command(["lake", "build", "fvapi"])
        if build.returncode:
            raise SetupError(build.stdout + build.stderr)
    (ROOT / ".lake").mkdir(exist_ok=True)
    suites = {"rc-json": ("replay-rc-json-exact", rc_json),
              "placeholders": ("replay-placeholder-substitution", placeholders),
              "exit128": ("replay-exit128", exit128),
              "relative": ("replay-relative-paths", relative_paths),
              "pin-causes": ("replay-pin-causes", pin_causes),
              "decline-cut": ("replay-decline-cut", decline_cut), "limits": ("replay-limits", limits)}
    suite, run = suites[args.case]
    with tempfile.TemporaryDirectory(prefix="bindings-", dir=ROOT / ".lake") as directory:
        root = Path(directory)
        prepared = command(["python3", "-I", "TestsU2/fixtures.py", "prepare", "--root", str(root),
                            "--repo", str(ROOT), "--base",
                            os.environ.get("U2_BASE_PROFILE", str(ROOT / "verify/profile.json"))])
        if prepared.returncode:
            raise SetupError(prepared.stdout + prepared.stderr)
        try:
            cases = run(root)
        except (AssertionError, KeyError, TypeError, ValueError, IndexError, AttributeError) as error:
            print(f"assertion: {suite}: {error}", file=sys.stderr)
            print(json.dumps({"suite": suite, "cases": 1, "failures": 1}))
            return 1
    print(json.dumps({"suite": suite, "cases": cases, "failures": 0}))
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except SetupError as error:
        print(f"setup: {error}", file=sys.stderr)
        sys.exit(2)
    except SubjectCrash as error:
        print(f"crash: {error}", file=sys.stderr)
        sys.exit(3)
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        print(f"setup: {error}", file=sys.stderr)
        sys.exit(2)
