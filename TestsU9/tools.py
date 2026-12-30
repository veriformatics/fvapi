"""Synthetic Lean prefix, checkers, helper (fvapi-digest), and curl wrapper for TestsU9."""
from __future__ import annotations

import copy
import hashlib
import json
import os
import shutil
import subprocess
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from TestsU9.server import canonical_json, sha256_hex

J = dict[str, Any]

REPO_ROOT = Path(__file__).resolve().parents[1]
SHIPPED_PROFILE_PATH = REPO_ROOT / "verify" / "profile.json"
KERNELS = ["leanchecker", "leanchecker-paranoid", "lean4lean", "nanoda", "con-leche", "con-ron"]

REAL_CURL = shutil.which("curl") or "/usr/bin/curl"

# Valid 83-byte low-entropy test keys matching U7 A1: fvapi_<12 hex>_<64 hex>
TEST_KEY_ID = "0123456789ab"
TEST_KEY_SECRET = "0123" * 16
TEST_KEY = f"fvapi_{TEST_KEY_ID}_{TEST_KEY_SECRET}"
TEST_KEY_2 = "fvapi_" + "ab" * 6 + "_" + "cd" * 32


def load_shipped_profile() -> J:
    return json.loads(SHIPPED_PROFILE_PATH.read_text(encoding="utf-8"))


def compute_profile_id(profile: J) -> str:
    body = {k: v for k, v in profile.items() if k != "id"}
    return "sha256:" + sha256_hex(canonical_json(body))


def compute_runtime_digest(prefix: Path) -> tuple[str, int]:
    """Exact U2 P2 runtime digest: sha256 of sorted `sha256sum` lines for every regular file."""
    entries: list[tuple[bytes, str, Path]] = []
    for root, _dirs, files in os.walk(prefix):
        for fname in files:
            fpath = Path(root) / fname
            if fpath.is_symlink() or not fpath.is_file():
                continue
            rel = "./" + fpath.relative_to(prefix).as_posix()
            entries.append((rel.encode("utf-8"), rel, fpath))
    entries.sort(key=lambda item: item[0])
    h = hashlib.sha256()
    for _key, rel, fpath in entries:
        digest = sha256_hex(fpath.read_bytes())
        h.update(f"{digest}  {rel}\n".encode("utf-8"))
    return h.hexdigest(), len(entries)


def write_exec(path: Path, text: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8")
    path.chmod(0o755)


def write_key_file(path: Path, key: str = TEST_KEY, trailing_lf: bool = True) -> Path:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes((key + ("\n" if trailing_lf else "")).encode("ascii"))
    path.chmod(0o600)
    return path


def read_jsonl(path: Path) -> list[J]:
    if not path.is_file():
        return []
    out: list[J] = []
    for line in path.read_text(encoding="utf-8").splitlines():
        if line.strip():
            out.append(json.loads(line))
    return out


# ---------------------------------------------------------------------------
# Synthetic Lean prefix + comparator + kernels (P2, mode off)
# ---------------------------------------------------------------------------

_FAKE_COMPARATOR_SRC = '''#!/usr/bin/env -S python3 -I -B
import hashlib, json, os, signal, stat, subprocess, sys, time
from pathlib import Path

CTRL_PATH = Path({ctrl_path!r})
TRACE_PATH = Path({trace_path!r})


def sha(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def main() -> int:
    argv = sys.argv[1:]
    ctrl = json.loads(CTRL_PATH.read_text(encoding="utf-8")) if CTRL_PATH.is_file() else {{}}
    cfg_path = None
    ch_path = None
    sol_path = None
    i = 0
    while i < len(argv):
        a = argv[i]
        if a == "--config" and i + 1 < len(argv):
            cfg_path = Path(argv[i + 1]); i += 2
        elif a.startswith("--config="):
            cfg_path = Path(a.split("=", 1)[1]); i += 1
        elif a == "--challenge-from-export" and i + 1 < len(argv):
            ch_path = Path(argv[i + 1]); i += 2
        elif a.startswith("--challenge-from-export="):
            ch_path = Path(a.split("=", 1)[1]); i += 1
        elif a == "--solution-from-export" and i + 1 < len(argv):
            sol_path = Path(argv[i + 1]); i += 2
        elif a.startswith("--solution-from-export="):
            sol_path = Path(a.split("=", 1)[1]); i += 1
        else:
            i += 1

    cfg_obj = None
    if cfg_path is not None and cfg_path.is_file():
        try:
            cfg_obj = json.loads(cfg_path.read_text(encoding="utf-8"))
        except Exception:
            cfg_obj = None

    is_canary = False
    if ch_path is not None and sol_path is not None:
        try:
            if ch_path.resolve() == sol_path.resolve():
                is_canary = True
        except OSError:
            pass
    if cfg_path is not None and cfg_path.name == "canary.json":
        is_canary = True

    rec = {{
        "argv": argv,
        "cwd": os.getcwd(),
        "env": dict(os.environ),
        "is_canary": is_canary,
        "config_path": str(cfg_path) if cfg_path else None,
        "config": cfg_obj,
        "challenge_path": str(ch_path) if ch_path else None,
        "challenge_sha256": sha(ch_path) if ch_path and ch_path.is_file() else None,
        "challenge_mode": oct(stat.S_IMODE(ch_path.stat().st_mode)) if ch_path and ch_path.exists() else None,
        "challenge_dev": ch_path.stat().st_dev if ch_path and ch_path.exists() else None,
        "challenge_ino": ch_path.stat().st_ino if ch_path and ch_path.exists() else None,
        "solution_path": str(sol_path) if sol_path else None,
        "solution_sha256": sha(sol_path) if sol_path and sol_path.is_file() else None,
        "solution_mode": oct(stat.S_IMODE(sol_path.stat().st_mode)) if sol_path and sol_path.exists() else None,
        "solution_dev": sol_path.stat().st_dev if sol_path and sol_path.exists() else None,
        "solution_ino": sol_path.stat().st_ino if sol_path and sol_path.exists() else None,
        "pid": os.getpid(),
    }}
    TRACE_PATH.parent.mkdir(parents=True, exist_ok=True)
    with TRACE_PATH.open("a", encoding="utf-8") as fh:
        fh.write(json.dumps(rec, sort_keys=True) + "\\n")
        fh.flush()

    mode = ctrl.get("canary_mode", "forbidden_axiom") if is_canary else ctrl.get("mode", "accept")
    delay_ms = int(ctrl.get("delay_ms", 0))
    if delay_ms > 0:
        time.sleep(delay_ms / 1000.0)

    def tamper(p: Path | None) -> None:
        if p is not None and p.is_file():
            old_mode = stat.S_IMODE(p.stat().st_mode)
            os.chmod(p, 0o600)
            p.write_bytes(p.read_bytes() + b"TAMPER")
            os.chmod(p, old_mode)

    if mode == "mutate_export":
        tamper(sol_path)
        print("Your solution is okay!", flush=True)
        return 0
    if mode == "mutate_challenge":
        tamper(ch_path)
        print("Your solution is okay!", flush=True)
        return 0
    if mode == "mutate_canary":
        tamper(ch_path)
        print("error: Illegal axiom detected: 'sorryAx'", file=sys.stderr, flush=True)
        return 1
    if mode == "accept":
        print("Your solution is okay!", flush=True)
        return 0
    if mode == "forbidden_axiom":
        ax = ctrl.get("axiom", "sorryAx" if is_canary else "Bad.ax")
        print(f"error: Illegal axiom detected: '{{ax}}'", file=sys.stderr, flush=True)
        return 1
    if mode == "challenge_mismatch":
        thm = (cfg_obj.get("theorem_names") or ["T"])[0] if isinstance(cfg_obj, dict) else "T"
        print(f"error: Challenge and solution theorem statement do not match: '{{thm}}'", file=sys.stderr, flush=True)
        return 1
    if mode == "comparator_error":
        print("error: synthetic comparator parse/setup failure", file=sys.stderr, flush=True)
        return 2
    if mode == "crash_signal":
        os.kill(os.getpid(), signal.SIGTERM)
        return 143
    if mode == "crash_rc130":
        return 130
    if mode == "timeout":
        subprocess.Popen([sys.executable, "-I", "-c", "import time; time.sleep(60)"])
        while True:
            time.sleep(60)
    print(f"error: unknown mode {{mode}}", file=sys.stderr, flush=True)
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
'''

_FAKE_KERNEL_SRC = '''#!/usr/bin/env -S python3 -I -B
import hashlib, json, os, signal, stat, subprocess, sys, time
from pathlib import Path

KERNEL_NAME = {kernel_name!r}


def sha(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def main() -> int:
    argv = sys.argv[1:]
    ctrl_env = os.environ.get("U9_CTRL", "")
    trace_env = os.environ.get("U9_TRACE", "")
    ctrl = json.loads(Path(ctrl_env).read_text(encoding="utf-8")) if ctrl_env and Path(ctrl_env).is_file() else {{}}
    kctrl = ctrl.get("kernels", {{}}).get(KERNEL_NAME, {{}})

    export_path = None
    cfg_path = None
    cfg_obj = None
    for a in argv:
        p = Path(a)
        if not p.is_file():
            continue
        txt = None
        try:
            raw = p.read_bytes()
            if raw.startswith(b"{{") and b'"export_file_path"' in raw:
                cfg_path = p
                cfg_obj = json.loads(raw.decode("utf-8"))
                ep = cfg_obj.get("export_file_path")
                if isinstance(ep, str) and Path(ep).is_file():
                    export_path = Path(ep)
            elif export_path is None:
                export_path = p
        except Exception:
            pass

    exp_bytes = export_path.read_bytes() if export_path and export_path.is_file() else b""
    exp_sha = hashlib.sha256(exp_bytes).hexdigest() if export_path and export_path.is_file() else None
    sol_sha = ctrl.get("solution_sha256")
    # Canary detection: either explicit mismatch with solution_sha256 or standard False:=True.intro markers
    is_canary = False
    if b"STAGED" in exp_bytes or b"D3TAMPER" in exp_bytes or b"TAMPER" in exp_bytes:
        is_canary = False
    elif sol_sha and exp_sha is not None and exp_sha != sol_sha:
        is_canary = True
    elif b'"False"' in exp_bytes and b'"True"' in exp_bytes and len(exp_bytes) < 4096:
        is_canary = True

    rec = {{
        "name": KERNEL_NAME,
        "argv": argv,
        "cwd": os.getcwd(),
        "env": dict(os.environ),
        "export_path": str(export_path) if export_path else None,
        "export_sha256": exp_sha,
        "export_len": len(exp_bytes),
        "export_dev": export_path.stat().st_dev if export_path and export_path.exists() else None,
        "export_ino": export_path.stat().st_ino if export_path and export_path.exists() else None,
        "config_path": str(cfg_path) if cfg_path else None,
        "config": cfg_obj,
        "is_canary": is_canary,
        "pid": os.getpid(),
    }}
    if trace_env:
        tdir = Path(trace_env)
        tdir.mkdir(parents=True, exist_ok=True)
        (tdir / f"k-{{KERNEL_NAME}}-{{os.getpid()}}.json").write_text(json.dumps(rec, sort_keys=True) + "\\n", encoding="utf-8")

    default_canary = "crash_unmapped" if KERNEL_NAME == "nanoda" else "reject"
    mode = kctrl.get("canary_mode", default_canary) if is_canary else kctrl.get("mode", "accept")
    delay_ms = int(kctrl.get("delay_ms", 0))
    if delay_ms > 0:
        time.sleep(delay_ms / 1000.0)

    if mode == "mutate_staged" and export_path is not None:
        os.chmod(export_path, 0o600)
        export_path.write_bytes(exp_bytes + b"STAGED")
        os.chmod(export_path, 0o444)
        return 0
    if mode == "mutate_run_export":
        run_exp = kctrl.get("run_export_path")
        if run_exp and Path(run_exp).is_file():
            rp = Path(run_exp)
            os.chmod(rp, 0o600)
            rp.write_bytes(rp.read_bytes() + b"MUT")
            os.chmod(rp, 0o444)
        return 0
    if mode == "accept":
        print("ok", flush=True)
        return 0
    if mode == "accept_with_decline":
        print("UNSUPPORTED:feat_ignored", file=sys.stderr, flush=True)
        return 0
    if mode == "reject":
        print("kernel rejected export", file=sys.stderr, flush=True)
        return 3
    if mode == "reject_with_decline":
        print("UNSUPPORTED:feat_ignored", file=sys.stderr, flush=True)
        return 3
    if mode == "reject_with_crash_pattern":
        print("CRASH_MARKER: stack overflow", file=sys.stderr, flush=True)
        return 3
    if mode.startswith("decline:"):
        feat = mode.split(":", 1)[1]
        print(f"UNSUPPORTED:{{feat}}", file=sys.stderr, flush=True)
        return 4
    if mode == "decline_empty":
        print("UNSUPPORTED:", file=sys.stderr, flush=True)
        return 4
    if mode == "decline_blank":
        print("UNSUPPORTED:  \\t ", file=sys.stderr, flush=True)
        return 4
    if mode == "decline_unmatched":
        print("generic failure without feature pattern", file=sys.stderr, flush=True)
        return 4
    if mode == "decline_cut":
        pad = "x" * int(kctrl.get("cut_bytes", 5000))
        print(pad + "\\nUNSUPPORTED:cut_feat", file=sys.stderr, flush=True)
        return 4
    if mode == "decline_with_crash_pattern":
        print("CRASH_MARKER\\nUNSUPPORTED:feat", file=sys.stderr, flush=True)
        return 4
    if mode == "crash_unmapped":
        print("internal panic", file=sys.stderr, flush=True)
        return 9
    if mode == "crash_signal":
        os.kill(os.getpid(), signal.SIGTERM)
        return 143
    if mode == "timeout":
        subprocess.Popen([sys.executable, "-I", "-c", "import time; time.sleep(60)"])
        while True:
            time.sleep(60)
    print(f"unknown mode {{mode}}", file=sys.stderr, flush=True)
    return 9


if __name__ == "__main__":
    raise SystemExit(main())
'''


@dataclass
class SyntheticPrefix:
    prefix: Path
    ctrl_dir: Path
    trace_dir: Path
    cmp_ctrl: Path
    cmp_trace: Path
    kernel_ctrl: Path
    kernel_trace: Path
    profile_path: Path
    profile: J

    def set_comparator(self, **kwargs: Any) -> None:
        cur = json.loads(self.cmp_ctrl.read_text(encoding="utf-8")) if self.cmp_ctrl.is_file() else {}
        cur.update(kwargs)
        self.cmp_ctrl.write_text(json.dumps(cur), encoding="utf-8")

    def set_kernels(self, solution_sha256: str | None = None, kernels: dict[str, J] | None = None) -> None:
        cur = json.loads(self.kernel_ctrl.read_text(encoding="utf-8")) if self.kernel_ctrl.is_file() else {"kernels": {}}
        if solution_sha256 is not None:
            cur["solution_sha256"] = solution_sha256
        if kernels is not None:
            cur.setdefault("kernels", {}).update(kernels)
        self.kernel_ctrl.write_text(json.dumps(cur), encoding="utf-8")

    def cmp_records(self) -> list[J]:
        return read_jsonl(self.cmp_trace)

    def kernel_records(self) -> list[J]:
        if not self.kernel_trace.is_dir():
            return []
        out: list[J] = []
        for p in sorted(self.kernel_trace.glob("k-*.json")):
            out.append(json.loads(p.read_text(encoding="utf-8")))
        return out

    def clear_traces(self) -> None:
        if self.cmp_trace.exists():
            self.cmp_trace.unlink()
        if self.kernel_trace.is_dir():
            for p in self.kernel_trace.glob("k-*.json"):
                p.unlink(missing_ok=True)


def render_check_lean(targets: list[str]) -> str:
    """D7 v2.4 / P2 exact Check.lean syntax: def primitiveTargets + def builtinTargets."""
    prims = [t for t in targets if not t.startswith("Quot")]
    quots = [t for t in targets if t.startswith("Quot") and t != "Quot.sound"]
    lines = [
        "-- synthetic Check.lean for U9 blind tests (D7 v2.4 format)",
        "def primitiveTargets : M (Array Lean.Name) := do",
        "  return #[",
    ]
    for i, t in enumerate(prims):
        comma = "," if i + 1 < len(prims) else ""
        lines.append(f"    ``{t}{comma}")
    lines.append("  ]")
    lines.append("")
    lines.append("def builtinTargets : M (Array Lean.Name) := do")
    lines.append("  let mut additional := #[]")
    if quots:
        qlist = ", ".join(f"``{q}" for q in quots)
        lines.append("  if (← getLegalAxioms).contains ``Quot.sound then")
        lines.append(f"    additional := additional ++ #[{qlist}]")
    lines.append("  return additional")
    lines.append("")
    return "\n".join(lines)


def make_synthetic_prefix(
    root: Path,
    *,
    lean_version: str = "4.35.0",
    kernel_names: list[str] | None = None,
    recheck_mode: str = "off",
    caps_override: J | None = None,
    timeout_ms: int = 10000,
    profile_filename: str = "profile.json",
    include_libraries: bool = True,
    check_lean_targets: list[str] | None = None,
) -> SyntheticPrefix:
    """Create a complete P2-valid synthetic Lean prefix + caller profile (mode off)."""
    shipped = load_shipped_profile()
    prefix = root / "lean-prefix"
    ctrl_dir = root / "ctrl"
    trace_dir = root / "trace"
    prefix.mkdir(parents=True, exist_ok=True)
    ctrl_dir.mkdir(parents=True, exist_ok=True)
    trace_dir.mkdir(parents=True, exist_ok=True)

    cmp_ctrl = ctrl_dir / "comparator.json"
    cmp_trace = trace_dir / "comparator.jsonl"
    kernel_ctrl = ctrl_dir / "kernels.json"
    kernel_trace = trace_dir / "kernels"
    kernel_trace.mkdir(parents=True, exist_ok=True)
    cmp_ctrl.write_text(json.dumps({"mode": "accept", "canary_mode": "forbidden_axiom"}), encoding="utf-8")
    kernel_ctrl.write_text(json.dumps({"kernels": {}}), encoding="utf-8")

    # bin/lean
    write_exec(
        prefix / "bin" / "lean",
        "#!/usr/bin/env -S python3 -I -B\n"
        "import sys\n"
        "if '--print-prefix' in sys.argv:\n"
        f"    print({str(prefix)!r})\n"
        "else:\n"
        f"    print('Lean (version {lean_version}, x86_64-unknown-linux-gnu, commit synthetic, Release)')\n",
    )
    # bin/leanexport
    write_exec(
        prefix / "bin" / "leanexport",
        "#!/usr/bin/env -S python3 -I -B\nprint('{}')\n",
    )
    # bin/lake (comparator)
    write_exec(
        prefix / "bin" / "lake",
        _FAKE_COMPARATOR_SRC.format(ctrl_path=str(cmp_ctrl), trace_path=str(cmp_trace)),
    )
    # src/lean/lake/Lake/CLI/Check.lean (D7 v2.4 exact primitiveTargets + builtinTargets syntax)
    targets = list(shipped["comparator"]["targets"])
    src_targets = list(check_lean_targets) if check_lean_targets is not None else targets
    check_lean = prefix / "src" / "lean" / "lake" / "Lake" / "CLI" / "Check.lean"
    check_lean.parent.mkdir(parents=True, exist_ok=True)
    check_lean.write_text(render_check_lean(src_targets), encoding="utf-8")
    # lib/lean/libFake.so
    fake_lib = prefix / "lib" / "lean" / "libFake.so"
    fake_lib.parent.mkdir(parents=True, exist_ok=True)
    fake_lib.write_bytes(b"synthetic-shared-lib-bytes\n")

    selected_kernels = list(kernel_names) if kernel_names is not None else list(KERNELS)
    bin_names = {
        "leanchecker": "leanchecker",
        "leanchecker-paranoid": "leanchecker-paranoid",
        "lean4lean": "lean4lean",
        "nanoda": "nanoda_bin",
        "con-leche": "con-leche",
        "con-ron": "con-ron",
    }
    for kname in selected_kernels:
        write_exec(
            prefix / "bin" / bin_names[kname],
            _FAKE_KERNEL_SRC.format(kernel_name=kname),
        )

    runtime_sha, runtime_files = compute_runtime_digest(prefix)
    recheck = copy.deepcopy(shipped["recheck"])
    recheck["mode"] = recheck_mode

    caps: J = {
        "comparator_ms": timeout_ms,
        "export_ms": timeout_ms,
        "keep_bytes": 4096,
        "memory_bytes": 2_147_483_648,
        "output_bytes": 1_048_576,
        "tmp_bytes": 67_108_864,
    }
    if caps_override:
        caps.update(caps_override)

    path_env = os.environ.get("PATH", "/usr/bin:/bin")
    kernels_json: list[J] = []
    for kname in selected_kernels:
        exe_rel = f"{{lean_prefix}}/bin/{bin_names[kname]}"
        exe_path = prefix / "bin" / bin_names[kname]
        kobj: J = {
            "args": ["{config}"] if kname == "nanoda" else ["--from-export", "{export}"],
            "crash_pattern": "CRASH_MARKER",
            "decline_pattern": "^UNSUPPORTED:(.*)$",
            "env": {
                "LC_ALL": "C",
                "PATH": path_env,
                "U9_CTRL": str(kernel_ctrl),
                "U9_TRACE": str(kernel_trace),
            },
            "executable": exe_rel,
            "name": kname,
            "sha256": sha256_hex(exe_path.read_bytes()),
            "status_map": {"0": "accept", "3": "reject", "4": "decline"},
            "timeout_ms": timeout_ms,
        }
        if kname == "leanchecker" and include_libraries:
            kobj["libraries"] = [{
                "path": "{lean_prefix}/lib/lean/libFake.so",
                "sha256": sha256_hex(fake_lib.read_bytes()),
            }]
        if kname == "nanoda":
            kobj["config_template"] = {
                "export_file_path": "{export}",
                "nat_extension": True,
                "num_threads": 1,
                "permitted_axioms": "{axioms}",
                "string_extension": True,
                "unpermitted_axiom_hard_error": True,
                "use_stdin": False,
            }
        kernels_json.append(kobj)

    profile: J = {
        "canaries": {
            "files": {},
            "known_sha256": shipped["canaries"]["known_sha256"],
            "set_sha256": shipped["canaries"]["set_sha256"],
            "source_commit": shipped["canaries"]["source_commit"],
            "source_repo": shipped["canaries"]["source_repo"],
        },
        "caps": caps,
        "comparator": {
            "executable": "{lean_prefix}/bin/lake",
            "sha256": sha256_hex((prefix / "bin" / "lake").read_bytes()),
            "source": "src/lean/lake/Lake/CLI/Check.lean",
            "source_sha256": sha256_hex(check_lean.read_bytes()),
            "targets": targets,
        },
        "export_format": "fvapi.export.v1",
        "exporter": {
            "executable": "{lean_prefix}/bin/leanexport",
            "sha256": sha256_hex((prefix / "bin" / "leanexport").read_bytes()),
        },
        "kernels": kernels_json,
        "policy_version": 1,
        "recheck": recheck,
        "runtime": {
            "files": runtime_files,
            "rule": shipped["runtime"]["rule"],
            "sha256": runtime_sha,
        },
        "toolchain": f"leanprover/lean4:v{lean_version}",
        "version": 2,
    }
    profile["id"] = compute_profile_id(profile)
    profile_path = root / profile_filename
    profile_path.write_bytes(canonical_json(profile) + b"\n")
    return SyntheticPrefix(
        prefix=prefix,
        ctrl_dir=ctrl_dir,
        trace_dir=trace_dir,
        cmp_ctrl=cmp_ctrl,
        cmp_trace=cmp_trace,
        kernel_ctrl=kernel_ctrl,
        kernel_trace=kernel_trace,
        profile_path=profile_path,
        profile=profile,
    )


# ---------------------------------------------------------------------------
# Synthetic helper (`fvapi-digest --challenge RUN FILE [THEOREM]`)
# ---------------------------------------------------------------------------

_FAKE_HELPER_SRC = '''#!/usr/bin/env -S python3 -I -B
import json, os, signal, sys, time
from pathlib import Path

CTRL_PATH = Path({ctrl_path!r})
TRACE_PATH = Path({trace_path!r})


def cjson(v) -> str:
    return json.dumps(v, ensure_ascii=False, sort_keys=True, separators=(",", ":"))


def log(rec: dict) -> None:
    TRACE_PATH.parent.mkdir(parents=True, exist_ok=True)
    with TRACE_PATH.open("a", encoding="utf-8") as fh:
        fh.write(cjson(rec) + "\\n")
        fh.flush()


def main() -> int:
    argv = sys.argv[1:]
    ctrl = json.loads(CTRL_PATH.read_text(encoding="utf-8")) if CTRL_PATH.is_file() else {{}}
    mode = ctrl.get("mode", "ok")
    rec: dict = {{
        "argv": argv,
        "cwd": os.getcwd(),
        "env": dict(os.environ),
        "mode": mode,
        "stage": "start",
    }}
    log(rec)

    if argv == ["--release"]:
        rel = ctrl.get("release")
        if isinstance(rel, str):
            print(rel, flush=True)
            return 0
        return 1

    if len(argv) < 3 or len(argv) > 4 or argv[0] != "--challenge":
        print(cjson({{"cause": "usage", "detail": "bad helper args", "error": "usage"}}), flush=True)
        return 2

    run_dir = Path(argv[1])
    file_path = argv[2]
    theorem_arg = argv[3] if len(argv) >= 4 else None

    if mode == "step1_signal":
        os.kill(os.getpid(), signal.SIGKILL)
    if mode == "step1_garbage":
        print("NOT JSON AT ALL", flush=True)
        return 0
    if mode == "step1_empty":
        return 0
    if mode == "step1_noncanonical":
        s1 = {{"statement_digest": ctrl.get("digest", "sd1:" + "a" * 64), "declaration": "Demo.thm", "imports": ["Init"]}}
        print(json.dumps(s1, indent=None), flush=True)  # unsorted keys + spaces!
        return 0
    if mode == "step1_wrong_exit":
        print(cjson({{"cause": "missing_declaration", "detail": "none", "error": "malformed"}}), flush=True)
        return 0  # wrong exit for failure!
    if mode == "step1_over_1mib":
        print(cjson({{"declaration": "A", "imports": ["x" * (1024 * 1024 + 50)], "statement_digest": "sd1:" + "a" * 64}}), flush=True)
        return 0
    if mode == "step1_fail":
        cause = ctrl.get("cause", "elaboration_failed")
        err = ctrl.get("error", "malformed")
        detail = ctrl.get("detail", f"synthetic {{cause}}")
        rc = int(ctrl.get("rc", 2))
        print(cjson({{"cause": cause, "detail": detail, "error": err}}), flush=True)
        return rc

    if not Path(file_path).is_file() and ctrl.get("check_file", True):
        print(cjson({{"cause": "unreadable_file", "detail": f"cannot read {{file_path}}", "error": "malformed"}}), flush=True)
        return 2

    decl = ctrl.get("declaration", theorem_arg or "Caller.thm")
    digest = ctrl.get("digest", "sd1:" + "a" * 64)
    imports = ctrl.get("imports", ["Init"])
    step1 = {{"declaration": decl, "imports": imports, "statement_digest": digest}}
    if mode == "step1_stdout_noise":
        print("hello from #eval", flush=True)
    print(cjson(step1), flush=True)

    if mode == "step3_eof":
        return 0

    raw_in = sys.stdin.readline()
    log({{"stage": "step2", "raw_stdin": raw_in}})
    if not raw_in:
        return 0

    if ctrl.get("delay_step3_ms", 0):
        time.sleep(int(ctrl["delay_step3_ms"]) / 1000.0)

    step2 = json.loads(raw_in)
    if mode == "step3_signal":
        os.kill(os.getpid(), signal.SIGKILL)
    if mode == "step3_garbage":
        print("GARBAGE STEP 3", flush=True)
        return 0
    if mode == "step3_noncanonical":
        print('{{"theorem": "Demo.thm", "canary": "fvapi.canary", "package_modules": [], "permitted_axioms": []}}', flush=True)
        return 0
    if mode == "step3_stdout_noise":
        print("polluted stdout", flush=True)
    if mode == "step3_fail":
        cause = ctrl.get("step3_cause", "name_taken")
        detail = ctrl.get("step3_detail", f"synthetic {{cause}}")
        rc = int(ctrl.get("step3_rc", 1))
        print(cjson({{"cause": cause, "detail": detail}}), flush=True)
        return rc
    if mode == "step3_wrong_exit":
        print(cjson({{"canary": "fvapi.canary", "package_modules": [], "permitted_axioms": [], "theorem": step2["theorem"]}}), flush=True)
        return 1

    env_axioms = set(ctrl.get("env_axioms", ["propext", "Classical.choice", "Quot.sound"]))
    x_axioms = step2.get("axioms")
    permitted = []
    for ax in step2.get("permitted", []):
        if ax in env_axioms and (x_axioms is None or ax in x_axioms):
            if ax not in permitted:
                permitted.append(ax)

    env_modules = list(ctrl.get("env_modules", imports))
    b_paths = step2.get("paths")
    if not isinstance(b_paths, list) or "modules" in step2:
        print(cjson({{"cause": "challenge_failed", "detail": "step 2 must carry paths (not modules)"}}), flush=True)
        return 1
    pkg_mods = []
    for m in env_modules:
        mpath = m.replace(".", "/") + ".lean"
        if any(p == mpath or p.endswith("/" + mpath) for p in b_paths):
            if m not in pkg_mods:
                pkg_mods.append(m)
    canary_name = ctrl.get("canary", "fvapi.canary")
    thm_text = ctrl.get("theorem_out", step2["theorem"])

    ch_bytes = ctrl.get("challenge_bytes", cjson({{"challenge": thm_text, "axioms": permitted}}) + "\\n").encode("utf-8")
    can_bytes = ctrl.get("canary_bytes", cjson({{"canary": canary_name, "false": True}}) + "\\n").encode("utf-8")
    ch_cfg = {{
        "challenge_module": "Challenge",
        "definition_names": [],
        "permitted_axioms": permitted,
        "solution_module": "Solution",
        "theorem_names": [thm_text],
    }}
    can_cfg = {{
        "challenge_module": "Challenge",
        "definition_names": [],
        "permitted_axioms": permitted,
        "solution_module": "Solution",
        "theorem_names": [canary_name],
    }}

    def render_cfg(cfg_obj: dict, tamper: str | None) -> bytes:
        if tamper == "wrong_theorem":
            c = dict(cfg_obj); c["theorem_names"] = ["Tampered.wrong"]
            return (cjson(c) + "\\n").encode("utf-8")
        if tamper == "extra_axiom":
            c = dict(cfg_obj); c["permitted_axioms"] = [*cfg_obj["permitted_axioms"], "Tampered.extraAx"]
            return (cjson(c) + "\\n").encode("utf-8")
        if tamper == "noncanonical":
            return (json.dumps(cfg_obj, indent=2) + "\\n").encode("utf-8")
        if tamper == "trailing_line":
            return (cjson(cfg_obj) + "\\n\\n").encode("utf-8")
        return (cjson(cfg_obj) + "\\n").encode("utf-8")

    omit = set(ctrl.get("omit_files", []))
    if "challenge" not in omit:
        (run_dir / "challenge").write_bytes(ch_bytes)
    if "canary" not in omit:
        (run_dir / "canary").write_bytes(can_bytes)
    if "challenge.json" not in omit:
        (run_dir / "challenge.json").write_bytes(render_cfg(ch_cfg, ctrl.get("tamper_ch_cfg")))
    if "canary.json" not in omit:
        (run_dir / "canary.json").write_bytes(render_cfg(can_cfg, ctrl.get("tamper_can_cfg")))

    if ctrl.get("mutate_export_in_step3"):
        ep = Path(step2["export"])
        if ep.is_file():
            os.chmod(ep, 0o600)
            ep.write_bytes(ep.read_bytes() + b"D3TAMPER")
            os.chmod(ep, 0o444)

    step3 = {{
        "canary": canary_name,
        "package_modules": pkg_mods,
        "permitted_axioms": permitted,
        "theorem": thm_text,
    }}
    print(cjson(step3), flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
'''


@dataclass
class SyntheticHelper:
    path: Path
    ctrl: Path
    trace: Path

    def configure(self, **kwargs: Any) -> None:
        cur = json.loads(self.ctrl.read_text(encoding="utf-8")) if self.ctrl.is_file() else {}
        cur.update(kwargs)
        self.ctrl.write_text(json.dumps(cur), encoding="utf-8")

    def records(self) -> list[J]:
        return read_jsonl(self.trace)


def make_synthetic_helper(dest: Path, ctrl_dir: Path, **initial: Any) -> SyntheticHelper:
    ctrl_dir.mkdir(parents=True, exist_ok=True)
    ctrl = ctrl_dir / "helper.json"
    trace = ctrl_dir / "helper.jsonl"
    cfg: J = {"mode": "ok"}
    cfg.update(initial)
    ctrl.write_text(json.dumps(cfg), encoding="utf-8")
    write_exec(dest, _FAKE_HELPER_SRC.format(ctrl_path=str(ctrl), trace_path=str(trace)))
    return SyntheticHelper(path=dest, ctrl=ctrl, trace=trace)


# ---------------------------------------------------------------------------
# Wrapper `curl` (records argv, env, cwd, stdin, then invokes real curl or scripted fault)
# ---------------------------------------------------------------------------

_CURL_WRAPPER_SRC = '''#!/usr/bin/env -S python3 -I -B
import fcntl, json, os, stat, subprocess, sys, time
from pathlib import Path

REAL_CURL = {real_curl!r}
CTRL_PATH = Path({ctrl_path!r})
TRACE_PATH = Path({trace_path!r})
COUNTER_PATH = Path({counter_path!r})


def next_call() -> int:
    COUNTER_PATH.parent.mkdir(parents=True, exist_ok=True)
    with COUNTER_PATH.open("a+", encoding="utf-8") as fh:
        fcntl.flock(fh.fileno(), fcntl.LOCK_EX)
        fh.seek(0)
        raw = fh.read().strip()
        idx = int(raw) if raw else 0
        fh.seek(0)
        fh.truncate()
        fh.write(str(idx + 1))
        fh.flush()
        return idx


def main() -> int:
    argv = sys.argv[1:]
    stdin_bytes = sys.stdin.buffer.read()
    cwd = Path(os.getcwd())
    cwd_files = {{}}
    try:
        for p in sorted(cwd.iterdir(), key=lambda x: x.name):
            st = p.lstat()
            is_d = stat.S_ISDIR(st.st_mode)
            cwd_files[p.name] = {{
                "mode": oct(stat.S_IMODE(st.st_mode)),
                "size": st.st_size,
                "is_dir": is_d,
                "is_empty_dir": is_d and not any(p.iterdir()),
            }}
    except OSError:
        pass

    idx = next_call()
    rec = {{
        "index": idx,
        "argv": argv,
        "env": dict(os.environ),
        "cwd": str(cwd),
        "cwd_files": cwd_files,
        "stdin": stdin_bytes.decode("utf-8", errors="replace"),
        "timestamp": time.monotonic(),
    }}
    TRACE_PATH.parent.mkdir(parents=True, exist_ok=True)
    with TRACE_PATH.open("a", encoding="utf-8") as fh:
        fcntl.flock(fh.fileno(), fcntl.LOCK_EX)
        fh.write(json.dumps(rec, sort_keys=True) + "\\n")
        fh.flush()

    ctrl = json.loads(CTRL_PATH.read_text(encoding="utf-8")) if CTRL_PATH.is_file() else {{}}
    script = ctrl.get("script")
    if isinstance(script, list) and script:
        step = script[min(idx, len(script) - 1)]
        if step.get("delay_ms"):
            time.sleep(int(step["delay_ms"]) / 1000.0)
        if step.get("action") == "fake":
            if "stdout" in step:
                sys.stdout.buffer.write(step["stdout"].encode("utf-8"))
                sys.stdout.buffer.flush()
            if "stderr" in step:
                sys.stderr.buffer.write(step["stderr"].encode("utf-8"))
                sys.stderr.buffer.flush()
            return int(step.get("rc", 7))

    if ctrl.get("delay_ms"):
        time.sleep(int(ctrl["delay_ms"]) / 1000.0)

    proc = subprocess.run([REAL_CURL, *argv], input=stdin_bytes, check=False)
    return proc.returncode


if __name__ == "__main__":
    raise SystemExit(main())
'''


@dataclass
class CurlWrapper:
    bin_dir: Path
    ctrl: Path
    trace: Path

    def configure(self, **kwargs: Any) -> None:
        self.ctrl.write_text(json.dumps(kwargs), encoding="utf-8")

    def records(self) -> list[J]:
        return read_jsonl(self.trace)


def make_curl_wrapper(root: Path, **initial: Any) -> CurlWrapper:
    bin_dir = root / "curl-bin"
    bin_dir.mkdir(parents=True, exist_ok=True)
    ctrl = root / "curl-ctrl.json"
    trace = root / "curl-trace.jsonl"
    counter = root / "curl-counter.txt"
    ctrl.write_text(json.dumps(initial), encoding="utf-8")
    write_exec(
        bin_dir / "curl",
        _CURL_WRAPPER_SRC.format(
            real_curl=REAL_CURL,
            ctrl_path=str(ctrl),
            trace_path=str(trace),
            counter_path=str(counter),
        ),
    )
    return CurlWrapper(bin_dir=bin_dir, ctrl=ctrl, trace=trace)


# ---------------------------------------------------------------------------
# Staging FVAPI + HELPER in a per-case bin dir + running commands cleanly
# ---------------------------------------------------------------------------

def stage_bin(
    case_root: Path,
    fvapi_src: Path,
    helper_src: Path | None = None,
    *,
    synthetic_helper: J | None = None,
    omit_helper: bool = False,
) -> tuple[Path, SyntheticHelper | None]:
    """Copy FVAPI into case_root/bin/fvapi and place helper beside it as fvapi-digest."""
    bin_dir = case_root / "bin"
    bin_dir.mkdir(parents=True, exist_ok=True)
    fvapi_dst = bin_dir / "fvapi"
    shutil.copy2(fvapi_src, fvapi_dst)
    fvapi_dst.chmod(0o755)
    helper_dst = bin_dir / "fvapi-digest"
    if omit_helper:
        if helper_dst.exists():
            helper_dst.unlink()
        return fvapi_dst, None
    if synthetic_helper is not None:
        sh = make_synthetic_helper(helper_dst, case_root / "helper-ctrl", **synthetic_helper)
        return fvapi_dst, sh
    if helper_src is not None and helper_src.is_file():
        shutil.copy2(helper_src, helper_dst)
        helper_dst.chmod(0o755)
    return fvapi_dst, None


def make_clean_env(
    case_root: Path,
    *,
    path_prefix: list[Path] | None = None,
    base_path: str | None = None,
    url: str | None = None,
    key_file: Path | str | None = None,
    ca_file: Path | str | None = None,
    profile_file: Path | str | None = None,
    cache_dir: Path | str | None = None,
    sysroot: Path | str | None = None,
    jobs: str | int | None = None,
    xdg_config: Path | None = None,
    xdg_cache: Path | None = None,
    home_dir: Path | None = None,
    extra: dict[str, str] | None = None,
) -> dict[str, str]:
    """Build an isolated environment with no ambient FVAPI_* or XDG leaks."""
    path_parts = [str(p) for p in (path_prefix or [])]
    path_parts.append(base_path if base_path is not None else os.environ.get("PATH", "/usr/bin:/bin"))
    env: dict[str, str] = {
        "PATH": ":".join(p for p in path_parts if p),
        "HOME": str(home_dir if home_dir is not None else case_root / "home"),
        "XDG_CONFIG_HOME": str(xdg_config if xdg_config is not None else case_root / "xdg-cfg"),
        "XDG_CACHE_HOME": str(xdg_cache if xdg_cache is not None else case_root / "xdg-cache"),
        "LC_ALL": "C",
    }
    if url is not None:
        env["FVAPI_URL"] = url
    if key_file is not None:
        env["FVAPI_KEY_FILE"] = str(key_file)
    if ca_file is not None:
        env["FVAPI_CA"] = str(ca_file)
    if profile_file is not None:
        env["FVAPI_PROFILE"] = str(profile_file)
    if cache_dir is not None:
        env["FVAPI_CACHE"] = str(cache_dir)
    if sysroot is not None:
        env["FVAPI_LEAN_SYSROOT"] = str(sysroot)
    if jobs is not None:
        env["FVAPI_JOBS"] = str(jobs)
    if extra:
        env.update(extra)
    return env


def make_filtered_path(case_root: Path, omit_tools: set[str], prepend: list[Path] | None = None) -> str:
    """Create a symlink bin dir containing all standard tools EXCEPT omit_tools."""
    fbin = case_root / "filtered-path"
    fbin.mkdir(parents=True, exist_ok=True)
    needed = [
        "curl", "python3", "bash", "sh", "env", "kill", "timeout", "prlimit",
        "setsid", "sha256sum", "bwrap", "git", "find", "sort", "xargs",
    ]
    for tool in needed:
        if tool in omit_tools:
            continue
        found = shutil.which(tool)
        if found:
            link = fbin / tool
            if not link.exists():
                link.symlink_to(found)
    parts = [str(p) for p in (prepend or [])] + [str(fbin)]
    return ":".join(parts)


@dataclass
class RunResult:
    rc: int
    stdout: str
    stderr: str
    elapsed: float

    def json_obj(self) -> J:
        lines = self.stdout.splitlines(keepends=True)
        if len(lines) != 1 or not lines[0].endswith("\n"):
            raise AssertionError(f"expected exactly 1 JSON line + LF on stdout, got {self.stdout!r}")
        obj = json.loads(lines[0])
        if not isinstance(obj, dict):
            raise AssertionError(f"expected JSON object on stdout, got {type(obj).__name__}")
        return obj


def run_cli(
    fvapi_bin: Path,
    args: list[str],
    env: dict[str, str],
    *,
    cwd: Path | None = None,
    timeout: float = 60.0,
) -> RunResult:
    import time as _time
    t0 = _time.monotonic()
    proc = subprocess.run(
        [str(fvapi_bin), *args],
        cwd=str(cwd) if cwd is not None else None,
        env=env,
        capture_output=True,
        text=True,
        timeout=timeout,
        check=False,
    )
    return RunResult(
        rc=proc.returncode,
        stdout=proc.stdout,
        stderr=proc.stderr,
        elapsed=_time.monotonic() - t0,
    )
