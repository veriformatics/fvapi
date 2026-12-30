"""Real Lean 4.35.0 toolchain tests (--real) covering U9 D2 + D3 + D4 with leanexport and lake comparator.

Works in two modes:
- When a real `HELPER` executable (`fvapi-digest` supporting `--challenge`) is supplied, tests the
  helper's step 1 / step 2 / step 3 records, generated challenge/canary exports & configs, AND real
  `lake comparator` verdicts on them.
- Before `HELPER` exists (when `HELPER` is absent or does not implement `--challenge`), compiles
  solution + D3-specified challenge modules with real `lean`, exports with real `leanexport`, writes
  D3's comparator configurations, and verifies every single expectation against real `lake comparator`
  (plus `lean --stdin` for `String.toName` and `env.header.isModule`).
"""
from __future__ import annotations

import json
import os
import shutil
import subprocess
from pathlib import Path
from typing import Any

from TestsU9.cases_a import Case, Ctx, check, same
from TestsU9.server import canonical_json
from TestsU9.tools import load_shipped_profile

J = dict[str, Any]


def _lean_prefix() -> Path:
    env_sr = os.environ.get("FVAPI_LEAN_SYSROOT", "")
    if env_sr and Path(env_sr).is_dir():
        return Path(env_sr)
    lean = shutil.which("lean")
    if not lean:
        raise RuntimeError("lean not found on PATH for --real tests")
    res = subprocess.run([lean, "--print-prefix"], capture_output=True, text=True, check=True)
    return Path(res.stdout.strip())


def _fixed_targets() -> list[str]:
    return list(load_shipped_profile()["comparator"]["targets"])


def _compile_lean(prefix: Path, root: Path, rel_lean: str, source: str, extra_lean_path: list[Path] | None = None) -> Path:
    src = root / rel_lean
    src.parent.mkdir(parents=True, exist_ok=True)
    src.write_text(source, encoding="utf-8")
    olean = src.with_suffix(".olean")
    env = dict(os.environ)
    lp = [str(root)] + [str(p) for p in (extra_lean_path or [])] + [str(prefix / "lib" / "lean")]
    env["LEAN_PATH"] = ":".join(lp)
    res = subprocess.run(
        [str(prefix / "bin" / "lean"), "-R", str(root), "-o", str(olean), str(src)],
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    if res.returncode != 0:
        raise AssertionError(f"lean compile failed for {rel_lean}:\n{res.stdout}\n{res.stderr}")
    return olean


def _export_module(
    prefix: Path,
    root: Path,
    mod_name: str,
    consts: list[str],
    out_file: Path,
    extra_lean_path: list[Path] | None = None,
) -> Path:
    env = dict(os.environ)
    lp = [str(root)] + [str(p) for p in (extra_lean_path or [])] + [str(prefix / "lib" / "lean")]
    env["LEAN_PATH"] = ":".join(lp)
    all_consts = list(dict.fromkeys([*consts, *_fixed_targets()]))
    res = subprocess.run(
        [str(prefix / "bin" / "leanexport"), mod_name, "--", *all_consts],
        env=env,
        capture_output=True,
        check=False,
    )
    if res.returncode != 0:
        raise AssertionError(f"leanexport {mod_name} failed: {res.stderr.decode('utf-8', errors='replace')}")
    out_file.write_bytes(res.stdout)
    return out_file


def _run_real_comparator(
    prefix: Path,
    work_dir: Path,
    cfg_path: Path,
    ch_exp: Path,
    sol_exp: Path,
) -> tuple[int, str, str]:
    empty = work_dir / "cmp-empty"
    empty.mkdir(parents=True, exist_ok=True)
    res = subprocess.run(
        [
            str(prefix / "bin" / "lake"),
            "comparator",
            "--config", str(cfg_path),
            "--challenge-from-export", str(ch_exp),
            "--solution-from-export", str(sol_exp),
        ],
        cwd=str(empty),
        capture_output=True,
        text=True,
        timeout=90,
        check=False,
    )
    return res.returncode, res.stdout, res.stderr


def _write_cmp_cfg(path: Path, theorem: str, axioms: list[str]) -> Path:
    cfg = {
        "challenge_module": "Challenge",
        "definition_names": [],
        "permitted_axioms": axioms,
        "solution_module": "Solution",
        "theorem_names": [theorem],
    }
    path.write_bytes(canonical_json(cfg) + b"\n")
    return path


def _require_helper(ctx: Ctx) -> Path:
    """Return HELPER for --real runs (never silently falls back when HELPER is missing or broken)."""
    check(
        ctx.helper is not None and ctx.helper.is_file(),
        "real test requires an existing HELPER executable (pass --without-helper to run leanexport/comparator checks alone)",
    )
    assert ctx.helper is not None
    return ctx.helper


def _check_canonical_record_line(raw_line: bytes, label: str) -> J:
    check(raw_line.endswith(b"\n"), f"{label}: helper record missing trailing LF: {raw_line!r}")
    check(len(raw_line) <= 1_048_576, f"{label}: helper record exceeds 1 MiB ({len(raw_line)} bytes)")
    obj = json.loads(raw_line.decode("utf-8"))
    check(isinstance(obj, dict), f"{label}: helper record is not a JSON object: {obj!r}")
    same(raw_line, canonical_json(obj) + b"\n", f"{label}: helper record is not canonical JSON (E3)")
    return obj


def _run_helper_challenge(
    helper: Path,
    prefix: Path,
    run_dir: Path,
    file_path: Path,
    theorem_arg: str | None,
    step2: J | None,
    extra_lean_path: list[Path] | None = None,
) -> tuple[int, list[J], str]:
    argv = [str(helper), "--challenge", str(run_dir), str(file_path)]
    if theorem_arg is not None:
        argv.append(theorem_arg)
    env = dict(os.environ)
    env["FVAPI_LEAN_SYSROOT"] = str(prefix)
    if extra_lean_path:
        env["LEAN_PATH"] = ":".join([str(p) for p in extra_lean_path] + ([env["LEAN_PATH"]] if env.get("LEAN_PATH") else []))
    proc = subprocess.Popen(argv, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, env=env)
    assert proc.stdin is not None and proc.stdout is not None and proc.stderr is not None
    recs: list[J] = []
    line1 = proc.stdout.readline()
    check(bool(line1), f"helper produced no record 1 on stdout (argv={argv})")
    recs.append(_check_canonical_record_line(line1, "helper step1"))
    if step2 is not None and proc.poll() is None:
        proc.stdin.write(canonical_json(step2) + b"\n")
        proc.stdin.flush()
    proc.stdin.close()
    line2 = proc.stdout.readline()
    if line2:
        recs.append(_check_canonical_record_line(line2, "helper step3"))
    extra = proc.stdout.read(16)
    same(extra, b"", f"helper wrote unexpected extra bytes on stdout: {extra!r}")
    stderr_s = proc.stderr.read().decode("utf-8", errors="replace")
    rc = proc.wait(timeout=60)
    return rc, recs, stderr_s


def _lean_eval(prefix: Path, snippet: str) -> str:
    res = subprocess.run(
        [str(prefix / "bin" / "lean"), "--stdin"],
        input=snippet,
        capture_output=True,
        text=True,
        timeout=60,
        check=False,
    )
    if res.returncode != 0:
        raise AssertionError(f"lean --stdin failed:\n{res.stdout}\n{res.stderr}")
    return res.stdout


# ---------------------------------------------------------------------------
# D2 + D3 Real-toolchain Cases
# ---------------------------------------------------------------------------

def _case_real_univ_binder_metadata(ctx: Ctx) -> None:
    """Universe reorder + rename, binder rename + BinderInfo, and Expr.mdata."""
    prefix = _lean_prefix()
    root = ctx.home / "mod"
    _compile_lean(
        prefix,
        root,
        "Sol.lean",
        "set_option linter.unusedVariables false\n"
        "theorem U.thm.{u, v} {a : Sort u} (b : Sort v) : True := True.intro\n"
        "theorem M.thm (n : Nat) : n = n := rfl\n",
    )
    sol_u = _export_module(prefix, root, "Sol", ["U.thm"], ctx.home / "sol_u.exp")
    sol_m = _export_module(prefix, root, "Sol", ["M.thm"], ctx.home / "sol_m.exp")

    # Caller file: universe names swapped & renamed ({b, a} vs {u, v}), binder names & BinderInfo flipped!
    caller_u = ctx.home / "CallerU.lean"
    caller_u.write_text(
        "set_option linter.unusedVariables false\n"
        "theorem my_u.{b, a} (x : Sort b) {y : Sort a} : True := sorry\n",
        encoding="utf-8",
    )
    # Caller file with explicit Expr.mdata in theorem type via a tiny term elaborator
    caller_m = ctx.home / "CallerM.lean"
    caller_m.write_text(
        "import Lean\n"
        "elab \"with_meta \" t:term : term => do\n"
        "  let e ← Lean.Elab.Term.elabTerm t none\n"
        "  return Lean.Expr.mdata (Lean.KVMap.empty.insert `tag (.ofBool true)) e\n"
        "theorem my_m (k : Nat) : with_meta (k = k) := sorry\n",
        encoding="utf-8",
    )

    if not ctx.without_helper:
        helper = _require_helper(ctx)
        # 1. Universe reorder + rename + binder rename -> helper maps {b,a} -> {u,v} -> comparator ACCEPTS!
        run_u = ctx.home / "run_u"
        run_u.mkdir()
        rc, recs, err = _run_helper_challenge(
            helper, prefix, run_u, caller_u, None,
            {"axioms": [], "export": str(sol_u), "paths": [], "permitted": [], "targets": _fixed_targets(), "theorem": "U.thm"},
        )
        same(rc, 0, f"helper univ failed: {recs} {err}")
        same(len(recs), 2)
        same(recs[1]["theorem"], "U.thm")
        crc, out, cerr = _run_real_comparator(prefix, run_u, run_u / "challenge.json", run_u / "challenge", sol_u)
        same(crc, 0, f"comparator rejected univ/binder rename: {out} {cerr}")
        # Canary must fail forbidden_axiom (sorryAx)
        can_rc, _, can_err = _run_real_comparator(prefix, run_u / "can", run_u / "canary.json", run_u / "canary", run_u / "canary")
        same(can_rc, 1)
        check("Illegal axiom detected: 'sorryAx'" in can_err, f"canary stderr: {can_err}")

        # 2. Metadata -> helper + comparator ACCEPT!
        run_m = ctx.home / "run_m"
        run_m.mkdir()
        rc2, recs2, err2 = _run_helper_challenge(
            helper, prefix, run_m, caller_m, None,
            {"axioms": [], "export": str(sol_m), "paths": [], "permitted": [], "targets": _fixed_targets(), "theorem": "M.thm"},
        )
        same(rc2, 0, f"helper mdata failed: {recs2} {err2}")
        crc2, out2, cerr2 = _run_real_comparator(prefix, run_m, run_m / "challenge.json", run_m / "challenge", sol_m)
        same(crc2, 0, f"comparator rejected mdata: {out2} {cerr2}")
    else:
        # Direct leanexport + lake comparator verification of D3's expectations
        _compile_lean(
            prefix, root, "ChU_ok.lean",
            "set_option linter.unusedVariables false\n"
            "theorem U.thm.{u, v} (x : Sort u) {y : Sort v} : True := sorry\n",
        )
        _compile_lean(
            prefix, root, "ChU_bad.lean",
            "set_option linter.unusedVariables false\n"
            "theorem U.thm.{v, u} (x : Sort v) {y : Sort u} : True := sorry\n",
        )
        _compile_lean(
            prefix, root, "ChM_ok.lean",
            "import Lean\n"
            "elab \"with_meta \" t:term : term => do\n"
            "  let e ← Lean.Elab.Term.elabTerm t none\n"
            "  return Lean.Expr.mdata (Lean.KVMap.empty.insert `tag (.ofBool true)) e\n"
            "theorem M.thm (k : Nat) : with_meta (k = k) := sorry\n",
        )
        ch_u_ok = _export_module(prefix, root, "ChU_ok", ["U.thm"], ctx.home / "chu_ok.exp")
        ch_u_bad = _export_module(prefix, root, "ChU_bad", ["U.thm"], ctx.home / "chu_bad.exp")
        ch_m_ok = _export_module(prefix, root, "ChM_ok", ["M.thm"], ctx.home / "chm_ok.exp")
        cfg_u = _write_cmp_cfg(ctx.home / "cfg_u.json", "U.thm", [])
        cfg_m = _write_cmp_cfg(ctx.home / "cfg_m.json", "M.thm", [])

        rc_ok, o1, e1 = _run_real_comparator(prefix, ctx.home / "c1", cfg_u, ch_u_ok, sol_u)
        same(rc_ok, 0, f"simultaneous univ + binder rename must pass: {o1} {e1}")
        rc_bad, _, e2 = _run_real_comparator(prefix, ctx.home / "c2", cfg_u, ch_u_bad, sol_u)
        same(rc_bad, 1, "un-renamed swapped universe names must be refused by comparator")
        check("statement do not match" in e2, f"unexpected stderr: {e2}")
        rc_m, o3, e3 = _run_real_comparator(prefix, ctx.home / "c3", cfg_m, ch_m_ok, sol_m)
        same(rc_m, 0, f"mdata in challenge statement must pass: {o3} {e3}")


def _case_real_statement_differs_and_other_def(ctx: Ctx) -> None:
    """Comparator refuses different statement AND same words over a different definition."""
    prefix = _lean_prefix()
    sol_root = ctx.home / "sol"
    ch_root = ctx.home / "ch"
    _compile_lean(
        prefix, sol_root, "PkgDef.lean",
        "def PkgDef.f (n : Nat) : Nat := n + 1\n"
        "theorem PkgDef.t : PkgDef.f 0 = 1 := rfl\n",
    )
    sol_exp = _export_module(prefix, sol_root, "PkgDef", ["PkgDef.t"], ctx.home / "sol.exp")

    # Different definition with the exact same name & statement words!
    _compile_lean(
        prefix, ch_root, "PkgDef.lean",
        "def PkgDef.f (n : Nat) : Nat := n + 2\n",
    )
    caller_other_def = ch_root / "CallerOtherDef.lean"
    caller_other_def.write_text("import PkgDef\ntheorem my_t : PkgDef.f 0 = 1 := sorry\n", encoding="utf-8")

    if not ctx.without_helper:
        helper = _require_helper(ctx)
        run_d = ctx.home / "run_d"
        run_d.mkdir()
        rc, recs, err = _run_helper_challenge(
            helper, prefix, run_d, caller_other_def, None,
            {"axioms": [], "export": str(sol_exp), "paths": [], "permitted": [], "targets": _fixed_targets(), "theorem": "PkgDef.t"},
            extra_lean_path=[ch_root],
        )
        same(rc, 0, f"helper should build challenge for comparator to refuse: {recs} {err}")
        crc, _, cerr = _run_real_comparator(prefix, run_d, run_d / "challenge.json", run_d / "challenge", sol_exp)
        same(crc, 1, "comparator MUST refuse same words over different definition!")
    else:
        _compile_lean(
            prefix, ch_root, "ChOther.lean",
            "import PkgDef\ntheorem PkgDef.t : PkgDef.f 0 = 1 := sorry\n",
        )
        ch_exp = _export_module(prefix, ch_root, "ChOther", ["PkgDef.t"], ctx.home / "ch_other.exp")
        cfg = _write_cmp_cfg(ctx.home / "cfg.json", "PkgDef.t", [])
        crc, _, cerr = _run_real_comparator(prefix, ctx.home / "cmp", cfg, ch_exp, sol_exp)
        same(crc, 1, f"comparator MUST refuse same words over different definition! stderr={cerr}")


def _case_real_t_taken_and_imported(ctx: Ctx) -> None:
    """T taken (same theorem -> ok, different statement / axiom -> name_taken) and T imported from package."""
    prefix = _lean_prefix()
    pkg_root = ctx.home / "pkg"
    _compile_lean(
        prefix, pkg_root, "MyPkg.lean",
        "def MyPkg.inc (n : Nat) : Nat := n + 1\n"
        "theorem MyPkg.goal : MyPkg.inc 0 = 1 := rfl\n",
    )
    sol_exp = _export_module(prefix, pkg_root, "MyPkg", ["MyPkg.goal"], ctx.home / "sol.exp")

    f_import = ctx.home / "Imp.lean"
    f_import.write_text("import MyPkg\n", encoding="utf-8")

    if not ctx.without_helper:
        helper = _require_helper(ctx)
        # 1. T imported from package (under src/ subdir path per E3 v2.3) -> stays, package_modules = ["MyPkg"], comparator ACCEPTS!
        r1 = ctx.home / "r_imp"
        r1.mkdir()
        rc, recs, err = _run_helper_challenge(
            helper, prefix, r1, f_import, "MyPkg.goal",
            {"axioms": [], "export": str(sol_exp), "paths": ["src/MyPkg.lean"], "permitted": [], "targets": _fixed_targets(), "theorem": "MyPkg.goal"},
            extra_lean_path=[pkg_root],
        )
        same(rc, 0, f"T imported failed: {recs} {err}")
        same(recs[1]["package_modules"], ["MyPkg"])
        crc, out, cerr = _run_real_comparator(prefix, r1, r1 / "challenge.json", r1 / "challenge", sol_exp)
        same(crc, 0, f"T imported comparator failed: {out} {cerr}")

        # 1b. T already stated directly in FILE under target name T with matching statement S -> stays, comparator ACCEPTS!
        _compile_lean(prefix, pkg_root, "SameSol.lean", "theorem SameSol.t (n : Nat) : n = n := rfl\n")
        sol_same = _export_module(prefix, pkg_root, "SameSol", ["SameSol.t"], ctx.home / "sol_same.exp")
        f_same = ctx.home / "SameDirect.lean"
        f_same.write_text("theorem SameSol.t (k : Nat) : k = k := sorry\n", encoding="utf-8")
        rsame = ctx.home / "r_same"
        rsame.mkdir()
        rcs, recss, errs = _run_helper_challenge(
            helper, prefix, rsame, f_same, None,
            {"axioms": [], "export": str(sol_same), "paths": [], "permitted": [], "targets": _fixed_targets(), "theorem": "SameSol.t"},
        )
        same(rcs, 0, f"T already stated with same S failed: {recss} {errs}")
        crcs, os_, es_ = _run_real_comparator(prefix, rsame, rsame / "challenge.json", rsame / "challenge", sol_same)
        same(crcs, 0, f"comparator rejected direct-same T: {os_} {es_}")

        # 2. T taken by different statement -> name_taken (rc 1)
        f_td2 = ctx.home / "TakenDiff2.lean"
        f_td2.write_text(
            "def MyPkg.inc (n : Nat) : Nat := n + 1\n"
            "theorem MyPkg.goal : True := True.intro\n"
            "theorem c : MyPkg.inc 0 = 1 := sorry\n",
            encoding="utf-8",
        )
        r2 = ctx.home / "r_td"
        r2.mkdir()
        rc2, recs2, _ = _run_helper_challenge(
            helper, prefix, r2, f_td2, "c",
            {"axioms": [], "export": str(sol_exp), "paths": [], "permitted": [], "targets": _fixed_targets(), "theorem": "MyPkg.goal"},
        )
        same(rc2, 1, f"T taken different must return 1: {recs2}")
        same(recs2[1]["cause"], "name_taken")

        # 3. T taken by an axiom -> name_taken (rc 1)
        _compile_lean(prefix, pkg_root, "AxSol.lean", "theorem Target.t : True := True.intro\n")
        sol_ax = _export_module(prefix, pkg_root, "AxSol", ["Target.t"], ctx.home / "sol_ax.exp")
        f_tax = ctx.home / "TakenAx2.lean"
        f_tax.write_text("axiom Target.t : True\n", encoding="utf-8")
        r3 = ctx.home / "r_tax"
        r3.mkdir()
        rc3, recs3, _ = _run_helper_challenge(
            helper, prefix, r3, f_tax, "Target.t",
            {"axioms": [], "export": str(sol_ax), "paths": [], "permitted": [], "targets": _fixed_targets(), "theorem": "Target.t"},
        )
        same(rc3, 1, f"T taken by axiom must return 1: {recs3}")
        same(recs3[1]["cause"], "name_taken")
    else:
        # Oracle check: importing MyPkg directly gives MyPkg.goal, comparator accepts; axiom vs theorem refused
        _compile_lean(prefix, pkg_root, "ChImp.lean", "import MyPkg\n")
        ch_imp = _export_module(prefix, pkg_root, "ChImp", ["MyPkg.goal"], ctx.home / "ch_imp.exp")
        cfg = _write_cmp_cfg(ctx.home / "cfg_imp.json", "MyPkg.goal", [])
        crc, o, e = _run_real_comparator(prefix, ctx.home / "cmp_imp", cfg, ch_imp, sol_exp)
        same(crc, 0, f"imported T must pass comparator: {o} {e}")


def _case_real_names_guillemet_private_unprintable(ctx: Ctx) -> None:
    """Names in «», private declarations, and names that String.toName does not give back."""
    prefix = _lean_prefix()
    root = ctx.home / "names"
    _compile_lean(
        prefix, root, "SolNames.lean",
        "theorem «my special thm» : True := True.intro\n"
        "theorem Foo.«bar baz» : True := True.intro\n"
        "theorem Plain.t : True := True.intro\n",
    )
    sol_g1 = _export_module(prefix, root, "SolNames", ["«my special thm»"], ctx.home / "g1.exp")
    sol_g2 = _export_module(prefix, root, "SolNames", ["Foo.«bar baz»"], ctx.home / "g2.exp")
    sol_p = _export_module(prefix, root, "SolNames", ["Plain.t"], ctx.home / "p.exp")

    f_priv = ctx.home / "Priv.lean"
    f_priv.write_text("private theorem hidden_claim : True := sorry\n", encoding="utf-8")

    # Verify String.toName non-round-tripping names directly in Lean 4.35.0
    out_toname = _lean_eval(
        prefix,
        "def rt (n : Lean.Name) : Bool := n.toString.toName == n\n"
        "#eval rt (Lean.Name.mkStr1 \"«foo»\")\n"
        "#eval rt (Lean.Name.mkStr1 \"a»b\")\n"
        "#eval rt (Lean.Name.mkStr1 \"my special thm\")\n"
        "#eval rt (Lean.Name.mkStr2 \"Foo\" \"bar baz\")\n",
    )
    lines = [ln.strip() for ln in out_toname.splitlines() if ln.strip()]
    same(lines, ["false", "false", "true", "true"], f"String.toName roundtrip oracle: {lines}")

    if not ctx.without_helper:
        helper = _require_helper(ctx)
        # 1. «» names -> accepted by helper + comparator
        for label, sol_f, tname in (("g1", sol_g1, "«my special thm»"), ("g2", sol_g2, "Foo.«bar baz»")):
            rd = ctx.home / f"r_{label}"
            rd.mkdir()
            rc, recs, err = _run_helper_challenge(
                helper, prefix, rd, f_priv, None,
                {"axioms": [], "export": str(sol_f), "paths": [], "permitted": [], "targets": _fixed_targets(), "theorem": tname},
            )
            same(rc, 0, f"guillemet {tname} failed: {recs} {err}")
            crc, o, e = _run_real_comparator(prefix, rd, rd / "challenge.json", rd / "challenge", sol_f)
            same(crc, 0, f"comparator rejected guillemet {tname}: {o} {e}")

        # 2. Private declaration selected by user-facing name -> accepted!
        rdp = ctx.home / "r_priv"
        rdp.mkdir()
        rcp, recsp, errp = _run_helper_challenge(
            helper, prefix, rdp, f_priv, "hidden_claim",
            {"axioms": [], "export": str(sol_p), "paths": [], "permitted": [], "targets": _fixed_targets(), "theorem": "Plain.t"},
        )
        same(rcp, 0, f"private decl failed: {recsp} {errp}")
        crcp, op, ep = _run_real_comparator(prefix, rdp, rdp / "challenge.json", rdp / "challenge", sol_p)
        same(crcp, 0, f"comparator rejected private-source challenge: {op} {ep}")

        # 3. Unprintable name (does not come back from String.toName) -> unprintable_name!
        rdu = ctx.home / "r_unp"
        rdu.mkdir()
        rcu, recsu, _ = _run_helper_challenge(
            helper, prefix, rdu, f_priv, None,
            {"axioms": [], "export": str(sol_p), "paths": [], "permitted": [], "targets": _fixed_targets(), "theorem": "««foo»»"},
        )
        same(rcu, 1, f"unprintable name should exit 1: {recsu}")
        check(recsu[1]["cause"] in ("unprintable_name", "challenge_mismatch"), f"unexpected cause: {recsu}")
    else:
        _compile_lean(
            prefix, root, "ChNames.lean",
            "theorem «my special thm» : True := sorry\n"
            "theorem Foo.«bar baz» : True := sorry\n",
        )
        ch_g1 = _export_module(prefix, root, "ChNames", ["«my special thm»"], ctx.home / "chg1.exp")
        ch_g2 = _export_module(prefix, root, "ChNames", ["Foo.«bar baz»"], ctx.home / "chg2.exp")
        for label, ch_f, sol_f, tname in (("g1", ch_g1, sol_g1, "«my special thm»"), ("g2", ch_g2, sol_g2, "Foo.«bar baz»")):
            cfg = _write_cmp_cfg(ctx.home / f"cfg_{label}.json", tname, [])
            crc, o, e = _run_real_comparator(prefix, ctx.home / f"cmp_{label}", cfg, ch_f, sol_f)
            same(crc, 0, f"guillemet {tname} comparator failed: {o} {e}")


def _case_real_module_prelude_sorry_axiom_canary(ctx: Ctx) -> None:
    """module behind comment, prelude, sorry as proof + inside def + in type, axiom as statement, fvapi.canary taken."""
    prefix = _lean_prefix()
    root = ctx.home / "special"
    _compile_lean(
        prefix, root, "SharedBad.lean",
        "def badDef : Nat := sorry\n",
    )
    _compile_lean(
        prefix, root, "SolSpec.lean",
        "import SharedBad\n"
        "theorem Demo.ok : ∀ n : Nat, n = n := fun _ => rfl\n"
        "theorem Demo.usesBadDef : badDef = badDef := rfl\n",
    )
    sol_ok = _export_module(prefix, root, "SolSpec", ["Demo.ok"], ctx.home / "sol_ok.exp")
    sol_sdef = _export_module(prefix, root, "SolSpec", ["Demo.usesBadDef"], ctx.home / "sol_sdef.exp")

    f_mod = ctx.home / "ModBehindComment.lean"
    f_mod.write_text("-- a comment\n/- block -/\nmodule\npublic theorem t : True := True.intro\n", encoding="utf-8")
    f_mod_empty = ctx.home / "ModEmpty.lean"
    f_mod_empty.write_text("module\n", encoding="utf-8")
    f_mod_ambig = ctx.home / "ModAmbig.lean"
    f_mod_ambig.write_text("module\npublic theorem a : True := True.intro\npublic theorem b : True := True.intro\n", encoding="utf-8")
    f_prelude = ctx.home / "PreludeOnly.lean"
    f_prelude.write_text("prelude\naxiom P : Prop\ntheorem t : P → P := fun h => h\n", encoding="utf-8")
    f_pre_empty = ctx.home / "PreludeEmpty.lean"
    f_pre_empty.write_text("prelude\n", encoding="utf-8")
    f_pre_ambig = ctx.home / "PreludeAmbig.lean"
    f_pre_ambig.write_text(
        "prelude\naxiom P : Prop\ntheorem a : P → P := fun h => h\ntheorem b : P → P := fun h => h\n",
        encoding="utf-8",
    )
    f_mod_pre_empty = ctx.home / "ModPreludeEmpty.lean"
    f_mod_pre_empty.write_text("module\nprelude\n", encoding="utf-8")
    f_mod_pre_thm = ctx.home / "ModPreludeThm.lean"
    f_mod_pre_thm.write_text(
        "module\nprelude\npublic axiom P : Prop\npublic theorem t : P → P := fun h => h\n",
        encoding="utf-8",
    )
    f_sorry_type = ctx.home / "SorryType.lean"
    f_sorry_type.write_text("theorem t : (sorry : Prop) := sorry\n", encoding="utf-8")
    f_axiom = ctx.home / "AxStmt.lean"
    f_axiom.write_text("axiom my_stmt : ∀ n : Nat, n = n\n", encoding="utf-8")
    f_canary_taken = ctx.home / "CanaryTaken.lean"
    f_canary_taken.write_text(
        "theorem fvapi.canary : True := True.intro\n"
        "theorem my_stmt : ∀ n : Nat, n = n := sorry\n",
        encoding="utf-8",
    )

    if not ctx.without_helper:
        helper = _require_helper(ctx)
        # 1. module behind comment -> module_file (rc 2)
        rc, recs, _ = _run_helper_challenge(helper, prefix, ctx.home / "rmod", f_mod, None, None)
        same(rc, 2, f"module file should exit 2: {recs}")
        same(recs[0]["cause"], "module_file")

        # 1b. D2 v2.8/v2.10: module_file BEFORE incomplete_environment AND BEFORE statement selection
        for lbl, fpath, thm in (
            ("mod-empty", f_mod_empty, None),
            ("mod-ambig", f_mod_ambig, None),
            ("mod-missing-thm", f_mod, "no_such_thm"),
            ("mod-prelude-empty", f_mod_pre_empty, None),
            ("mod-prelude-thm", f_mod_pre_thm, None),
        ):
            rc_m, recs_m, _ = _run_helper_challenge(helper, prefix, ctx.home / f"r-{lbl}", fpath, thm, None)
            same(rc_m, 2, f"{lbl} should exit 2: {recs_m}")
            same(recs_m[0]["cause"], "module_file", f"{lbl}: module_file must precede incomplete_environment and selection (D2 v2.10): {recs_m}")

        # 2. prelude -> incomplete_environment (rc 2)
        rc, recs, _ = _run_helper_challenge(helper, prefix, ctx.home / "rpre", f_prelude, None, None)
        same(rc, 2, f"prelude file should exit 2: {recs}")
        same(recs[0]["cause"], "incomplete_environment")

        # 2b. D2 v2.8: incomplete_environment BEFORE statement selection (0 decls, 2 decls, nonexistent THEOREM)
        for lbl, fpath, thm in (
            ("pre-empty", f_pre_empty, None),
            ("pre-ambig", f_pre_ambig, None),
            ("pre-missing-thm", f_prelude, "no_such_thm"),
        ):
            rc_p, recs_p, _ = _run_helper_challenge(helper, prefix, ctx.home / f"r-{lbl}", fpath, thm, None)
            same(rc_p, 2, f"{lbl} should exit 2: {recs_p}")
            same(
                recs_p[0]["cause"],
                "incomplete_environment",
                f"{lbl}: incomplete_environment must precede statement selection (D2 v2.8): {recs_p}",
            )

        # 3. sorry in statement TYPE -> incomplete_statement (rc 2)
        rc, recs, _ = _run_helper_challenge(helper, prefix, ctx.home / "rst", f_sorry_type, None, None)
        same(rc, 2, f"sorry in type should exit 2: {recs}")
        same(recs[0]["cause"], "incomplete_statement")

        # 4. axiom as statement -> challenge has `theorem Demo.ok : S := sorry` -> comparator ACCEPTS!
        ra = ctx.home / "rax"
        ra.mkdir()
        rc, recs, err = _run_helper_challenge(
            helper, prefix, ra, f_axiom, None,
            {"axioms": [], "export": str(sol_ok), "paths": [], "permitted": [], "targets": _fixed_targets(), "theorem": "Demo.ok"},
        )
        same(rc, 0, f"axiom as statement failed: {recs} {err}")
        crc, o, e = _run_real_comparator(prefix, ra, ra / "challenge.json", ra / "challenge", sol_ok)
        same(crc, 0, f"comparator rejected axiom-as-statement challenge: {o} {e}")

        # 5. sorry inside definition -> D2 allows (not in type), comparator REFUSES with Illegal axiom detected: 'sorryAx'!
        f_sdef = ctx.home / "CallerSDef.lean"
        f_sdef.write_text(
            "import SharedBad\n"
            "theorem my_sdef : badDef = badDef := sorry\n",
            encoding="utf-8",
        )
        rsd = ctx.home / "rsd"
        rsd.mkdir()
        rc_sd, recs_sd, err_sd = _run_helper_challenge(
            helper, prefix, rsd, f_sdef, None,
            {"axioms": [], "export": str(sol_sdef), "paths": [], "permitted": [], "targets": _fixed_targets(), "theorem": "Demo.usesBadDef"},
            extra_lean_path=[root],
        )
        same(rc_sd, 0, f"sorry-in-def helper failed: {recs_sd} {err_sd}")
        crc_sd, _, cerr_sd = _run_real_comparator(prefix, rsd, rsd / "challenge.json", rsd / "challenge", sol_sdef)
        same(crc_sd, 1, "sorry inside definition must be refused by comparator")
        check("Illegal axiom detected: 'sorryAx'" in cerr_sd, f"expected sorryAx error, got: {cerr_sd}")

        # 6. comment mentioning `module` is NOT a module file -> succeeds!
        f_notmod = ctx.home / "NotMod.lean"
        f_notmod.write_text("-- module\ntheorem my_stmt : ∀ n : Nat, n = n := sorry\n", encoding="utf-8")
        rnm = ctx.home / "rnm"
        rnm.mkdir()
        rc_nm, recs_nm, err_nm = _run_helper_challenge(
            helper, prefix, rnm, f_notmod, None,
            {"axioms": [], "export": str(sol_ok), "paths": [], "permitted": [], "targets": _fixed_targets(), "theorem": "Demo.ok"},
        )
        same(rc_nm, 0, f"comment mentioning module must not be rejected as module_file: {recs_nm} {err_nm}")

        # 7. fvapi.canary taken -> helper picks numbered canary, comparator refuses canary with sorryAx & accepts challenge!
        rcan = ctx.home / "rcan"
        rcan.mkdir()
        rc, recs, err = _run_helper_challenge(
            helper, prefix, rcan, f_canary_taken, "my_stmt",
            {"axioms": [], "export": str(sol_ok), "paths": [], "permitted": [], "targets": _fixed_targets(), "theorem": "Demo.ok"},
        )
        same(rc, 0, f"fvapi.canary taken failed: {recs} {err}")
        check(recs[1]["canary"] != "fvapi.canary", f"canary name collided with existing fvapi.canary: {recs[1]}")
        crc, o, e = _run_real_comparator(prefix, rcan, rcan / "challenge.json", rcan / "challenge", sol_ok)
        same(crc, 0, f"challenge with fvapi.canary taken failed: {o} {e}")
        canc, _, cane = _run_real_comparator(prefix, rcan / "can", rcan / "canary.json", rcan / "canary", rcan / "canary")
        same(canc, 1)
        check("Illegal axiom detected: 'sorryAx'" in cane, f"canary with taken name stderr: {cane}")
    else:
        # Oracle verification:
        # (a) sorry inside imported definition -> comparator refuses with Illegal axiom detected: 'sorryAx'!
        _compile_lean(
            prefix, root, "ChSDef.lean",
            "import SharedBad\n"
            "theorem Demo.usesBadDef : badDef = badDef := sorry\n",
        )
        ch_sdef = _export_module(prefix, root, "ChSDef", ["Demo.usesBadDef"], ctx.home / "ch_sdef.exp")
        cfg_sdef = _write_cmp_cfg(ctx.home / "cfg_sdef.json", "Demo.usesBadDef", [])
        rc_sd, _, err_sd = _run_real_comparator(prefix, ctx.home / "cmp_sd", cfg_sdef, ch_sdef, sol_sdef)
        same(rc_sd, 1, "sorry inside definition must be refused by comparator")
        check("Illegal axiom detected: 'sorryAx'" in err_sd, f"expected sorryAx error, got: {err_sd}")

        # (b) numbered canary when fvapi.canary is taken -> comparator refuses with Illegal axiom detected: 'sorryAx'
        _compile_lean(
            prefix, root, "ChCanNum.lean",
            "theorem fvapi.canary : True := True.intro\n"
            "theorem fvapi.canary0 : False := sorry\n",
        )
        ch_can = _export_module(prefix, root, "ChCanNum", ["fvapi.canary0"], ctx.home / "ch_can.exp")
        cfg_can = _write_cmp_cfg(ctx.home / "cfg_can.json", "fvapi.canary0", [])
        rc_c, _, err_c = _run_real_comparator(prefix, ctx.home / "cmp_can", cfg_can, ch_can, ch_can)
        same(rc_c, 1)
        check("Illegal axiom detected: 'sorryAx'" in err_c, f"canary error: {err_c}")

        # (c) Verify `module` behind comment, empty `module`, empty `prelude`, and combined `module`+`prelude` compile in Lean 4.35.0
        _compile_lean(prefix, root, "ModCheck.lean", "-- comment\n/- block -/\nmodule\npublic theorem t : True := True.intro\n")
        _compile_lean(prefix, root, "ModEmptyCheck.lean", "module\n")
        _compile_lean(prefix, root, "PreEmptyCheck.lean", "prelude\n")
        _compile_lean(prefix, root, "ModPreEmptyCheck.lean", "module\nprelude\n")
        _compile_lean(prefix, root, "ModPreThmCheck.lean", "module\nprelude\npublic axiom P : Prop\npublic theorem t : P → P := fun h => h\n")


def _case_real_axioms_more_fewer_none_forged(ctx: Ctx) -> None:
    """Axioms: more, fewer, none, forged (solution uses Classical.choice / propext / none)."""
    prefix = _lean_prefix()
    root = ctx.home / "ax"
    _compile_lean(
        prefix, root, "SolAx.lean",
        "theorem Ax.none : True := True.intro\n"
        "theorem Ax.prop : (True ↔ True) → True = True := fun h => propext h\n"
        "theorem Ax.choice : ∀ P : Prop, P ∨ ¬ P := fun P => Classical.em P\n",
    )
    sol_none = _export_module(prefix, root, "SolAx", ["Ax.none"], ctx.home / "sol_none.exp")
    sol_prop = _export_module(prefix, root, "SolAx", ["Ax.prop", "propext"], ctx.home / "sol_prop.exp")
    sol_choice = _export_module(prefix, root, "SolAx", ["Ax.choice", "propext", "Classical.choice", "Quot.sound"], ctx.home / "sol_choice.exp")

    _compile_lean(
        prefix, root, "ChAx.lean",
        "theorem Ax.none : True := sorry\n"
        "theorem Ax.prop : (True ↔ True) → True = True := sorry\n"
        "theorem Ax.choice : ∀ P : Prop, P ∨ ¬ P := sorry\n",
    )
    ch_none = _export_module(prefix, root, "ChAx", ["Ax.none"], ctx.home / "ch_none.exp")
    ch_prop = _export_module(prefix, root, "ChAx", ["Ax.prop", "propext", "Classical.choice", "Quot.sound"], ctx.home / "ch_prop.exp")
    ch_choice = _export_module(prefix, root, "ChAx", ["Ax.choice", "propext", "Classical.choice", "Quot.sound"], ctx.home / "ch_choice.exp")

    # 1. None permitted on axiom-free proof -> ACCEPT (rc 0)
    rc, o, e = _run_real_comparator(prefix, ctx.home / "c1", _write_cmp_cfg(ctx.home / "c1.json", "Ax.none", []), ch_none, sol_none)
    same(rc, 0, f"axiom-free with [] failed: {o} {e}")

    # 2. More permitted (all 3) when proof uses only propext -> ACCEPT (rc 0)
    # Note: comparator requires every permitted axiom to exist in BOTH exports; here sol_prop has propext only,
    # so caller ∩ X = ["propext"] -> ACCEPT (rc 0); on sol_choice with all 3 -> ACCEPT (rc 0)
    rc, o, e = _run_real_comparator(prefix, ctx.home / "c2", _write_cmp_cfg(ctx.home / "c2.json", "Ax.prop", ["propext"]), ch_prop, sol_prop)
    same(rc, 0, f"propext permitted failed: {o} {e}")
    rc, o, e = _run_real_comparator(prefix, ctx.home / "c2b", _write_cmp_cfg(ctx.home / "c2b.json", "Ax.choice", ["propext", "Classical.choice", "Quot.sound"]), ch_choice, sol_choice)
    same(rc, 0, f"all 3 axioms permitted failed: {o} {e}")

    # 3. Fewer permitted (propext + Quot.sound, omitting Classical.choice) -> REFUSE Classical.choice
    rc, _, e = _run_real_comparator(prefix, ctx.home / "c3", _write_cmp_cfg(ctx.home / "c3.json", "Ax.choice", ["propext", "Quot.sound"]), ch_choice, sol_choice)
    same(rc, 1, "Classical.choice must be refused when only propext+Quot.sound permitted")
    check("Illegal axiom detected: 'Classical.choice'" in e, f"expected Classical.choice error: {e}")

    # 3b. Even fewer permitted (propext only) -> REFUSE Illegal axiom detected
    rc, _, e = _run_real_comparator(prefix, ctx.home / "c3b", _write_cmp_cfg(ctx.home / "c3b.json", "Ax.choice", ["propext"]), ch_choice, sol_choice)
    same(rc, 1, "Ax.choice must be refused when only propext permitted")
    check("Illegal axiom detected:" in e, f"expected Illegal axiom detected: {e}")

    # 4. None permitted ([]) when proof uses propext -> REFUSE (forbidden_axiom)
    rc, _, e = _run_real_comparator(prefix, ctx.home / "c4", _write_cmp_cfg(ctx.home / "c4.json", "Ax.prop", []), ch_prop, sol_prop)
    same(rc, 1, "propext must be refused when permitted_axioms is []")
    check("Illegal axiom detected: 'propext'" in e, f"expected propext error: {e}")

    # 5. When running with real HELPER, run helper -> comparator end-to-end on more/fewer/none/forged
    if not ctx.without_helper:
        helper = _require_helper(ctx)
        f_ax = ctx.home / "CallerAx.lean"
        f_ax.write_text(
            "theorem c_none : True := sorry\n"
            "theorem c_prop : (True ↔ True) → True = True := sorry\n"
            "theorem c_choice : ∀ P : Prop, P ∨ ¬ P := sorry\n",
            encoding="utf-8",
        )
        # more: caller permits all 3, X has propext -> helper intersects to [propext] -> comparator ACCEPT
        r_more = ctx.home / "r_more"
        r_more.mkdir()
        rc, recs, err = _run_helper_challenge(
            helper, prefix, r_more, f_ax, "c_prop",
            {"axioms": ["propext"], "export": str(sol_prop), "paths": [], "permitted": ["propext", "Classical.choice", "Quot.sound"], "targets": _fixed_targets(), "theorem": "Ax.prop"},
        )
        same(rc, 0, f"helper axioms more failed: {recs} {err}")
        same(recs[1]["permitted_axioms"], ["propext"])
        crc, o, e = _run_real_comparator(prefix, r_more, r_more / "challenge.json", r_more / "challenge", sol_prop)
        same(crc, 0, f"comparator axioms more failed: {o} {e}")

        # fewer / forged: proof uses Classical.choice, caller permits only propext+Quot.sound -> comparator REFUSES
        r_few = ctx.home / "r_few"
        r_few.mkdir()
        rc, recs, err = _run_helper_challenge(
            helper, prefix, r_few, f_ax, "c_choice",
            {"axioms": ["Classical.choice", "Quot.sound", "propext"], "export": str(sol_choice), "paths": [], "permitted": ["propext", "Quot.sound"], "targets": _fixed_targets(), "theorem": "Ax.choice"},
        )
        same(rc, 0, f"helper axioms fewer failed: {recs} {err}")
        same(set(recs[1]["permitted_axioms"]), {"propext", "Quot.sound"})
        crc, _, e = _run_real_comparator(prefix, r_few, r_few / "challenge.json", r_few / "challenge", sol_choice)
        same(crc, 1, "comparator must refuse Classical.choice when only propext+Quot.sound permitted")
        check("Illegal axiom detected: 'Classical.choice'" in e, f"unexpected stderr: {e}")

        # none: --axioms '' on axiom-free proof -> ACCEPT; on propext proof -> REFUSE
        r_none = ctx.home / "r_none"
        r_none.mkdir()
        rc, recs, err = _run_helper_challenge(
            helper, prefix, r_none, f_ax, "c_none",
            {"axioms": [], "export": str(sol_none), "paths": [], "permitted": [], "targets": _fixed_targets(), "theorem": "Ax.none"},
        )
        same(rc, 0, f"helper axioms none failed: {recs} {err}")
        crc, o, e = _run_real_comparator(prefix, r_none, r_none / "challenge.json", r_none / "challenge", sol_none)
        same(crc, 0, f"comparator axioms none failed: {o} {e}")


def _run_real_nanoda(prefix: Path, work_dir: Path, exp_path: Path, axioms: list[str]) -> tuple[int, str, str]:
    work_dir.mkdir(parents=True, exist_ok=True)
    cfg = work_dir / "nanoda.json"
    cfg.write_bytes(
        canonical_json({
            "export_file_path": str(exp_path),
            "nat_extension": True,
            "num_threads": 2,
            "permitted_axioms": axioms,
            "string_extension": True,
            "unpermitted_axiom_hard_error": True,
            "use_stdin": False,
        }) + b"\n"
    )
    res = subprocess.run(
        [str(prefix / "bin" / "nanoda_bin"), str(cfg)],
        cwd=str(work_dir),
        capture_output=True,
        text=True,
        timeout=90,
        check=False,
    )
    return res.returncode, res.stdout, res.stderr


def _case_real_rfl_axioms_empty(ctx: Ctx) -> None:
    """D4 v2.5 with real Lean 4.35.0 tools: theorem by `rfl` with `--axioms ''` -> pass (comparator [], nanoda ['propext'])."""
    from TestsU9.server import make_bundle
    from TestsU9.tools import make_clean_env, run_cli, stage_bin

    prefix = _lean_prefix()
    root = ctx.home / "rfl"
    _compile_lean(
        prefix, root, "SolRfl.lean",
        "theorem Rfl.eq_self (n : Nat) : n = n := rfl\n"
        "theorem Rfl.uses_propext : (True ↔ True) → True = True := fun h => propext h\n",
    )
    sol_rfl = _export_module(prefix, root, "SolRfl", ["Rfl.eq_self"], ctx.home / "sol_rfl.exp")
    sol_pe = _export_module(prefix, root, "SolRfl", ["Rfl.uses_propext", "propext"], ctx.home / "sol_pe.exp")

    # 1. Direct real-tool check: nanoda refuses [] (fixed targets declare propext), accepts ["propext"];
    #    comparator accepts rfl with [] and refuses uses_propext with []!
    _compile_lean(
        prefix, root, "ChRfl.lean",
        "theorem Rfl.eq_self (k : Nat) : k = k := sorry\n"
        "theorem Rfl.uses_propext : (True ↔ True) → True = True := sorry\n",
    )
    ch_rfl = _export_module(prefix, root, "ChRfl", ["Rfl.eq_self"], ctx.home / "ch_rfl.exp")
    ch_pe = _export_module(prefix, root, "ChRfl", ["Rfl.uses_propext"], ctx.home / "ch_pe.exp")

    crc_ok, o_ok, e_ok = _run_real_comparator(prefix, ctx.home / "cmp_ok", _write_cmp_cfg(ctx.home / "c_ok.json", "Rfl.eq_self", []), ch_rfl, sol_rfl)
    same(crc_ok, 0, f"comparator must accept rfl with []: {o_ok} {e_ok}")
    crc_pe, _, e_pe = _run_real_comparator(prefix, ctx.home / "cmp_pe", _write_cmp_cfg(ctx.home / "c_pe.json", "Rfl.uses_propext", []), ch_pe, sol_pe)
    same(crc_pe, 1, "comparator must refuse propext proof under []")
    check("Illegal axiom detected: 'propext'" in e_pe, f"expected propext refusal: {e_pe}")

    nrc_empty, _, _ = _run_real_nanoda(prefix, ctx.home / "nan_empty", sol_rfl, [])
    check(nrc_empty != 0, "real nanoda should refuse export with fixed targets when permitted_axioms is []")
    nrc_pe, no_pe, ne_pe = _run_real_nanoda(prefix, ctx.home / "nan_pe", sol_rfl, ["propext"])
    same(nrc_pe, 0, f"real nanoda must accept rfl export with ['propext']: {no_pe} {ne_pe}")
    nrc_pe2, no_pe2, ne_pe2 = _run_real_nanoda(prefix, ctx.home / "nan_pe2", sol_pe, ["propext"])
    same(nrc_pe2, 0, f"real nanoda must accept propext export with ['propext']: {no_pe2} {ne_pe2}")

    # 2. When running with real HELPER, run FVAPI end-to-end with `--axioms ''` over the real Lean toolchain!
    if not ctx.without_helper:
        helper = _require_helper(ctx)
        fvapi, _ = stage_bin(ctx.home / "e2e-bin", ctx.fvapi, helper)
        f_ch = ctx.home / "CallerRfl.lean"
        f_ch.write_text("theorem my_rfl (k : Nat) : k = k := sorry\n", encoding="utf-8")
        # Compute sd1 digest via real helper step 1
        r_probe = ctx.home / "probe-sd1"
        r_probe.mkdir()
        rc_p, recs_p, err_p = _run_helper_challenge(helper, prefix, r_probe, f_ch, None, None)
        same(rc_p, 0, f"helper step1 for rfl failed: {recs_p} {err_p}")
        sd1_rfl: str = recs_p[0]["statement_digest"]

        shipped_pid = str(load_shipped_profile()["id"])
        b_rfl = make_bundle(
            entry_id="real.rfl",
            profile_id=shipped_pid,
            statement_digest=sd1_rfl,
            target_decl="Rfl.eq_self",
            target_module="SolRfl",
            target_spec="real.rfl",
            export_bytes=sol_rfl.read_bytes(),
            export_axioms=["propext"],
            proof_axioms=[],
        )
        bdir = b_rfl.materialize_dir(ctx.home / "e2e-dir")
        e2e_home = ctx.home / "e2e-env" / "home"
        e2e_home.mkdir(parents=True, exist_ok=True)
        env = make_clean_env(ctx.home / "e2e-env", home_dir=e2e_home, sysroot=prefix)
        res = run_cli(
            fvapi,
            ["--json", "verify", str(bdir), "--challenge", str(f_ch), "--axioms", "", "--export", str(sol_rfl)],
            env,
            timeout=300.0,
        )
        same(res.rc, 0, f"end-to-end real rfl --axioms '' failed: {res.stdout} {res.stderr}")
        obj = res.json_obj()
        same(obj["verdict"], "pass")
        same(obj["export"]["from"], "file")
        same(obj["axioms"]["permitted"], [])
        same(obj["receipt"]["permitted_axioms"], [])
        check("leanchecker" in obj["accepted_by"] and "nanoda" in obj["accepted_by"], f"accepted_by missing nanoda: {obj['accepted_by']}")

        # Negative end-to-end control: proof using propext with `--axioms ''` MUST fail with forbidden_axiom (comparator rejects, nanoda does not!)
        f_pe = ctx.home / "CallerPe.lean"
        f_pe.write_text("theorem my_pe : (True ↔ True) → True = True := sorry\n", encoding="utf-8")
        r_probe_pe = ctx.home / "probe-sd1-pe"
        r_probe_pe.mkdir()
        rc_pp, recs_pp, err_pp = _run_helper_challenge(helper, prefix, r_probe_pe, f_pe, None, None)
        same(rc_pp, 0, f"helper step1 for propext failed: {recs_pp} {err_pp}")
        b_pe = make_bundle(
            entry_id="real.pe",
            profile_id=shipped_pid,
            statement_digest=str(recs_pp[0]["statement_digest"]),
            target_decl="Rfl.uses_propext",
            target_module="SolRfl",
            target_spec="real.pe",
            export_bytes=sol_pe.read_bytes(),
            export_axioms=["propext"],
            proof_axioms=["propext"],
        )
        bdir_pe = b_pe.materialize_dir(ctx.home / "e2e-dir-pe")
        res_pe = run_cli(
            fvapi,
            ["--json", "verify", str(bdir_pe), "--challenge", str(f_pe), "--axioms", "", "--export", str(sol_pe)],
            env,
            timeout=300.0,
        )
        same(res_pe.rc, 1, f"propext proof under --axioms '' must exit 1: {res_pe.stdout} {res_pe.stderr}")
        obj_pe = res_pe.json_obj()
        same(obj_pe["verdict"], "fail")
        check("forbidden_axiom" in obj_pe["causes"], f"expected forbidden_axiom: {obj_pe['causes']}")
        check("kernel_rejected" not in obj_pe["causes"], f"nanoda should not reject propext (comparator finding alone): {obj_pe['causes']}")


def _case_real_e3_helper_usage(ctx: Ctx) -> None:
    """E3 v2.8: `fvapi-digest --challenge` with too few or too many words exits 2 with a canonical `usage` record."""
    helper = _require_helper(ctx)
    run_dir = ctx.home / "run"
    run_dir.mkdir()
    f_ok = ctx.home / "Ok.lean"
    f_ok.write_text("theorem ok : True := True.intro\n", encoding="utf-8")

    for label, argv in (
        ("too-few-0", ["--challenge"]),
        ("too-few-1", ["--challenge", str(run_dir)]),
        ("too-many-4", ["--challenge", str(run_dir), str(f_ok), "ok", "extra_arg"]),
    ):
        proc = subprocess.run(
            [str(helper), *argv],
            capture_output=True,
            timeout=15,
            check=False,
        )
        same(proc.returncode, 2, f"helper {label} exit (stdout={proc.stdout!r}, stderr={proc.stderr!r})")
        rec = _check_canonical_record_line(proc.stdout, f"helper {label}")
        same(rec.get("error"), "usage", f"helper {label} error field: {rec}")
        same(rec.get("cause"), "usage", f"helper {label} cause field: {rec}")
        check(isinstance(rec.get("detail"), str) and len(rec["detail"]) > 0, f"helper {label} missing detail: {rec}")


def cases() -> list[Case]:
    return [
        Case("real.d3.univ-binder-metadata", "D3", "Real leanexport + comparator: universe reorder/rename, binder rename/info, Expr.mdata", _case_real_univ_binder_metadata, slow=True),
        Case("real.d3.other-def", "D3", "Real leanexport + comparator: same statement words over a different definition refused", _case_real_statement_differs_and_other_def, slow=True),
        Case("real.d3.t-taken-and-imported", "D3", "Real leanexport + comparator: T imported from package passes; T taken by other stmt/axiom -> name_taken", _case_real_t_taken_and_imported, slow=True),
        Case("real.d3.names-guillemet-private", "D3/D2", "Real leanexport + comparator: «» names, private decl, and String.toName non-round-trip", _case_real_names_guillemet_private_unprintable, slow=True),
        Case("real.d2.module-prelude-sorry-canary", "D2/D3", "Real leanexport + comparator: module behind comment, prelude (preceding selection), sorry in proof/def/type, axiom stmt, fvapi.canary taken", _case_real_module_prelude_sorry_axiom_canary, slow=True),
        Case("real.d4.axioms-real-comparator", "D4", "Real leanexport + comparator: axioms more, fewer, none, forged refused with Illegal axiom detected", _case_real_axioms_more_fewer_none_forged, slow=True),
        Case("real.d4.rfl-axioms-empty", "D4", "Real leanexport + comparator + nanoda (+ FVAPI end-to-end when HELPER given): rfl theorem with --axioms '' passes", _case_real_rfl_axioms_empty, slow=True),
        Case("real.e3.helper-usage", "E3", "Real fvapi-digest --challenge with too few or too many words exits 2 with canonical usage JSON record", _case_real_e3_helper_usage, slow=True, needs_helper=True),
    ]
