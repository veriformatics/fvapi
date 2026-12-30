"""Named contract test cases for U9 Section D (verify: D1-D9, E3, H1, H5)."""
from __future__ import annotations

import copy
import ctypes
import json
import os
from pathlib import Path
import select
import struct
from typing import Any

from TestsU9.cases_a import Case, Ctx, check, same
from TestsU9.server import (
    BundleFixture,
    JsonResp,
    MockService,
    Resp,
    canonical_json,
    make_bundle,
    sha256_hex,
)
from TestsU9.tools import (
    KERNELS,
    TEST_KEY,
    compute_profile_id,
    make_clean_env,
    make_filtered_path,
    make_synthetic_prefix,
    run_cli,
    stage_bin,
    write_exec,
    write_key_file,
)


def _setup_verify(
    root: Path,
    ctx: Ctx,
    *,
    helper_cfg: dict[str, Any] | None = None,
    bundle_kwargs: dict[str, Any] | None = None,
    prefix_kwargs: dict[str, Any] | None = None,
    omit_helper: bool = False,
) -> tuple[Any, BundleFixture, Path, Path, Path, Any, Any]:
    sp = make_synthetic_prefix(root, **(prefix_kwargs or {}))
    bk = dict(bundle_kwargs or {})
    bk.setdefault("profile_id", sp.profile["id"])
    bundle = make_bundle(**bk)
    sp.set_kernels(solution_sha256=bundle.manifest["exports"][0]["sha256"])
    bdir = bundle.materialize_dir(root / "bundle")
    ch_file = root / "Ch.lean"
    ch_file.write_text("theorem Caller.thm : True := True.intro\n", encoding="utf-8")
    exp_file = root / "sol.exp"
    exp_file.write_bytes(bundle.exports[0])
    fvapi, helper = stage_bin(
        root,
        ctx.fvapi,
        synthetic_helper=None if omit_helper else (helper_cfg if helper_cfg is not None else {"mode": "ok"}),
        omit_helper=omit_helper,
    )
    return sp, bundle, bdir, ch_file, exp_file, fvapi, helper


def _case_d1_usage_unsupported_and_dir_tamper(ctx: Ctx) -> None:
    sp, bundle, bdir, ch_file, exp_file, fvapi, helper = _setup_verify(ctx.home, ctx)
    env = make_clean_env(ctx.home, profile_file=sp.profile_path, sysroot=sp.prefix)

    # 1. Missing DIR, DIR is a file, missing manifest.json, unreadable manifest.json -> usage (2)
    for bad_dir in (ctx.home / "no-such-dir", ch_file):
        res = run_cli(fvapi, ["--json", "verify", str(bad_dir), "--challenge", str(ch_file), "--export", str(exp_file)], env)
        same(res.rc, 2, f"bad dir {bad_dir} exit")
        same(res.json_obj()["error"], "usage")

    empty_dir = ctx.home / "empty-dir"
    empty_dir.mkdir()
    res_nm = run_cli(fvapi, ["--json", "verify", str(empty_dir), "--challenge", str(ch_file), "--export", str(exp_file)], env)
    same(res_nm.rc, 2)
    same(res_nm.json_obj()["error"], "usage")

    unr_dir = bundle.materialize_dir(ctx.home / "unr-dir")
    (unr_dir / "manifest.json").chmod(0o000)
    try:
        res_unr = run_cli(fvapi, ["--json", "verify", str(unr_dir), "--challenge", str(ch_file), "--export", str(exp_file)], env)
        same(res_unr.rc, 2)
        same(res_unr.json_obj()["error"], "usage")
    finally:
        (unr_dir / "manifest.json").chmod(0o600)

    # D1 v2.4: symlinked DIR/manifest.json -> usage (2)
    sym_m_dir = bundle.materialize_dir(ctx.home / "sym-manifest")
    ext_m = ctx.home / "ext-manifest.json"
    ext_m.write_bytes((sym_m_dir / "manifest.json").read_bytes())
    (sym_m_dir / "manifest.json").unlink()
    (sym_m_dir / "manifest.json").symlink_to(ext_m)
    res_sm = run_cli(fvapi, ["--json", "verify", str(sym_m_dir), "--challenge", str(ch_file), "--export", str(exp_file)], env)
    same(res_sm.rc, 2, f"symlink manifest.json exit: {res_sm.stdout}")
    same(res_sm.json_obj()["error"], "usage")

    # 2. Another fvapi.bundle.* format -> unsupported (6), no verdict
    v2_dir = ctx.home / "v2-dir"
    v2_dir.mkdir()
    (v2_dir / "manifest.json").write_bytes(canonical_json({"format": "fvapi.bundle.v2", "future": 1}))
    res_v2 = run_cli(fvapi, ["--json", "verify", str(v2_dir), "--challenge", str(ch_file), "--export", str(exp_file)], env)
    same(res_v2.rc, 6, f"fvapi.bundle.v2 exit: {res_v2.stdout}")
    same(res_v2.json_obj()["error"], "unsupported")

    # 3. Non-canonical manifest, > 4 MiB manifest, missing file, bad hash, symlink file, symlink dir -> bundle_mismatch (1)
    nc_dir = bundle.materialize_dir(ctx.home / "nc-dir")
    (nc_dir / "manifest.json").write_text(json.dumps(bundle.manifest, indent=2), encoding="utf-8")
    res_nc = run_cli(fvapi, ["--json", "verify", str(nc_dir), "--challenge", str(ch_file), "--export", str(exp_file)], env)
    same(res_nc.rc, 1)
    same(res_nc.json_obj()["verdict"], "fail")
    check("bundle_mismatch" in res_nc.json_obj()["causes"], f"non-canonical manifest causes: {res_nc.stdout}")

    big_dir = ctx.home / "big-m-dir"
    big_dir.mkdir()
    (big_dir / "manifest.json").write_bytes(b" " * (4_194_304 + 1))
    res_big = run_cli(fvapi, ["--json", "verify", str(big_dir), "--challenge", str(ch_file), "--export", str(exp_file)], env)
    same(res_big.rc, 1)
    check("bundle_mismatch" in res_big.json_obj()["causes"])

    miss_dir = bundle.materialize_dir(ctx.home / "miss-file")
    (miss_dir / "Demo.lean").unlink()
    res_mf = run_cli(fvapi, ["--json", "verify", str(miss_dir), "--challenge", str(ch_file), "--export", str(exp_file)], env)
    same(res_mf.rc, 1)
    check("bundle_mismatch" in res_mf.json_obj()["causes"])

    tamper_dir = bundle.materialize_dir(ctx.home / "tamper-file")
    (tamper_dir / "Demo.lean").write_bytes(b"changed same len? no!")
    res_tf = run_cli(fvapi, ["--json", "verify", str(tamper_dir), "--challenge", str(ch_file), "--export", str(exp_file)], env)
    same(res_tf.rc, 1)
    check("bundle_mismatch" in res_tf.json_obj()["causes"])

    # Symlink replacing listed file -> bundle_mismatch (D1: no link below DIR)
    sym_dir = bundle.materialize_dir(ctx.home / "sym-file")
    outside = ctx.home / "outside.lean"
    outside.write_bytes((sym_dir / "Demo.lean").read_bytes())
    (sym_dir / "Demo.lean").unlink()
    (sym_dir / "Demo.lean").symlink_to(outside)
    res_sf = run_cli(fvapi, ["--json", "verify", str(sym_dir), "--challenge", str(ch_file), "--export", str(exp_file)], env)
    same(res_sf.rc, 1)
    check("bundle_mismatch" in res_sf.json_obj()["causes"], f"symlink file must fail bundle_mismatch: {res_sf.stdout}")

    # Symlink replacing intermediate directory below DIR -> bundle_mismatch
    b_nested = make_bundle(profile_id=sp.profile["id"], extra_files=[("sub/Demo.lean", b"-- nested\n")])
    sym_sub = b_nested.materialize_dir(ctx.home / "sym-sub")
    real_sub = ctx.home / "real-sub"
    real_sub.mkdir()
    (real_sub / "Demo.lean").write_bytes(b"-- nested\n")
    (sym_sub / "sub" / "Demo.lean").unlink()
    (sym_sub / "sub").rmdir()
    (sym_sub / "sub").symlink_to(real_sub)
    res_sd = run_cli(fvapi, ["--json", "verify", str(sym_sub), "--challenge", str(ch_file), "--export", str(exp_file)], env)
    same(res_sd.rc, 1)
    check("bundle_mismatch" in res_sd.json_obj()["causes"], f"symlink dir must fail bundle_mismatch: {res_sd.stdout}")

    # Helper must NOT have run on any D1 failure above
    assert helper is not None
    same(len(helper.records()), 0, "D1 failure must stop before running helper")

    # 4. Extra untracked build artifacts in DIR are IGNORED (passes with original bundle_sha256!)
    extra_dir = bundle.materialize_dir(ctx.home / "extra-build")
    (extra_dir / ".lake").mkdir()
    (extra_dir / ".lake" / "junk.olean").write_bytes(b"ignored build output")
    res_ex = run_cli(fvapi, ["--json", "verify", str(extra_dir), "--challenge", str(ch_file), "--export", str(exp_file)], env)
    same(res_ex.rc, 0, f"extra build files should be ignored: {res_ex.stdout}")
    same(res_ex.json_obj()["manifest"]["bundle_sha256"], bundle.archive_sha256)

    # 5. DIR modified so its own sums fit again -> another bundle under another bundle_sha256 (D1 / H1)
    b_mod = make_bundle(profile_id=sp.profile["id"], extra_files=[("Demo.lean", b"-- altered source\n")])
    mod_dir = b_mod.materialize_dir(ctx.home / "mod-dir")
    res_mod = run_cli(fvapi, ["--json", "verify", str(mod_dir), "--challenge", str(ch_file), "--export", str(exp_file)], env)
    same(res_mod.rc, 0, f"re-summed DIR should pass under new bundle_sha256: {res_mod.stdout}")
    same(res_mod.json_obj()["manifest"]["bundle_sha256"], b_mod.archive_sha256)
    check(b_mod.archive_sha256 != bundle.archive_sha256, "bundle_sha256 should differ")


class _OpenWatcher:
    """Linux inotify watcher (ctypes, stdlib-only) detecting any IN_OPEN / IN_ACCESS on watched paths."""

    _IN_NONBLOCK = 0o0004000
    _IN_CLOEXEC = 0o2000000
    _IN_ACCESS = 0x00000001
    _IN_OPEN = 0x00000020

    def __init__(self) -> None:
        self._libc = ctypes.CDLL("libc.so.6", use_errno=True)
        self._fd = int(self._libc.inotify_init1(self._IN_NONBLOCK | self._IN_CLOEXEC))
        if self._fd < 0:
            raise OSError(ctypes.get_errno(), "inotify_init1 failed")
        self._wds: dict[int, Path] = {}

    def watch(self, path: Path) -> None:
        wd = int(self._libc.inotify_add_watch(self._fd, os.fsencode(path), self._IN_OPEN | self._IN_ACCESS))
        if wd < 0:
            raise OSError(ctypes.get_errno(), f"inotify_add_watch failed for {path}")
        self._wds[wd] = path

    def drain_opened(self) -> list[Path]:
        opened: list[Path] = []
        while True:
            r, _, _ = select.select([self._fd], [], [], 0.0)
            if not r:
                break
            try:
                buf = os.read(self._fd, 65536)
            except BlockingIOError:
                break
            if not buf:
                break
            off = 0
            while off + 16 <= len(buf):
                wd, mask, _cookie, name_len = struct.unpack_from("iIII", buf, off)
                off += 16 + name_len
                if (mask & (self._IN_OPEN | self._IN_ACCESS)) and wd in self._wds:
                    opened.append(self._wds[wd])
        return opened

    def close(self) -> None:
        if self._fd >= 0:
            os.close(self._fd)
            self._fd = -1

    def __enter__(self) -> _OpenWatcher:
        return self

    def __exit__(self, *exc: Any) -> None:
        self.close()


def _case_d1_manifest_path_not_opened(ctx: Ctx) -> None:
    """D1 / H1 / H5: every manifest path checked against U8 A1 BEFORE any file is opened (inotify + FIFO)."""
    sp, bundle, _bdir, ch_file, exp_file, fvapi, _ = _setup_verify(ctx.home, ctx)
    env = make_clean_env(ctx.home, profile_file=sp.profile_path, sysroot=sp.prefix)

    # Positive self-check: confirm inotify detects a regular file open on this kernel/filesystem
    probe = ctx.home / "inotify-probe.txt"
    probe.write_bytes(b"p")
    with _OpenWatcher() as w_probe:
        w_probe.watch(probe)
        same(probe.read_bytes(), b"p")
        check(probe in w_probe.drain_opened(), "inotify self-check failed to detect file open")

    # Regular file outside DIR matching exact manifest bytes & sha256 (even lstat + S_ISREG + O_NONBLOCK opens it if paths go unchecked!)
    outside_txt = ctx.home / "outside.txt"
    outside_txt.write_bytes(b"x")
    x_sha = sha256_hex(b"x")

    # Case 1: manifest directly names `../outside.txt` (regular file outside DIR) -> must NOT open it!
    d_out = ctx.home / "escape-regular"
    d_out.mkdir()
    m_out = copy.deepcopy(bundle.manifest)
    m_out["files"] = [{"bytes": 1, "path": "../outside.txt", "sha256": x_sha}]
    (d_out / "manifest.json").write_bytes(canonical_json(m_out))
    with _OpenWatcher() as w:
        w.watch(outside_txt)
        res_out = run_cli(fvapi, ["--json", "verify", str(d_out), "--challenge", str(ch_file), "--export", str(exp_file)], env, timeout=5.0)
        opened = w.drain_opened()
    same(res_out.rc, 1, f"../outside.txt exit: {res_out.stdout}")
    check("bundle_mismatch" in res_out.json_obj()["causes"], f"../outside.txt causes: {res_out.stdout}")
    same(opened, [], f"client OPENED outside file before rejecting bad manifest path: {opened}")

    # Case 2: valid first regular file `a.lean` paired with bad second path `../escape`, plus absolute path
    for label, bad_files, watch_inside in (
        ("pair-escape", [{"bytes": 1, "path": "a.lean", "sha256": x_sha}, {"bytes": 1, "path": "../outside.txt", "sha256": x_sha}], True),
        ("abs-path", [{"bytes": 1, "path": str(outside_txt), "sha256": x_sha}], False),
        ("device", [{"bytes": 1, "path": "a.lean", "sha256": x_sha}, {"bytes": 1, "path": "CON.lean", "sha256": x_sha}], True),
        ("unsorted", [{"bytes": 1, "path": "z.lean", "sha256": x_sha}, {"bytes": 1, "path": "a.lean", "sha256": x_sha}], True),
        ("case-dup", [{"bytes": 1, "path": "A.lean", "sha256": x_sha}, {"bytes": 1, "path": "a.lean", "sha256": x_sha}], True),
    ):
        dd = ctx.home / f"bad-{label}"
        dd.mkdir()
        watched: list[Path] = [outside_txt]
        if watch_inside:
            for fname in ("a.lean", "z.lean", "A.lean"):
                fp = dd / fname
                fp.write_bytes(b"x")
                watched.append(fp)
        mm = copy.deepcopy(bundle.manifest)
        mm["files"] = bad_files
        (dd / "manifest.json").write_bytes(canonical_json(mm))
        with _OpenWatcher() as w:
            for wp in watched:
                w.watch(wp)
            r = run_cli(fvapi, ["--json", "verify", str(dd), "--challenge", str(ch_file), "--export", str(exp_file)], env, timeout=5.0)
            opened = w.drain_opened()
        same(r.rc, 1, f"{label} exit: {r.stdout}")
        check("bundle_mismatch" in r.json_obj()["causes"], f"{label} causes: {r.stdout}")
        same(opened, [], f"{label}: client opened manifest file(s) before U8 A1 validation: {opened}")

    # Case 3: FIFO outside DIR watched with inotify too (catches both blocking hang and O_NONBLOCK open)
    outside_fifo = ctx.home / "outside.fifo"
    os.mkfifo(outside_fifo)
    d_fifo = ctx.home / "escape-fifo"
    d_fifo.mkdir()
    m_fifo = copy.deepcopy(bundle.manifest)
    m_fifo["files"] = [{"bytes": 1, "path": "../outside.fifo", "sha256": x_sha}]
    (d_fifo / "manifest.json").write_bytes(canonical_json(m_fifo))
    with _OpenWatcher() as w:
        w.watch(outside_fifo)
        res_f = run_cli(fvapi, ["--json", "verify", str(d_fifo), "--challenge", str(ch_file), "--export", str(exp_file)], env, timeout=2.5)
        opened = w.drain_opened()
    same(res_f.rc, 1)
    check("bundle_mismatch" in res_f.json_obj()["causes"])
    same(opened, [], f"client opened ../outside.fifo before path validation: {opened}")


def _case_d2_helper_step1_and_target_select(ctx: Ctx) -> None:
    sp, bundle, bdir, ch_file, exp_file, fvapi, helper = _setup_verify(ctx.home, ctx)
    assert helper is not None
    env = make_clean_env(ctx.home, profile_file=sp.profile_path, sysroot=sp.prefix)

    # 1. Every D2 / U5 D7 failure cause maps to its exact error code and exit code
    cases_step1 = [
        ("usage", "usage", 2),
        ("unreadable_file", "malformed", 2),
        ("wrong_toolchain", "unsupported", 6),
        ("elaboration_failed", "malformed", 2),
        ("missing_declaration", "malformed", 2),
        ("ambiguous_declaration", "malformed", 2),
        ("unsupported_declaration", "unsupported", 6),
        ("incomplete_statement", "malformed", 2),
        ("too_large", "too_large", 2),
        ("internal", "internal", 5),
        ("module_file", "malformed", 2),
        ("incomplete_environment", "malformed", 2),
    ]
    for cause, want_err, want_rc in cases_step1:
        helper.configure(mode="step1_fail", cause=cause, error=want_err, rc=want_rc, detail=f"test {cause}")
        extra_args = ["--theorem", "NoSuch.decl"] if cause in ("module_file", "incomplete_environment") else []
        res = run_cli(fvapi, ["--json", "verify", str(bdir), "--challenge", str(ch_file), *extra_args, "--export", str(exp_file)], env)
        same(res.rc, want_rc, f"step1 {cause} exit: {res.stdout} {res.stderr}")
        obj = res.json_obj()
        same(obj.get("cause"), cause, f"step1 {cause} cause field")
        same(obj.get("error"), want_err, f"step1 {cause} error field")

    # 2. Broken helper at step 1 -> exit 5 internal
    for bad_mode in ("step1_garbage", "step1_empty", "step1_noncanonical", "step1_wrong_exit", "step1_signal", "step1_stdout_noise"):
        helper.configure(mode=bad_mode)
        res = run_cli(fvapi, ["--json", "verify", str(bdir), "--challenge", str(ch_file), "--export", str(exp_file)], env)
        same(res.rc, 5, f"{bad_mode} exit: {res.stdout} {res.stderr}")
        same(res.json_obj()["error"], "internal", f"{bad_mode} error")

    # Missing helper binary -> exit 5 internal
    fvapi_nh, _ = stage_bin(ctx.home / "no-helper", ctx.fvapi, omit_helper=True)
    res_nh = run_cli(fvapi_nh, ["--json", "verify", str(bdir), "--challenge", str(ch_file), "--export", str(exp_file)], env)
    same(res_nh.rc, 5)
    same(res_nh.json_obj()["error"], "internal")

    # 3. Digest not in manifest -> verdict fail, cause challenge_mismatch (exit 1), NO checker run!
    helper.configure(mode="ok", digest="sd1:" + "f" * 64)
    res_mm = run_cli(fvapi, ["--json", "verify", str(bdir), "--challenge", str(ch_file), "--export", str(exp_file)], env)
    same(res_mm.rc, 1)
    obj_mm = res_mm.json_obj()
    same(obj_mm["verdict"], "fail")
    check("challenge_mismatch" in obj_mm["causes"], f"missing digest causes: {obj_mm}")
    same(len(sp.cmp_records()), 0, "comparator ran despite digest mismatch")
    same(len(sp.kernel_records()), 0, "kernels ran despite digest mismatch")

    # 4. Multi-target manifest picks FIRST target in E's order matching digest + package_modules under srcDir
    d_shared = "sd1:" + "b" * 64
    b_multi = make_bundle(
        profile_id=sp.profile["id"],
        targets=[
            {"declaration": "Pkg.first", "module": "Pkg.Mod", "spec_id": "a.first", "statement_digest": d_shared},
            {"declaration": "Pkg.second", "module": "Pkg.Mod", "spec_id": "b.second", "statement_digest": d_shared},
        ],
        extra_files=[("src/Pkg/Def.lean", b"def Pkg.x := 1\n")],
        proofs_spec=[(["propext"], 0), (["propext"], 0)],
    )
    sp.set_kernels(solution_sha256=b_multi.manifest["exports"][0]["sha256"])
    bdir_m = b_multi.materialize_dir(ctx.home / "multi")
    exp_m = ctx.home / "multi.exp"
    exp_m.write_bytes(b_multi.exports[0])
    helper.configure(mode="ok", digest=d_shared, imports=["Pkg.Def"], env_modules=["Init", "Pkg.Def"])
    res_m = run_cli(fvapi, ["--json", "verify", str(bdir_m), "--challenge", str(ch_file), "--export", str(exp_m)], env)
    same(res_m.rc, 0, f"multi-target verify failed: {res_m.stdout} {res_m.stderr}")
    obj_m = res_m.json_obj()
    same(obj_m["theorem"], "Pkg.first", "must pick first target in E's order")
    same(obj_m["manifest"]["target"]["spec_id"], "a.first")
    same(obj_m["statement"]["package_modules"], ["Pkg.Def"], "src/Pkg/Def.lean must match imported Pkg.Def")
    same(obj_m["receipt"]["statement"]["package_modules"], ["Pkg.Def"])
    # E3 v2.3: step 2 sent `paths` (bundle file paths), not `modules`
    step2_recs = [r for r in helper.records() if r.get("stage") == "step2"]
    check(len(step2_recs) >= 1, "expected step2 trace record")
    last_s2 = json.loads(step2_recs[-1]["raw_stdin"])
    same(last_s2.get("paths"), ["src/Pkg/Def.lean"], "E3 v2.3 step 2 must send bundle paths")
    check("modules" not in last_s2, "E3 v2.3 step 2 must not send legacy modules key")
    # F1 v2.3: kernels + accepted_by absent on pre-D6 fail (obj_mm stopped at D2)
    check("kernels" not in obj_mm and "accepted_by" not in obj_mm, f"pre-D6 fail must omit kernels/accepted_by: {obj_mm}")


def _case_d3_step3_and_side_by_side_d7(ctx: Ctx) -> None:
    sp, bundle, bdir, ch_file, exp_file, fvapi, helper = _setup_verify(ctx.home, ctx)
    assert helper is not None
    env = make_clean_env(ctx.home, profile_file=sp.profile_path, sysroot=sp.prefix)

    # 1. Helper step 3 failures
    helper.configure(mode="step3_fail", step3_cause="name_taken", step3_detail="state under another name")
    res_nt = run_cli(fvapi, ["--json", "verify", str(bdir), "--challenge", str(ch_file), "--export", str(exp_file)], env)
    same(res_nt.rc, 2, f"name_taken exit: {res_nt.stdout}")
    same(res_nt.json_obj().get("cause"), "name_taken")

    want_file_export = {"bytes": len(bundle.exports[0]), "from": "file", "sha256": sha256_hex(bundle.exports[0])}
    for c3 in ("challenge_mismatch", "unprintable_name", "challenge_failed"):
        helper.configure(mode="step3_fail", step3_cause=c3, step3_detail=f"test {c3}")
        res = run_cli(fvapi, ["--json", "verify", str(bdir), "--challenge", str(ch_file), "--export", str(exp_file)], env)
        same(res.rc, 1, f"step3 {c3} exit")
        obj3 = res.json_obj()
        same(obj3["verdict"], "fail")
        check(c3 in obj3["causes"], f"step3 {c3} missing in {res.stdout}")
        # D5 v2.9: export sha256 + size taken at D5 are told in every post-D5 record (F1)
        same(obj3.get("export"), want_file_export, f"step3 {c3} must include D5 export info (D5 v2.9): {obj3}")

    # 1b. D5 v2.9: bundle export (from == "bundle") also reported on post-D5 D3 failure
    key_f = write_key_file(ctx.home / "d5-key", TEST_KEY)
    helper.configure(mode="step3_fail", step3_cause="challenge_mismatch", step3_detail="bundle export d5 check")
    with MockService(expected_key=TEST_KEY, bundles=[bundle]) as srv_d5:
        env_b = make_clean_env(ctx.home / "d5-bundle-env", url=srv_d5.url, key_file=key_f, profile_file=sp.profile_path, sysroot=sp.prefix)
        res_b = run_cli(fvapi, ["--json", "verify", str(bdir), "--challenge", str(ch_file)], env_b)
        same(res_b.rc, 1, f"bundle d3 fail exit: {res_b.stdout}")
        obj_b = res_b.json_obj()
        same(
            obj_b.get("export"),
            {"bytes": len(bundle.exports[0]), "from": "bundle", "sha256": bundle.manifest["exports"][0]["sha256"]},
            f"post-D5 bundle fail must tell export sha256 + bytes (D5 v2.9): {obj_b}",
        )

    # 2. Helper protocol faults at step 3 (eof before 2nd output line, garbage, noncanonical, noise, missing files) -> challenge_failed (1)
    for bad3 in ("step3_eof", "step3_garbage", "step3_noncanonical", "step3_stdout_noise", "step3_wrong_exit", "step3_signal"):
        helper.configure(mode=bad3)
        res = run_cli(fvapi, ["--json", "verify", str(bdir), "--challenge", str(ch_file), "--export", str(exp_file)], env)
        same(res.rc, 1, f"{bad3} exit: {res.stdout}")
        same(res.json_obj()["verdict"], "fail")
        check("challenge_failed" in res.json_obj()["causes"], f"{bad3} causes: {res.stdout}")

    for missing_f in ("challenge", "canary", "challenge.json", "canary.json"):
        helper.configure(mode="ok", omit_files=[missing_f], tamper_ch_cfg=None, tamper_can_cfg=None)
        res = run_cli(fvapi, ["--json", "verify", str(bdir), "--challenge", str(ch_file), "--export", str(exp_file)], env)
        same(res.rc, 1, f"missing {missing_f} exit")
        check("challenge_failed" in res.json_obj()["causes"], f"missing {missing_f} causes")

    # 2b. D3 v2.4: challenge.json / canary.json tampered (wrong theorem, extra axiom, noncanonical, trailing line) -> challenge_failed, 0 checkers!
    for field_name in ("tamper_ch_cfg", "tamper_can_cfg"):
        for tamper_kind in ("wrong_theorem", "extra_axiom", "noncanonical", "trailing_line"):
            cfg_kw: dict[str, Any] = {"mode": "ok", "omit_files": [], "tamper_ch_cfg": None, "tamper_can_cfg": None}
            cfg_kw[field_name] = tamper_kind
            helper.configure(**cfg_kw)
            res = run_cli(fvapi, ["--json", "verify", str(bdir), "--challenge", str(ch_file), "--export", str(exp_file)], env)
            same(res.rc, 1, f"{field_name}={tamper_kind} exit: {res.stdout}")
            same(res.json_obj()["verdict"], "fail")
            check("challenge_failed" in res.json_obj()["causes"], f"{field_name}={tamper_kind} causes: {res.stdout}")
    same(len(sp.cmp_records()), 0, "comparator ran despite tampered D3 configs")
    same(len(sp.kernel_records()), 0, "kernels ran despite tampered D3 configs")

    # 3. D3 + D7 run side by side: BOTH causes reported, D6 checkers do NOT run! (D9)
    (sp.prefix / "bin" / "con-ron").unlink()
    helper.configure(mode="step3_fail", step3_cause="challenge_mismatch", step3_detail="univ mismatch", omit_files=[], tamper_ch_cfg=None, tamper_can_cfg=None)
    res_both = run_cli(fvapi, ["--json", "verify", str(bdir), "--challenge", str(ch_file), "--export", str(exp_file)], env)
    same(res_both.rc, 1)
    obj_both = res_both.json_obj()
    causes_both = set(obj_both["causes"])
    check("challenge_mismatch" in causes_both, f"D3 cause lost: {causes_both}")
    check("kernel_missing" in causes_both, f"D7 cause lost: {causes_both}")
    same(obj_both.get("export"), want_file_export, f"D3+D7 fail must include D5 export info (D5 v2.9): {obj_both}")
    same(len(sp.cmp_records()), 0, "D6 ran despite D3+D7 failure")

    # 4. D3/D9/F1 v2.4: name_taken beside a failing host (con-ron still missing!) -> exit 2, error=malformed, cause=name_taken, NO verdict!
    helper.configure(mode="step3_fail", step3_cause="name_taken", step3_detail="rename your theorem")
    res_nt_host = run_cli(fvapi, ["--json", "verify", str(bdir), "--challenge", str(ch_file), "--export", str(exp_file)], env)
    same(res_nt_host.rc, 2, f"name_taken beside failing host exit: {res_nt_host.stdout}")
    obj_nth = res_nt_host.json_obj()
    same(obj_nth.get("error"), "malformed", f"name_taken error field: {obj_nth}")
    same(obj_nth.get("cause"), "name_taken", f"name_taken cause field: {obj_nth}")
    check("verdict" not in obj_nth, f"name_taken must end without a verdict: {obj_nth}")
    same(len(sp.cmp_records()), 0, "D6 ran despite name_taken")


def _case_d4_axioms_and_forged_manifest(ctx: Ctx) -> None:
    # Bundle where manifest proof claims ["Forged.ax", "propext"], export holds ["Classical.choice", "propext"]
    sp, bundle, bdir, ch_file, exp_file, fvapi, helper = _setup_verify(
        ctx.home,
        ctx,
        bundle_kwargs={
            "export_axioms": ["Classical.choice", "propext"],
            "proof_axioms": ["Forged.ax", "propext"],
        },
        helper_cfg={
            "mode": "ok",
            "env_axioms": ["propext", "Classical.choice", "Quot.sound", "Forged.ax", "Caller.extra"],
        },
    )
    key_f = write_key_file(ctx.home / "key", TEST_KEY)

    with MockService(expected_key=TEST_KEY, bundles=[bundle]) as srv:
        env = make_clean_env(ctx.home, url=srv.url, key_file=key_f, profile_file=sp.profile_path, sysroot=sp.prefix)

        # 1. Default axioms intersected with X's axioms: Forged.ax from proof MUST NOT enter permitted!
        res = run_cli(fvapi, ["--json", "verify", str(bdir), "--challenge", str(ch_file)], env)
        same(res.rc, 0, f"default axioms verify failed: {res.stdout} {res.stderr}")
        obj = res.json_obj()
        same(set(obj["axioms"]["permitted"]), {"propext", "Classical.choice"}, "permitted axioms = caller ∩ X ∩ env")
        same(obj["axioms"]["bundle"], ["Forged.ax", "propext"], "axioms.bundle shows manifest's unchecked list")
        check("Forged.ax" not in obj["axioms"]["permitted"], "forged manifest axiom entered permitted!")
        # Verify nanoda config received exact permitted axioms (never Forged.ax!, no duplicate propext)
        nanoda_sol = [r for r in sp.kernel_records() if r["name"] == "nanoda" and not r["is_canary"]]
        same(len(nanoda_sol), 1)
        same(set(nanoda_sol[0]["config"]["permitted_axioms"]), {"propext", "Classical.choice"})
        same(len(nanoda_sol[0]["config"]["permitted_axioms"]), 2, "nanoda permitted_axioms must not duplicate propext")

        # 2. --axioms '' -> comparator gets [], nanoda gets ["propext"] (D4 v2.5)
        n_cmp_1 = len([r for r in sp.cmp_records() if not r["is_canary"]])
        n_nan_1 = len([r for r in sp.kernel_records() if r["name"] == "nanoda" and not r["is_canary"]])
        res_none = run_cli(fvapi, ["--json", "verify", str(bdir), "--challenge", str(ch_file), "--axioms", ""], env)
        same(res_none.rc, 0, f"--axioms '' failed: {res_none.stdout}")
        obj_none = res_none.json_obj()
        same(obj_none["axioms"]["permitted"], [])
        same(obj_none["receipt"]["permitted_axioms"], [])
        cmp_after_2 = [r for r in sp.cmp_records() if not r["is_canary"]]
        nan_after_2 = [r for r in sp.kernel_records() if r["name"] == "nanoda" and not r["is_canary"]]
        same(len(cmp_after_2), n_cmp_1 + 1, "comparator did not run on --axioms ''")
        same(len(nan_after_2), n_nan_1 + 1, "nanoda did not run on --axioms ''")
        same(cmp_after_2[-1]["config"]["permitted_axioms"], [], "comparator must get [] under --axioms '' (D4 v2.5)")
        same(nan_after_2[-1]["config"]["permitted_axioms"], ["propext"], "nanoda must get ['propext'] under --axioms '' (D4 v2.5)")

        # 2b. --axioms Classical.choice (propext omitted by caller) -> comparator gets ["Classical.choice"], nanoda gets ["Classical.choice", "propext"] (D4 v2.5)
        res_cc = run_cli(fvapi, ["--json", "verify", str(bdir), "--challenge", str(ch_file), "--axioms", "Classical.choice"], env)
        same(res_cc.rc, 0, f"--axioms Classical.choice failed: {res_cc.stdout}")
        same(res_cc.json_obj()["axioms"]["permitted"], ["Classical.choice"])
        cmp_after_2b = [r for r in sp.cmp_records() if not r["is_canary"]]
        nan_after_2b = [r for r in sp.kernel_records() if r["name"] == "nanoda" and not r["is_canary"]]
        same(len(cmp_after_2b), n_cmp_1 + 2, "comparator did not run on --axioms Classical.choice")
        same(len(nan_after_2b), n_nan_1 + 2, "nanoda did not run on --axioms Classical.choice")
        same(cmp_after_2b[-1]["config"]["permitted_axioms"], ["Classical.choice"], "comparator must keep caller's list alone")
        same(set(nan_after_2b[-1]["config"]["permitted_axioms"]), {"Classical.choice", "propext"}, "nanoda must get permitted + propext (D4 v2.5)")
        same(len(nan_after_2b[-1]["config"]["permitted_axioms"]), 2)

        # 3. --axioms propext (and duplicate propext,propext per D4 v2.4) -> subset permitted
        for ax_arg in ("propext", "propext,propext"):
            res_sub = run_cli(fvapi, ["--json", "verify", str(bdir), "--challenge", str(ch_file), "--axioms", ax_arg], env)
            same(res_sub.rc, 0, f"--axioms {ax_arg} failed: {res_sub.stdout}")
            same(res_sub.json_obj()["axioms"]["permitted"], ["propext"])

        # 4. --export FILE -> X's axioms NOT intersected (step2 axioms == null), Caller.extra permitted!
        res_ef = run_cli(
            fvapi,
            ["--json", "verify", str(bdir), "--challenge", str(ch_file), "--export", str(exp_file), "--axioms", "propext,Caller.extra"],
            env,
        )
        same(res_ef.rc, 0)
        same(set(res_ef.json_obj()["axioms"]["permitted"]), {"propext", "Caller.extra"})

        # 5. Invalid --axioms (sorryAx, «sorryAx», blanks, empty item, unprintable, syntax) -> usage (2)
        for bad_ax in ("sorryAx", "«sorryAx»", "propext,«sorryAx»", "propext, Quot.sound", " propext", "propext,", ",propext", "a..b", "«unclosed", "[anonymous]", "a»b"):
            r = run_cli(fvapi, ["--json", "verify", str(bdir), "--challenge", str(ch_file), "--export", str(exp_file), "--axioms", bad_ax], env)
            same(r.rc, 2, f"--axioms {bad_ax!r} should exit 2: {r.stdout}")
            same(r.json_obj()["error"], "usage")


def _case_d5_export_failures(ctx: Ctx) -> None:
    sp, bundle, bdir, ch_file, exp_file, fvapi, _ = _setup_verify(ctx.home, ctx)
    key_f = write_key_file(ctx.home / "key", TEST_KEY)
    p0 = bundle.manifest["exports"][0]["pieces"][0]
    piece_route = ("GET", f"/v1/bundles/{bundle.archive_sha256}/pieces/{p0}")

    # 1. Piece 404 -> verdict fail, cause bundle_mismatch (exit 1)
    with MockService(expected_key=TEST_KEY, bundles=[bundle], route_handlers={piece_route: lambda _r, _i: JsonResp(404, {"detail": "gone", "error": "unknown_bundle"})}) as srv:
        env = make_clean_env(ctx.home / "e404", url=srv.url, key_file=key_f, profile_file=sp.profile_path, sysroot=sp.prefix)
        res = run_cli(fvapi, ["--json", "verify", str(bdir), "--challenge", str(ch_file)], env)
        same(res.rc, 1)
        same(res.json_obj()["verdict"], "fail")
        check("bundle_mismatch" in res.json_obj()["causes"])

    # 2. Piece spoiled bytes (same size, wrong sha256) -> bundle_mismatch (exit 1)
    bad_bytes = b"X" + bundle.pieces[p0][1:]
    with MockService(expected_key=TEST_KEY, bundles=[bundle], route_handlers={piece_route: lambda _r, _i: Resp(200, bad_bytes, content_type="application/octet-stream")}) as srv:
        env = make_clean_env(ctx.home / "espl", url=srv.url, key_file=key_f, profile_file=sp.profile_path, sysroot=sp.prefix)
        res = run_cli(fvapi, ["--json", "verify", str(bdir), "--challenge", str(ch_file)], env)
        same(res.rc, 1)
        check("bundle_mismatch" in res.json_obj()["causes"])

    # 3. Piece 500 internal -> error internal (exit 5, no verdict)
    with MockService(expected_key=TEST_KEY, bundles=[bundle], route_handlers={piece_route: lambda _r, _i: JsonResp(500, {"detail": "oops", "error": "internal"})}) as srv:
        env = make_clean_env(ctx.home / "e500", url=srv.url, key_file=key_f, profile_file=sp.profile_path, sysroot=sp.prefix)
        res = run_cli(fvapi, ["--json", "verify", str(bdir), "--challenge", str(ch_file)], env)
        same(res.rc, 5)
        same(res.json_obj()["error"], "internal")

    # 4. Nonexistent --export FILE -> usage (exit 2)
    env_nf = make_clean_env(ctx.home / "enf", profile_file=sp.profile_path, sysroot=sp.prefix)
    res_nf = run_cli(fvapi, ["--json", "verify", str(bdir), "--challenge", str(ch_file), "--export", str(ctx.home / "missing.exp")], env_nf)
    same(res_nf.rc, 2)
    same(res_nf.json_obj()["error"], "usage")


def _case_d6_kernels_and_comparator_outcomes(ctx: Ctx) -> None:
    sp, bundle, bdir, ch_file, exp_file, fvapi, _ = _setup_verify(
        ctx.home,
        ctx,
        prefix_kwargs={"timeout_ms": 2000, "caps_override": {"keep_bytes": 4096, "output_bytes": 16384}},
    )
    env = make_clean_env(ctx.home, profile_file=sp.profile_path, sysroot=sp.prefix)

    def run_v() -> Any:
        return run_cli(fvapi, ["--json", "verify", str(bdir), "--challenge", str(ch_file), "--export", str(exp_file)], env)

    # 1. All 6 accept -> pass (0), accepted_by == KERNELS in profile order
    sp.set_comparator(mode="accept", canary_mode="forbidden_axiom")
    sp.set_kernels(kernels={k: {"mode": "accept"} for k in KERNELS})
    res = run_v()
    same(res.rc, 0, f"all accept failed: {res.stdout} {res.stderr}")
    obj = res.json_obj()
    same(obj["verdict"], "pass")
    same(obj["causes"], [])
    same(obj["accepted_by"], KERNELS)
    check("receipt" in obj, "pass must carry receipt")

    # 2. leanchecker + nanoda accept, other 4 validly decline -> pass (0)
    sp.set_kernels(kernels={k: {"mode": "accept" if k in ("leanchecker", "nanoda") else "decline:inductive_x"} for k in KERNELS})
    res = run_v()
    same(res.rc, 0, f"valid declines failed: {res.stdout}")
    obj = res.json_obj()
    same(obj["verdict"], "pass")
    same(obj["accepted_by"], ["leanchecker", "nanoda"])
    declined = {k["name"]: k for k in obj["kernels"] if k["status"] == "decline"}
    same(set(declined.keys()), {"leanchecker-paranoid", "lean4lean", "con-leche", "con-ron"})
    for kobj in declined.values():
        same(kobj.get("feature"), "inductive_x")

    # 3. All 3 lean-lineage accept, all 3 non-lean validly decline -> fail (1), insufficient_independent_kernels
    sp.set_kernels(kernels={k: {"mode": "accept" if k in ("leanchecker", "leanchecker-paranoid", "lean4lean") else "decline:feat"} for k in KERNELS})
    res = run_v()
    same(res.rc, 1)
    obj = res.json_obj()
    same(obj["verdict"], "fail")
    check("insufficient_independent_kernels" in obj["causes"], f"causes: {obj['causes']}")
    check("receipt" not in obj, "fail must not carry receipt")

    # 4. Per-kernel failure modes
    for mode, want_cause, want_status in (
        ("reject", "kernel_rejected", "reject"),
        ("reject_with_decline", "kernel_rejected", "reject"),
        ("reject_with_crash_pattern", "kernel_crashed", "crash"),
        ("crash_unmapped", "kernel_crashed", "crash"),
        ("crash_signal", "kernel_crashed", "crash"),
        ("decline_empty", "unnamed_unsupported", "decline"),
        ("decline_blank", "unnamed_unsupported", "decline"),
        ("decline_unmatched", "unnamed_unsupported", "crash"),
        ("decline_cut", "unnamed_unsupported", "crash"),
        ("decline_with_crash_pattern", "kernel_crashed", "crash"),
        ("timeout", "kernel_timeout", "timeout"),
    ):
        kmap: dict[str, dict[str, Any]] = {k: {"mode": "accept"} for k in KERNELS}
        kmap["con-ron"] = {"mode": mode, "cut_bytes": 5000}
        sp.set_kernels(kernels=kmap)
        r = run_v()
        same(r.rc, 1, f"kernel mode {mode} exit")
        o = r.json_obj()
        same(o["verdict"], "fail")
        check(want_cause in o["causes"], f"kernel mode {mode} expected {want_cause}, got {o['causes']}")
        kr = next(x for x in o["kernels"] if x["name"] == "con-ron")
        same(kr["status"], want_status, f"kernel mode {mode} status")
        if mode == "decline_with_crash_pattern":
            check("unnamed_unsupported" not in o["causes"], "crash_pattern takes precedence over decline")

    # 5. Comparator failure modes (kernels all accept)
    sp.set_kernels(kernels={k: {"mode": "accept"} for k in KERNELS})
    for cmode, want_c in (
        ("challenge_mismatch", "challenge_mismatch"),
        ("forbidden_axiom", "forbidden_axiom"),
        ("comparator_error", "comparator_error"),
        ("crash_signal", "comparator_error"),
        ("crash_rc130", "comparator_error"),
        ("timeout", "comparator_error"),
    ):
        sp.set_comparator(mode=cmode, canary_mode="forbidden_axiom")
        r = run_v()
        same(r.rc, 1, f"comparator {cmode} exit")
        check(want_c in r.json_obj()["causes"], f"comparator {cmode} expected {want_c}, got {r.json_obj()['causes']}")


def _case_d6_canaries_and_rehash(ctx: Ctx) -> None:
    sp, bundle, bdir, ch_file, exp_file, fvapi, _ = _setup_verify(ctx.home, ctx, prefix_kwargs={"timeout_ms": 2000})
    env = make_clean_env(ctx.home, profile_file=sp.profile_path, sysroot=sp.prefix)

    def run_v() -> Any:
        return run_cli(fvapi, ["--json", "verify", str(bdir), "--challenge", str(ch_file), "--export", str(exp_file)], env)

    # 1. Kernel accepts canary -> canary_accepted (1)
    sp.set_comparator(mode="accept", canary_mode="forbidden_axiom")
    sp.set_kernels(kernels={k: {"mode": "accept", "canary_mode": "accept" if k == "con-leche" else "reject"} for k in KERNELS})
    r = run_v()
    same(r.rc, 1)
    check("canary_accepted" in r.json_obj()["causes"], f"kernel canary accept causes: {r.stdout}")

    # 2. Kernel times out on canary -> keeps its own cause kernel_timeout (D6 v2.3)
    sp.set_kernels(kernels={k: {"mode": "accept", "canary_mode": "timeout" if k == "con-ron" else "reject"} for k in KERNELS})
    r = run_v()
    same(r.rc, 1)
    check("kernel_timeout" in r.json_obj()["causes"], f"kernel canary timeout should yield kernel_timeout: {r.stdout}")
    check("canary_accepted" not in r.json_obj()["causes"], f"kernel canary timeout must not yield canary_accepted: {r.stdout}")

    # 3. Comparator accepts canary -> canary_accepted; comparator error/timeout on canary -> comparator_error (D6 v2.3)
    sp.set_kernels(kernels={k: {"mode": "accept", "canary_mode": "reject"} for k in KERNELS})
    sp.set_comparator(mode="accept", canary_mode="accept")
    r_ca = run_v()
    same(r_ca.rc, 1, "cmp canary accept exit")
    check("canary_accepted" in r_ca.json_obj()["causes"], f"cmp canary accept causes: {r_ca.stdout}")

    for bad_can, allowed_causes in (
        ("comparator_error", {"comparator_error"}),
        ("timeout", {"comparator_error"}),
        ("challenge_mismatch", {"challenge_mismatch", "comparator_error"}),
    ):
        sp.set_comparator(mode="accept", canary_mode=bad_can)
        r = run_v()
        same(r.rc, 1, f"cmp canary {bad_can} exit")
        got_c = set(r.json_obj()["causes"])
        check(bool(got_c & allowed_causes), f"cmp canary {bad_can} expected one of {allowed_causes}, got: {r.stdout}")
        check("canary_accepted" not in got_c, f"cmp canary {bad_can} must keep its own cause, not canary_accepted")

    # 4. Comparator mutates RUN/export, RUN/challenge, or RUN/canary while running -> export_failed (1)
    for mut_mode in ("mutate_export", "mutate_challenge"):
        sp.set_comparator(mode=mut_mode, canary_mode="forbidden_axiom")
        r = run_v()
        same(r.rc, 1, f"{mut_mode} exit")
        check("export_failed" in r.json_obj()["causes"], f"{mut_mode} causes: {r.stdout}")

    sp.set_comparator(mode="accept", canary_mode="mutate_canary")
    r = run_v()
    same(r.rc, 1, "mutate_canary exit")
    check("export_failed" in r.json_obj()["causes"], f"mutate_canary causes: {r.stdout}")

    # 5. Steward ruling (consultant-120) + D6 v2.4: kernel overwrites shared staged copy in mode off ->
    #    fail (exit 1), no receipt, export_failed (+ exact kernel_rejected / insufficient_independent_kernels iff applicable),
    #    AND RUN/export, comparator inputs, and caller's own files stay completely intact (separate path + dev/ino).
    orig_ch_exp = b'{"challenge":"staged-mut-check"}\n'
    sp_m, b_m, bdir_m, ch_m, exp_m, fvapi_m, _ = _setup_verify(
        ctx.home / "staged-mut",
        ctx,
        helper_cfg={"mode": "ok", "challenge_bytes": orig_ch_exp.decode("utf-8")},
        prefix_kwargs={"timeout_ms": 2000},
    )
    env_m = make_clean_env(ctx.home / "staged-mut", profile_file=sp_m.profile_path, sysroot=sp_m.prefix)
    orig_dir_bytes = {p.relative_to(bdir_m).as_posix(): p.read_bytes() for p in sorted(bdir_m.rglob("*")) if p.is_file()}
    orig_ch_bytes = ch_m.read_bytes()
    orig_exp_bytes = exp_m.read_bytes()
    orig_exp_sha = sha256_hex(orig_exp_bytes)
    orig_ch_exp_sha = sha256_hex(orig_ch_exp)

    sp_m.set_comparator(mode="accept", canary_mode="forbidden_axiom")
    sp_m.set_kernels(
        solution_sha256=orig_exp_sha,
        kernels={k: {"mode": "mutate_staged" if k == "leanchecker" else "accept", "canary_mode": "reject"} for k in KERNELS},
    )
    rm = run_cli(fvapi_m, ["--json", "verify", str(bdir_m), "--challenge", str(ch_m), "--export", str(exp_m)], env_m)
    same(rm.rc, 1, f"staged mutation must exit 1 under v2.4: {rm.stdout}")
    om = rm.json_obj()
    same(om["verdict"], "fail")
    check("receipt" not in om, "failed staged mutation must carry no receipt")
    got_causes = set(om["causes"])
    check("export_failed" in got_causes, f"staged mutation must include export_failed: {om}")
    any_rej = any(k["status"] == "reject" for k in om.get("kernels", []))
    acc_set = set(om.get("accepted_by", []))
    non_lean = {"nanoda", "con-leche", "con-ron"}
    need_iik = not ("leanchecker" in acc_set and bool(acc_set & non_lean))
    want_causes = {"export_failed"}
    if any_rej:
        want_causes.add("kernel_rejected")
    if need_iik:
        want_causes.add("insufficient_independent_kernels")
    same(got_causes, want_causes, f"staged mutation causes mismatch (kernels={om.get('kernels')})")
    same(om["export"], {"bytes": len(orig_exp_bytes), "from": "file", "sha256": orig_exp_sha}, "answer export metadata altered")

    # Verify RUN/export stayed whole and kernels used a distinct file (path AND dev/ino) from comparator's RUN/export
    cmp_sols = [rec for rec in sp_m.cmp_records() if not rec["is_canary"]]
    same(len(cmp_sols), 1, "expected 1 solution comparator run")
    same(cmp_sols[0]["solution_sha256"], orig_exp_sha, "comparator did not read original export sha256")
    same(cmp_sols[0]["challenge_sha256"], orig_ch_exp_sha, "comparator did not read original challenge sha256")
    k_sols = [rec for rec in sp_m.kernel_records() if not rec["is_canary"]]
    check(len(k_sols) >= 1, "expected kernel solution traces")
    check(any(r["name"] == "leanchecker" for r in k_sols), "mutating leanchecker did not run on solution")
    for krec in k_sols:
        check(krec["export_path"] != cmp_sols[0]["solution_path"], f"kernel {krec['name']} shared comparator export path!")
        check(
            (krec["export_dev"], krec["export_ino"]) != (cmp_sols[0]["solution_dev"], cmp_sols[0]["solution_ino"]),
            f"kernel {krec['name']} shared comparator export inode!",
        )
    # Caller's own files byte-for-byte unchanged
    same({p.relative_to(bdir_m).as_posix(): p.read_bytes() for p in sorted(bdir_m.rglob("*")) if p.is_file()}, orig_dir_bytes, "DIR changed")
    same(ch_m.read_bytes(), orig_ch_bytes, "challenge FILE changed")
    same(exp_m.read_bytes(), orig_exp_bytes, "--export FILE changed")

    # 6. D6 v2.9: at the first look of D6, RUN/export's SHA-256 must match the sum D5 took -> export_failed!
    #    Tested for BOTH `--export FILE` and bundle export (helper mutates RUN/export during D3 step 3, between D5 and D6).
    sp_fl, b_fl, bdir_fl, ch_fl, exp_fl, fvapi_fl, _ = _setup_verify(
        ctx.home / "d6-first-look",
        ctx,
        helper_cfg={"mode": "ok", "mutate_export_in_step3": True},
        prefix_kwargs={"timeout_ms": 2000},
    )
    sp_fl.set_comparator(mode="accept", canary_mode="forbidden_axiom")
    sp_fl.set_kernels(
        solution_sha256=b_fl.manifest["exports"][0]["sha256"],
        kernels={k: {"mode": "accept", "canary_mode": "reject"} for k in KERNELS},
    )
    want_fl_sha = b_fl.manifest["exports"][0]["sha256"]
    want_fl_bytes = len(b_fl.exports[0])
    key_fl = write_key_file(ctx.home / "d6-first-look" / "key", TEST_KEY)

    # 6a. --export FILE mutated between D5 and D6 first look -> export_failed, NO checker starts (D6 v2.10)!
    env_fl_f = make_clean_env(ctx.home / "d6-first-look" / "env-file", profile_file=sp_fl.profile_path, sysroot=sp_fl.prefix)
    r_fl_f = run_cli(fvapi_fl, ["--json", "verify", str(bdir_fl), "--challenge", str(ch_fl), "--export", str(exp_fl)], env_fl_f)
    same(r_fl_f.rc, 1, f"D6 first-look (--export FILE) must fail exit 1 (D6 v2.10): {r_fl_f.stdout}")
    o_fl_f = r_fl_f.json_obj()
    same(o_fl_f["verdict"], "fail")
    check("export_failed" in o_fl_f["causes"], f"D6 first-look (--export FILE) must report export_failed: {o_fl_f}")
    check("receipt" not in o_fl_f, "D6 first-look fail must carry no receipt")
    check("kernels" not in o_fl_f and "accepted_by" not in o_fl_f, f"D6 first-look fail must not run kernels: {o_fl_f}")
    same(o_fl_f.get("export"), {"bytes": want_fl_bytes, "from": "file", "sha256": want_fl_sha}, "record must keep D5 export sum/size")
    same(len(sp_fl.cmp_records()), 0, "D6 v2.10: comparator started despite export changing since D5 (--export FILE)")
    same(len(sp_fl.kernel_records()), 0, "D6 v2.10: kernel started despite export changing since D5 (--export FILE)")

    # 6b. Bundle export mutated between D5 and D6 first look -> export_failed, NO checker starts (D6 v2.10)!
    with MockService(expected_key=TEST_KEY, bundles=[b_fl]) as srv_fl:
        env_fl_b = make_clean_env(ctx.home / "d6-first-look" / "env-bundle", url=srv_fl.url, key_file=key_fl, profile_file=sp_fl.profile_path, sysroot=sp_fl.prefix)
        r_fl_b = run_cli(fvapi_fl, ["--json", "verify", str(bdir_fl), "--challenge", str(ch_fl)], env_fl_b)
        same(r_fl_b.rc, 1, f"D6 first-look (bundle) must fail exit 1 (D6 v2.10): {r_fl_b.stdout}")
        o_fl_b = r_fl_b.json_obj()
        same(o_fl_b["verdict"], "fail")
        check("export_failed" in o_fl_b["causes"], f"D6 first-look (bundle) must report export_failed: {o_fl_b}")
        check("receipt" not in o_fl_b, "D6 first-look fail must carry no receipt")
        check("kernels" not in o_fl_b and "accepted_by" not in o_fl_b, f"D6 first-look fail must not run kernels: {o_fl_b}")
        same(o_fl_b.get("export"), {"bytes": want_fl_bytes, "from": "bundle", "sha256": want_fl_sha}, "record must keep D5 bundle export sum/size")
        same(len(sp_fl.cmp_records()), 0, "D6 v2.10: comparator started despite export changing since D5 (bundle)")
        same(len(sp_fl.kernel_records()), 0, "D6 v2.10: kernel started despite export changing since D5 (bundle)")


def _case_d7_host_pins_and_tools(ctx: Ctx) -> None:
    # 1. PATH has a DIFFERENT lean version while FVAPI_LEAN_SYSROOT/bin/lean matches profile -> PASS (D7!)
    sp, bundle, bdir, ch_file, exp_file, fvapi, _ = _setup_verify(ctx.home / "ok-path", ctx)
    other_bin = ctx.home / "other-lean-bin"
    write_exec(
        other_bin / "lean",
        "#!/usr/bin/env -S python3 -I -B\nprint('Lean (version 4.99.0, x86_64-unknown-linux-gnu, commit other, Release)')\n",
    )
    env_ok = make_clean_env(ctx.home / "ok-path", path_prefix=[other_bin], profile_file=sp.profile_path, sysroot=sp.prefix)
    res_ok = run_cli(fvapi, ["--json", "verify", str(bdir), "--challenge", str(ch_file), "--export", str(exp_file)], env_ok)
    same(res_ok.rc, 0, f"wrong lean on PATH must not override sysroot/bin/lean: {res_ok.stdout} {res_ok.stderr}")

    # 2. Tampered kernel executable -> kernel_identity_mismatch (and runtime mismatch -> profile_mismatch)
    sp2, _, bdir2, ch2, exp2, fvapi2, _ = _setup_verify(ctx.home / "tamper-k", ctx)
    (sp2.prefix / "bin" / "con-ron").write_text("#!/bin/sh\necho tampered\n", encoding="utf-8")
    (sp2.prefix / "bin" / "con-ron").chmod(0o755)
    env2 = make_clean_env(ctx.home / "tamper-k", profile_file=sp2.profile_path, sysroot=sp2.prefix)
    r2 = run_cli(fvapi2, ["--json", "verify", str(bdir2), "--challenge", str(ch2), "--export", str(exp2)], env2)
    same(r2.rc, 1)
    check("kernel_identity_mismatch" in r2.json_obj()["causes"], f"tampered kernel causes: {r2.stdout}")

    # 3. Missing kernel library -> kernel_missing; tampered library -> kernel_identity_mismatch
    sp3, _, bdir3, ch3, exp3, fvapi3, _ = _setup_verify(ctx.home / "miss-lib", ctx)
    (sp3.prefix / "lib" / "lean" / "libFake.so").unlink()
    env3 = make_clean_env(ctx.home / "miss-lib", profile_file=sp3.profile_path, sysroot=sp3.prefix)
    r3 = run_cli(fvapi3, ["--json", "verify", str(bdir3), "--challenge", str(ch3), "--export", str(exp3)], env3)
    same(r3.rc, 1)
    check("kernel_missing" in r3.json_obj()["causes"], f"missing lib causes: {r3.stdout}")

    sp3b, _, bdir3b, ch3b, exp3b, fvapi3b, _ = _setup_verify(ctx.home / "tamper-lib", ctx)
    (sp3b.prefix / "lib" / "lean" / "libFake.so").write_bytes(b"TAMPERED-LIB")
    env3b = make_clean_env(ctx.home / "tamper-lib", profile_file=sp3b.profile_path, sysroot=sp3b.prefix)
    r3b = run_cli(fvapi3b, ["--json", "verify", str(bdir3b), "--challenge", str(ch3b), "--export", str(exp3b)], env3b)
    same(r3b.rc, 1)
    check("kernel_identity_mismatch" in r3b.json_obj()["causes"], f"tampered lib causes: {r3b.stdout}")

    # 4. Extra file in sysroot (runtime digest changes) -> profile_mismatch
    sp4, _, bdir4, ch4, exp4, fvapi4, _ = _setup_verify(ctx.home / "rt-extra", ctx)
    (sp4.prefix / "extra-file.txt").write_bytes(b"unexpected")
    env4 = make_clean_env(ctx.home / "rt-extra", profile_file=sp4.profile_path, sysroot=sp4.prefix)
    r4 = run_cli(fvapi4, ["--json", "verify", str(bdir4), "--challenge", str(ch4), "--export", str(exp4)], env4)
    same(r4.rc, 1)
    check("profile_mismatch" in r4.json_obj()["causes"])

    # 5. Wrong recheck.source_key in caller profile -> profile_mismatch
    sp5, _, bdir5, ch5, exp5, fvapi5, _ = _setup_verify(ctx.home / "bad-sk", ctx)
    bad_p = copy.deepcopy(sp5.profile)
    bad_p["recheck"]["source_key"] = "0" * 64
    bad_p["id"] = compute_profile_id(bad_p)
    bad_pp = ctx.home / "bad-sk" / "bad-sk-profile.json"
    bad_pp.write_bytes(canonical_json(bad_p) + b"\n")
    env5 = make_clean_env(ctx.home / "bad-sk", profile_file=bad_pp, sysroot=sp5.prefix)
    r5 = run_cli(fvapi5, ["--json", "verify", str(bdir5), "--challenge", str(ch5), "--export", str(exp5)], env5)
    same(r5.rc, 1)
    check("profile_mismatch" in r5.json_obj()["causes"], f"bad source_key causes: {r5.stdout}")

    # 5b. D7 v2.4: comparator.source targets differ from profile targets (even with matching source_sha256 + runtime.sha256) -> profile_mismatch!
    from TestsU9.tools import load_shipped_profile
    all_t = list(load_shipped_profile()["comparator"]["targets"])
    sp5b, _, bdir5b, ch5b, exp5b, fvapi5b, _ = _setup_verify(
        ctx.home / "bad-targets",
        ctx,
        prefix_kwargs={"check_lean_targets": [t for t in all_t if t != "Nat.add"]},
    )
    env5b = make_clean_env(ctx.home / "bad-targets", profile_file=sp5b.profile_path, sysroot=sp5b.prefix)
    r5b = run_cli(fvapi5b, ["--json", "verify", str(bdir5b), "--challenge", str(ch5b), "--export", str(exp5b)], env5b)
    same(r5b.rc, 1, f"mismatched Check.lean targets exit: {r5b.stdout}")
    check("profile_mismatch" in r5b.json_obj()["causes"], f"mismatched Check.lean targets causes: {r5b.stdout}")

    # 6. D7 v2.4: missing PATH tools — all nine checked even in recheck.mode off -> tool_missing naming each tool
    for omit in ("bash", "bwrap", "env", "git", "kill", "prlimit", "setsid", "sha256sum", "timeout"):
        fpath = make_filtered_path(ctx.home / f"no-{omit}", {omit})
        env_t = make_clean_env(ctx.home / "ok-path", base_path=fpath, profile_file=sp.profile_path, sysroot=sp.prefix)
        rt = run_cli(fvapi, ["--json", "verify", str(bdir), "--challenge", str(ch_file), "--export", str(exp_file)], env_t)
        same(rt.rc, 1, f"missing {omit} exit: {rt.stdout}")
        ot = rt.json_obj()
        check("tool_missing" in ot["causes"], f"missing {omit} causes: {ot}")
        check(any(omit in d for d in ot["diagnostics"]), f"missing {omit} diagnostic did not name tool: {ot['diagnostics']}")

    # 7. mode full with failing bwrap -> sandbox_failed
    sp7, _, bdir7, ch7, exp7, fvapi7, _ = _setup_verify(ctx.home / "sb-fail", ctx, prefix_kwargs={"recheck_mode": "full"})
    fake_bwrap_dir = ctx.home / "sb-fail" / "bwrap-bin"
    write_exec(fake_bwrap_dir / "bwrap", "#!/bin/sh\necho 'bwrap: user namespaces disabled' >&2\nexit 1\n")
    env7 = make_clean_env(ctx.home / "sb-fail", path_prefix=[fake_bwrap_dir], profile_file=sp7.profile_path, sysroot=sp7.prefix)
    r7 = run_cli(fvapi7, ["--json", "verify", str(bdir7), "--challenge", str(ch7), "--export", str(exp7)], env7)
    same(r7.rc, 1, f"bwrap fail exit: {r7.stdout}")
    check("sandbox_failed" in r7.json_obj()["causes"], f"bwrap fail causes: {r7.stdout}")

    # 8. D7 v2.3: pinned kernel executable that cannot start (mode 0644, non-executable) -> kernel_missing, no row for it
    sp8, _, bdir8, ch8, exp8, fvapi8, _ = _setup_verify(ctx.home / "noexec-k", ctx)
    (sp8.prefix / "bin" / "con-ron").chmod(0o644)
    env8 = make_clean_env(ctx.home / "noexec-k", profile_file=sp8.profile_path, sysroot=sp8.prefix)
    r8 = run_cli(fvapi8, ["--json", "verify", str(bdir8), "--challenge", str(ch8), "--export", str(exp8)], env8)
    same(r8.rc, 1, f"non-exec kernel exit: {r8.stdout}")
    o8 = r8.json_obj()
    check("kernel_missing" in o8["causes"], f"non-exec kernel causes: {o8}")
    same(len(o8.get("kernels", [])), len(KERNELS) - 1, f"expected the other {len(KERNELS) - 1} kernel rows to stand: {o8}")
    same({k["name"] for k in o8["kernels"]}, set(KERNELS) - {"con-ron"}, "unstarted kernel must have no row while others stand")
    check("kernels" in o8 and "accepted_by" in o8, "other 5 kernels ran so kernels + accepted_by must be present (F1 v2.3)")


def cases() -> list[Case]:
    return [
        Case("d1.dir-rules-and-tamper", "D1", "Missing/unreadable DIR or manifest -> usage; fvapi.bundle.v2 -> unsupported; symlinks/tamper -> bundle_mismatch; extra files ignored; re-summed DIR -> new sha256", _case_d1_usage_unsupported_and_dir_tamper),
        Case("d1.manifest-path-not-opened", "D1/H5", "Manifest A1 path rules validated before opening any listed file (inotify + FIFO trap)", _case_d1_manifest_path_not_opened),
        Case("d2.step1-causes-and-target", "D2/E3", "Every U5 D7 + U9 D2 step-1 cause, broken/missing helper, first matching target selection, package_modules under srcDir", _case_d2_helper_step1_and_target_select),
        Case("d3.step3-and-d7-parallel", "D3/D7/D9/E3", "Step 3 causes (name_taken, challenge_mismatch, unprintable_name, challenge_failed), helper EOF/spoiled line, and D3+D7 both reported", _case_d3_step3_and_side_by_side_d7),
        Case("d4.axioms-and-forged-manifest", "D4/H5", "Axiom intersection (caller ∩ X ∩ env), --axioms '', subset, --export null X, forged manifest axioms ignored, sorryAx/«sorryAx» -> usage", _case_d4_axioms_and_forged_manifest),
        Case("d5.export-load-failures", "D5", "Piece 404/spoiled -> bundle_mismatch; piece 500 -> internal; missing --export -> usage", _case_d5_export_failures),
        Case("d6.kernels-and-comparator", "D6/P1/P3", "All kernel & comparator outcomes (accept, reject, named/blank/cut/unmatched decline, crash, signal, timeout, P1 lineage policy)", _case_d6_kernels_and_comparator_outcomes),
        Case("d6.canaries-and-rehash", "D6/H5", "Kernel/comparator canary accept -> canary_accepted; non-refusal canary end keeps own cause; mutated export/challenge/canary/staged-copy -> export_failed", _case_d6_canaries_and_rehash),
        Case("d7.host-pins-and-tools", "D7/P2/D131", "Sysroot lean --version over PATH, Check.lean targets mismatch, tampered/missing kernel exe+lib, runtime digest, source_key, all 9 PATH tools, sandbox_failed, unstarted kernel", _case_d7_host_pins_and_tools),
    ]
