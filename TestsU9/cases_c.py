"""Named contract test cases for U9 Section C (Cache, run dir locking/sweep, modes, key secrecy)."""
from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
import fcntl
import os
import re
import signal
import stat
import subprocess
import time
from pathlib import Path

from TestsU9.cases_a import Case, Ctx, check, same
from TestsU9.server import MockService, make_bundle
from TestsU9.tools import (
    KERNELS,
    TEST_KEY,
    make_clean_env,
    make_curl_wrapper,
    make_synthetic_prefix,
    run_cli,
    stage_bin,
    write_key_file,
)


def _mode(p: Path) -> int:
    return stat.S_IMODE(p.lstat().st_mode)


def _case_cache_hit_and_spoiled_reload(ctx: Ctx) -> None:
    sp = make_synthetic_prefix(ctx.home)
    bundle = make_bundle(profile_id=sp.profile["id"])
    bdir = bundle.materialize_dir(ctx.home / "bundle")
    ch_file = ctx.home / "Ch.lean"
    ch_file.write_text("theorem Caller.thm : True := True.intro\n", encoding="utf-8")
    key_f = write_key_file(ctx.home / "key", TEST_KEY)
    fvapi, _ = stage_bin(ctx.home, ctx.fvapi, synthetic_helper={"mode": "ok"})
    cache = ctx.home / "cache"

    with MockService(expected_key=TEST_KEY, bundles=[bundle]) as srv:
        env = make_clean_env(ctx.home, url=srv.url, key_file=key_f, profile_file=sp.profile_path, sysroot=sp.prefix, cache_dir=cache)

        # Cold fetch populates archive cache
        res1 = run_cli(fvapi, ["--json", "fetch", bundle.archive_sha256, "-o", str(ctx.home / "out1")], env)
        same(res1.rc, 0, f"cold fetch failed: {res1.stdout}")
        same(srv.count_path(f"/v1/bundles/{bundle.archive_sha256}"), 1)

        # Warm fetch by SHA asks NOTHING of the service
        srv.clear_requests()
        res2 = run_cli(fvapi, ["--json", "fetch", bundle.archive_sha256, "-o", str(ctx.home / "out2")], env)
        same(res2.rc, 0, f"warm fetch failed: {res2.stdout}")
        same(len(srv.snapshot_requests()), 0, "warm fetch SHA made HTTP request")

        # Spoil cached archive -> client deletes it, reloads from service, succeeds, restores valid cache
        arch_cache = cache / "objects" / bundle.archive_sha256[:2] / bundle.archive_sha256[2:]
        arch_cache.write_bytes(b"corrupted" + bundle.archive_bytes[9:])
        res3 = run_cli(fvapi, ["--json", "fetch", bundle.archive_sha256, "-o", str(ctx.home / "out3")], env)
        same(res3.rc, 0, f"spoiled archive reload failed: {res3.stdout}")
        same(srv.count_path(f"/v1/bundles/{bundle.archive_sha256}"), 1, "spoiled archive was not reloaded")
        same(arch_cache.read_bytes(), bundle.archive_bytes, "reloaded cache bytes wrong")

        # Cold verify populates piece cache; warm verify asks NOTHING; spoiled piece reloads
        srv.clear_requests()
        res4 = run_cli(fvapi, ["--json", "verify", str(bdir), "--challenge", str(ch_file)], env)
        same(res4.rc, 0, f"cold verify failed: {res4.stdout}")
        p0 = bundle.manifest["exports"][0]["pieces"][0]
        same(srv.count_path(f"/v1/bundles/{bundle.archive_sha256}/pieces/{p0}"), 1)

        srv.clear_requests()
        res5 = run_cli(fvapi, ["--json", "verify", str(bdir), "--challenge", str(ch_file)], env)
        same(res5.rc, 0, f"warm verify failed: {res5.stdout}")
        same(len(srv.snapshot_requests()), 0, "warm verify made HTTP request")

        p_cache = cache / "objects" / p0[:2] / p0[2:]
        p_cache.write_bytes(b"bad-piece")
        res6 = run_cli(fvapi, ["--json", "verify", str(bdir), "--challenge", str(ch_file)], env)
        same(res6.rc, 0, f"spoiled piece reload failed: {res6.stdout}")
        same(srv.count_path(f"/v1/bundles/{bundle.archive_sha256}/pieces/{p0}"), 1, "spoiled piece not reloaded")
        same(p_cache.read_bytes(), bundle.pieces[p0], "reloaded piece bytes wrong")


def _case_two_clients_concurrent(ctx: Ctx) -> None:
    sp = make_synthetic_prefix(ctx.home)
    bundle = make_bundle(profile_id=sp.profile["id"])
    bdir = bundle.materialize_dir(ctx.home / "bundle")
    ch_file = ctx.home / "Ch.lean"
    ch_file.write_text("theorem Caller.thm : True := True.intro\n", encoding="utf-8")
    key_f = write_key_file(ctx.home / "key", TEST_KEY)
    fvapi, _ = stage_bin(ctx.home, ctx.fvapi, synthetic_helper={"mode": "ok"})
    cache = ctx.home / "shared-cache"

    with MockService(expected_key=TEST_KEY, bundles=[bundle]) as srv:
        env = make_clean_env(ctx.home, url=srv.url, key_file=key_f, profile_file=sp.profile_path, sysroot=sp.prefix, cache_dir=cache)

        def _fetch(idx: int) -> int:
            r = run_cli(fvapi, ["--json", "fetch", "demo.entry", "-o", str(ctx.home / f"conc-out-{idx}")], env)
            same(r.rc, 0, f"concurrent fetch {idx} failed: {r.stdout} {r.stderr}")
            return r.rc

        def _verify(idx: int) -> int:
            r = run_cli(fvapi, ["--json", "verify", str(bdir), "--challenge", str(ch_file)], env)
            same(r.rc, 0, f"concurrent verify {idx} failed: {r.stdout} {r.stderr}")
            return r.rc

        with ThreadPoolExecutor(max_workers=4) as pool:
            futs = [pool.submit(_fetch, 0), pool.submit(_fetch, 1), pool.submit(_verify, 0), pool.submit(_verify, 1)]
            for f in futs:
                same(f.result(), 0)

        # Verify cache objects intact and run dir exists and is empty
        arch_p = cache / "objects" / bundle.archive_sha256[:2] / bundle.archive_sha256[2:]
        same(arch_p.read_bytes(), bundle.archive_bytes)
        check((cache / "run").is_dir(), "cache/run directory was not created")
        run_entries = list((cache / "run").iterdir())
        same(run_entries, [], f"stale run dirs left after concurrent clients: {run_entries}")


def _case_run_cleanup_and_sweep(ctx: Ctx) -> None:
    bundle = make_bundle()
    key_f = write_key_file(ctx.home / "key", TEST_KEY)
    fvapi, _ = stage_bin(ctx.home, ctx.fvapi, ctx.helper)
    cache = ctx.home / "cache"
    runs_dir = cache / "run"

    # 1. SIGKILL mid-run leaves a run dir with unlocked lock; next client sweeps it!
    cw = make_curl_wrapper(ctx.home / "kill-cw", delay_ms=5000)
    with MockService(expected_key=TEST_KEY, bundles=[bundle]) as srv:
        env_slow = make_clean_env(ctx.home, path_prefix=[cw.bin_dir], url=srv.url, key_file=key_f, cache_dir=cache)
        proc = subprocess.Popen(
            [str(fvapi), "--json", "lookup", "--spec", "demo.spec"],
            env=env_slow,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
        )
        # Wait until a run directory with lock appears
        deadline = time.monotonic() + 10.0
        killed_dir: Path | None = None
        while time.monotonic() < deadline:
            if runs_dir.is_dir():
                dirs = [d for d in runs_dir.iterdir() if d.is_dir() and (d / "lock").is_file()]
                if dirs:
                    killed_dir = dirs[0]
                    break
            time.sleep(0.05)
        check(killed_dir is not None, "run dir with lock never appeared during active run")
        assert killed_dir is not None
        check(
            re.fullmatch(r"[0-9a-f]{32}", killed_dir.name) is not None,
            f"run dir name must be 32 lowercase hex digits (C2 v2.8), got {killed_dir.name!r}",
        )
        os.kill(proc.pid, signal.SIGKILL)
        proc.wait(timeout=5.0)
        check(killed_dir.exists(), "killed run dir should still exist before next sweep")

        old_ts = time.time() - 4000.0

        # 2. Live run dir (32 lowercase hex, holding flock) MUST NOT be swept
        live_dir = runs_dir / ("1" * 32)
        live_dir.mkdir(mode=0o700, exist_ok=True)
        live_lock = live_dir / "lock"
        live_fd = os.open(live_lock, os.O_CREAT | os.O_RDWR, 0o600)
        fcntl.flock(live_fd, fcntl.LOCK_EX | fcntl.LOCK_NB)

        # 3. Lockless 32-hex run dir < 1 hour old MUST be kept; > 1 hour old MUST be swept
        young_nolock = runs_dir / ("2" * 32)
        young_nolock.mkdir(mode=0o700, exist_ok=True)
        (young_nolock / "marker").write_bytes(b"young")

        old_nolock = runs_dir / ("3" * 32)
        old_nolock.mkdir(mode=0o700, exist_ok=True)
        (old_nolock / "marker").write_bytes(b"old")
        os.utime(old_nolock, (old_ts, old_ts))

        # 4. C2 v2.8: non-32-hex names, symlinks (even with 32-hex name!), and regular files MUST be left alone!
        keep_non_hex: list[Path] = []
        for bad_name in ("not-32-hex", "a" * 31, "a" * 33, "A" * 32):
            bd = runs_dir / bad_name
            bd.mkdir(mode=0o700, exist_ok=True)
            (bd / "lock").write_bytes(b"")
            (bd / "marker").write_bytes(b"keep")
            os.utime(bd, (old_ts, old_ts))
            keep_non_hex.append(bd)

        ext_target = ctx.home / "ext-run-target"
        ext_target.mkdir(mode=0o700)
        (ext_target / "lock").write_bytes(b"")
        (ext_target / "marker").write_bytes(b"untouched")
        os.utime(ext_target, (old_ts, old_ts))
        sym_32hex = runs_dir / ("4" * 32)
        sym_32hex.symlink_to(ext_target)

        file_32hex = runs_dir / ("5" * 32)
        file_32hex.write_bytes(b"regular-file")
        os.utime(file_32hex, (old_ts, old_ts))

        try:
            env_fast = make_clean_env(ctx.home, url=srv.url, key_file=key_f, cache_dir=cache)
            res = run_cli(fvapi, ["--json", "lookup", "--spec", "demo.spec"], env_fast)
            same(res.rc, 0, f"sweep run failed: {res.stdout} {res.stderr}")
            check(not killed_dir.exists(), "killed run dir was NOT swept on next start")
            check(live_dir.exists(), "live run dir (held flock) was WRONGLY swept!")
            check(young_nolock.exists(), "lockless dir < 1 hour old was WRONGLY swept!")
            check(not old_nolock.exists(), "lockless dir > 1 hour old was NOT swept!")
            for bd in keep_non_hex:
                check(bd.is_dir() and (bd / "marker").read_bytes() == b"keep", f"non-32-hex dir {bd.name!r} was WRONGLY swept (C2 v2.8)!")
            check(sym_32hex.is_symlink(), "symlink in run/ was WRONGLY swept (C2 v2.8)!")
            check((ext_target / "marker").read_bytes() == b"untouched", "symlink target outside run/ was modified!")
            check(file_32hex.is_file() and file_32hex.read_bytes() == b"regular-file", "regular file in run/ was WRONGLY swept (C2 v2.8)!")
        finally:
            os.close(live_fd)

        # Now that live_fd is closed, next run sweeps live_dir too (leaving non-hex + symlink + regular file intact)
        env_fast2 = make_clean_env(ctx.home, url=srv.url, key_file=key_f, cache_dir=cache)
        res2 = run_cli(fvapi, ["--json", "lookup", "--spec", "demo.spec"], env_fast2)
        same(res2.rc, 0)
        check(not live_dir.exists(), "released lock dir was not swept")
        check(sym_32hex.is_symlink() and (ext_target / "marker").is_file(), "symlink swept on second run")


def _case_modes_and_no_key_leak(ctx: Ctx) -> None:
    sp = make_synthetic_prefix(ctx.home)
    bundle = make_bundle(
        profile_id=sp.profile["id"],
        extra_files=[("Demo.lean", b"theorem Demo.thm : True := True.intro\n"), ("sub/Helper.lean", b"-- helper\n")],
    )
    ch_file = ctx.home / "Ch.lean"
    ch_file.write_text("theorem Caller.thm : True := True.intro\n", encoding="utf-8")
    key_f = write_key_file(ctx.home / "key", TEST_KEY)
    cw = make_curl_wrapper(ctx.home)
    fvapi, helper = stage_bin(ctx.home, ctx.fvapi, synthetic_helper={"mode": "ok"})
    assert helper is not None
    cache = ctx.home / "cache"
    unpack_dst = ctx.home / "unpacked"

    # C3 v2.8: pre-create cache, objects, run with permissive 0755 -> client must reset all three to 0700 at start!
    cache.mkdir(mode=0o755)
    (cache / "objects").mkdir(mode=0o755)
    (cache / "run").mkdir(mode=0o755)
    cache.chmod(0o755)
    (cache / "objects").chmod(0o755)
    (cache / "run").chmod(0o755)

    with MockService(expected_key=TEST_KEY, bundles=[bundle]) as srv:
        env = make_clean_env(
            ctx.home,
            path_prefix=[cw.bin_dir],
            url=srv.url,
            key_file=key_f,
            profile_file=sp.profile_path,
            sysroot=sp.prefix,
            cache_dir=cache,
        )
        # Fetch + unpack
        res_f = run_cli(fvapi, ["--json", "fetch", "demo.entry", "-o", str(unpack_dst)], env)
        same(res_f.rc, 0, f"fetch failed: {res_f.stdout} {res_f.stderr}")
        # Verify
        res_v = run_cli(fvapi, ["--json", "verify", str(unpack_dst), "--challenge", str(ch_file)], env)
        same(res_v.rc, 0, f"verify failed: {res_v.stdout} {res_v.stderr}")

        # C3: check permissions on cache dirs/files and unpacked dirs/files (never vacuous loops!)
        same(_mode(cache), 0o700, "cache dir mode not tightened from 0755 to 0700 (C3 v2.8)")
        same(_mode(cache / "objects"), 0o700, "objects dir mode not tightened from 0755 to 0700 (C3 v2.8)")
        same(_mode(cache / "run"), 0o700, "run dir mode not tightened from 0755 to 0700 (C3 v2.8)")
        arch_cached = cache / "objects" / bundle.archive_sha256[:2] / bundle.archive_sha256[2:]
        check(arch_cached.is_file(), "expected cached archive missing")
        shards = list((cache / "objects").iterdir())
        check(len(shards) >= 1, "cache/objects must have at least one shard")
        for shard in shards:
            same(_mode(shard), 0o700, f"shard {shard.name} mode")
            objs = list(shard.iterdir())
            check(len(objs) >= 1, f"shard {shard.name} unexpectedly empty")
            for obj in objs:
                same(_mode(obj), 0o600, f"object {obj.name} mode")

        # C3 v2.10 repeat check: loosen cache/objects/run + an untouched shard to 0755; warm start tightens the own three to 0700 (shards not walked)
        untouched_shard = cache / "objects" / ("ff" if bundle.archive_sha256[:2] != "ff" else "ee")
        untouched_shard.mkdir(mode=0o755, exist_ok=True)
        untouched_shard.chmod(0o755)
        cache.chmod(0o755)
        (cache / "objects").chmod(0o755)
        (cache / "run").chmod(0o755)
        res_warm = run_cli(fvapi, ["--json", "lookup", "--spec", "demo.spec"], env)
        same(res_warm.rc, 0, f"warm lookup failed: {res_warm.stdout}")
        same(_mode(cache), 0o700, "cache dir mode not tightened on warm start (C3 v2.10)")
        same(_mode(cache / "objects"), 0o700, "objects dir mode not tightened on warm start (C3 v2.10)")
        same(_mode(cache / "run"), 0o700, "run dir mode not tightened on warm start (C3 v2.10)")
        same(_mode(untouched_shard), 0o755, "untouched shard should not be walked on start (C3 v2.10)")
        untouched_shard.rmdir()

        same(_mode(unpack_dst), 0o700, "unpacked root dir mode")
        same(_mode(unpack_dst / "sub"), 0o700, "unpacked subdir mode")
        same(_mode(unpack_dst / "manifest.json"), 0o600, "unpacked manifest mode")
        same(_mode(unpack_dst / "Demo.lean"), 0o600, "unpacked file mode")
        same(_mode(unpack_dst / "sub" / "Helper.lean"), 0o600, "unpacked nested file mode")

        # D6: check export, challenge, canary modes as observed by comparator (0444)
        cmp_recs = sp.cmp_records()
        check(len(cmp_recs) >= 2, "expected solution + canary comparator runs")
        for rec in cmp_recs:
            same(rec["challenge_mode"], "0o444", f"challenge/canary mode in comparator ({rec})")
            same(rec["solution_mode"], "0o444", f"solution/canary mode in comparator ({rec})")

        # Key secrecy across outputs, traces (must exist!), cache, unpacked files
        check(helper.trace.is_file(), "helper trace missing")
        check(sp.cmp_trace.is_file(), "comparator trace missing")
        k_trace_files = sorted(sp.kernel_trace.glob("k-*.json"))
        check(len(k_trace_files) >= len(KERNELS), f"expected >= {len(KERNELS)} kernel traces, got {len(k_trace_files)}")
        for text_label, text in (
            ("fetch stdout", res_f.stdout),
            ("fetch stderr", res_f.stderr),
            ("verify stdout", res_v.stdout),
            ("verify stderr", res_v.stderr),
            ("helper trace", helper.trace.read_text(encoding="utf-8")),
            ("cmp trace", sp.cmp_trace.read_text(encoding="utf-8")),
            ("kernel trace", "\n".join(p.read_text(encoding="utf-8") for p in k_trace_files)),
        ):
            check(TEST_KEY not in text, f"KEY LEAKED in {text_label}!")
        checked_files = 0
        for base in (cache, unpack_dst):
            for p in base.rglob("*"):
                if p.is_file():
                    checked_files += 1
                    check(TEST_KEY.encode("ascii") not in p.read_bytes(), f"KEY LEAKED in file {p}!")
        check(checked_files >= 4, f"expected >= 4 files scanned for key secrecy, got {checked_files}")


def cases() -> list[Case]:
    return [
        Case("c1.cache-hit-and-spoiled", "C1/D5", "Cached archive/pieces make 0 HTTP requests; corrupted cache files are deleted and reloaded", _case_cache_hit_and_spoiled_reload),
        Case("c1.two-clients-concurrent", "C1/C2", "Concurrent clients sharing one cache succeed without lock contention or stale run dirs", _case_two_clients_concurrent),
        Case("c2.run-cleanup-and-sweep", "C2", "Run dir removed at end; killed run swept; live flock kept; lockless dir swept iff > 1 h", _case_run_cleanup_and_sweep),
        Case("c3.modes-and-key-secrecy", "C3/D6/A1", "0700 dirs, 0600 files, 0444 challenge/canary/export; zero key bytes in outputs, traces or files", _case_modes_and_no_key_leak),
    ]
