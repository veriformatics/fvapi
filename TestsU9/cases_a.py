"""Named contract test cases for U9 Section A (Settings)."""
from __future__ import annotations

import copy
from dataclasses import dataclass
import os
from pathlib import Path
import stat
from typing import Any, Callable

from TestsU9.server import CertBundle, MockService, canonical_json, make_bundle
from TestsU9.tools import (
    TEST_KEY,
    compute_profile_id,
    make_clean_env,
    make_curl_wrapper,
    make_synthetic_prefix,
    run_cli,
    stage_bin,
    write_key_file,
)

J = dict[str, Any]


@dataclass(frozen=True)
class Ctx:
    fvapi: Path
    helper: Path | None
    home: Path
    certs: CertBundle
    without_helper: bool = False


@dataclass(frozen=True)
class Case:
    name: str
    clause: str
    why: str
    fn: Callable[[Ctx], None]
    slow: bool = False
    needs_helper: bool = False


def check(cond: bool, msg: str = "assertion failed") -> None:
    if not cond:
        raise AssertionError(msg)


def same(got: Any, want: Any, msg: str = "") -> None:
    if got != want:
        raise AssertionError(f"{msg}: got {got!r}, want {want!r}" if msg else f"got {got!r}, want {want!r}")


def _assert_usage(res: Any, *, must_not_leak: str | None = None, name_hint: str = "") -> None:
    same(res.rc, 2, f"{name_hint} exit code")
    obj = res.json_obj()
    same(obj.get("error"), "usage", f"{name_hint} error code")
    check(isinstance(obj.get("detail"), str) and len(obj["detail"]) > 0, f"{name_hint} missing detail")
    if must_not_leak:
        check(must_not_leak not in res.stdout, f"{name_hint} leaked key on stdout")
        check(must_not_leak not in res.stderr, f"{name_hint} leaked key on stderr")


def _case_url_bounds(ctx: Ctx) -> None:
    fvapi, _ = stage_bin(ctx.home, ctx.fvapi, ctx.helper)
    key_file = write_key_file(ctx.home / "key", TEST_KEY)
    bundle = make_bundle()

    with MockService(expected_key=TEST_KEY, bundles=[bundle]) as srv:
        # Valid http loopback with and without trailing slash
        for url in (srv.url, srv.url + "/"):
            env = make_clean_env(ctx.home, url=url, key_file=key_file)
            res = run_cli(fvapi, ["--json", "lookup", "--spec", "demo.spec"], env)
            same(res.rc, 0, f"valid url {url} failed: {res.stdout} {res.stderr}")

        # Boundary valid URLs (syntax passes A1; curl wrapper verifies exact normalized origin reached curl)
        for idx, (valid_url, want_origin) in enumerate((
            ("http://127.0.0.1:1", "http://127.0.0.1:1"),
            ("http://127.0.0.1:65535/", "http://127.0.0.1:65535"),
            ("http://[::1]:1", "http://[::1]:1"),
            ("http://[::1]:65535/", "http://[::1]:65535"),
            ("https://127.0.0.1:1", "https://127.0.0.1:1"),
            ("https://[::1]:1/", "https://[::1]:1"),
        )):
            cw_v = make_curl_wrapper(ctx.home / f"vurl-{idx}", script=[
                {"action": "fake", "rc": 7, "stderr": "curl: (7) simulated connect fail\n"},
            ])
            env = make_clean_env(ctx.home / f"vurl-e-{idx}", path_prefix=[cw_v.bin_dir], url=valid_url, key_file=key_file)
            res = run_cli(fvapi, ["--json", "lookup", "--spec", "demo.spec"], env)
            same(res.rc, 5, f"valid URL {valid_url!r} should reach curl and exit 5: {res.stdout}")
            same(res.json_obj()["error"], "unreachable", f"valid URL {valid_url!r} error")
            recs = cw_v.records()
            check(len(recs) >= 1, f"valid URL {valid_url!r} never invoked curl")
            check(f'url = "{want_origin}/v1/lookup"' in recs[0]["stdin"], f"valid URL {valid_url!r} curl stdin: {recs[0]['stdin']}")

        # Invalid URLs: nearest neighbours on every A1 rule must fail exit 2 usage BEFORE any request
        srv.clear_requests()
        bad_urls = [
            "http://localhost:8080",
            "http://example.com",
            "http://127.0.0.2:8080",
            "http://[0:0:0:0:0:0:0:1]:8080",
            "HTTP://127.0.0.1:8080",
            "HTTPS://127.0.0.1:8080",
            "ftp://127.0.0.1:8080",
            f"{srv.url}//",
            f"{srv.url}/v1",
            f"{srv.url}?a=1",
            f"{srv.url}#frag",
            "https://user@127.0.0.1:8080",
            "https://127.0.0.1:0",
            "https://127.0.0.1:65536",
            "https://127.0.0.1:080",
            "https://127.0.0.1:",
            "https://",
            "https://" + "a" * 254,
            "https://[a]",
            "https://[" + "a" * 46 + "]",
            "https://bad_host.example",
            "https://bad host.example",
            'https://bad"host.example',
            "https://bad\\host.example",
        ]
        for bad in bad_urls:
            env = make_clean_env(ctx.home, url=bad, key_file=key_file)
            res = run_cli(fvapi, ["--json", "lookup", "--spec", "demo.spec"], env)
            _assert_usage(res, must_not_leak=TEST_KEY, name_hint=f"bad url {bad!r}")
        same(len(srv.snapshot_requests()), 0, "invalid URL caused network request")


def _case_config_precedence(ctx: Ctx) -> None:
    fvapi, _ = stage_bin(ctx.home, ctx.fvapi, ctx.helper)
    bundle = make_bundle()

    with MockService(expected_key=TEST_KEY, bundles=[bundle]) as srv:
        # 1. $HOME/.config/fvapi/{url,key} fallback when XDG_CONFIG_HOME is unset/empty
        home_dir = ctx.home / "h1"
        cfg_home = home_dir / ".config" / "fvapi"
        cfg_home.mkdir(parents=True)
        (cfg_home / "url").write_text(srv.url + "\n", encoding="utf-8")
        write_key_file(cfg_home / "key", TEST_KEY)
        env = make_clean_env(ctx.home, home_dir=home_dir, extra={"XDG_CONFIG_HOME": "", "XDG_CACHE_HOME": ""})
        res = run_cli(fvapi, ["--json", "lookup", "--spec", "demo.spec"], env)
        same(res.rc, 0, f"HOME config fallback failed: {res.stdout} {res.stderr}")
        check((home_dir / ".cache" / "fvapi" / "objects").is_dir(), "default HOME cache not used")

        # 2. XDG_CONFIG_HOME overrides HOME/.config; XDG_CACHE_HOME overrides HOME/.cache
        xdg_cfg = ctx.home / "xdg2"
        xdg_cache = ctx.home / "xcache2"
        (xdg_cfg / "fvapi").mkdir(parents=True)
        (xdg_cfg / "fvapi" / "url").write_text(srv.url, encoding="utf-8")
        write_key_file(xdg_cfg / "fvapi" / "key", TEST_KEY)
        # Put invalid url in HOME to prove XDG wins
        (cfg_home / "url").write_text("http://wrong.invalid\n", encoding="utf-8")
        env2 = make_clean_env(ctx.home, home_dir=home_dir, xdg_config=xdg_cfg, xdg_cache=xdg_cache)
        res2 = run_cli(fvapi, ["--json", "lookup", "--spec", "demo.spec"], env2)
        same(res2.rc, 0, f"XDG config override failed: {res2.stdout} {res2.stderr}")
        check((xdg_cache / "fvapi" / "objects").is_dir(), "XDG_CACHE_HOME not used")

        # 3. Empty FVAPI_URL="" falls back to config file; explicit FVAPI_URL overrides invalid config file
        env3 = make_clean_env(ctx.home, xdg_config=xdg_cfg, xdg_cache=xdg_cache, extra={"FVAPI_URL": "", "FVAPI_KEY_FILE": ""})
        res3 = run_cli(fvapi, ["--json", "lookup", "--spec", "demo.spec"], env3)
        same(res3.rc, 0, f"empty env var did not fall back: {res3.stdout} {res3.stderr}")

        (xdg_cfg / "fvapi" / "url").write_text("http://wrong.invalid\n", encoding="utf-8")
        key_f = write_key_file(ctx.home / "override-key", TEST_KEY)
        (xdg_cfg / "fvapi" / "key").write_text("not-a-key\n", encoding="utf-8")
        custom_cache = ctx.home / "custom-cache"
        env4 = make_clean_env(
            ctx.home,
            url=srv.url,
            key_file=key_f,
            cache_dir=custom_cache,
            xdg_config=xdg_cfg,
            xdg_cache=xdg_cache,
        )
        res4 = run_cli(fvapi, ["--json", "lookup", "--spec", "demo.spec"], env4)
        same(res4.rc, 0, f"env var did not override bad config file: {res4.stdout} {res4.stderr}")
        check((custom_cache / "objects").is_dir(), "FVAPI_CACHE did not override XDG_CACHE_HOME")

        # 4. Relative XDG_CONFIG_HOME / XDG_CACHE_HOME do NOT count (A1 v2.3) -> fall back to HOME
        (cfg_home / "url").write_text(srv.url + "\n", encoding="utf-8")
        rel_env = make_clean_env(
            ctx.home,
            home_dir=home_dir,
            extra={"XDG_CONFIG_HOME": "relative/xdg", "XDG_CACHE_HOME": "relative/cache"},
        )
        res5 = run_cli(fvapi, ["--json", "lookup", "--spec", "demo.spec"], rel_env)
        same(res5.rc, 0, f"relative XDG vars should fall back to HOME: {res5.stdout} {res5.stderr}")
        check(not (ctx.home / "relative").exists(), "relative XDG_CACHE_HOME was wrongly used")

        # 5. Text in url config file with 2 trailing LFs -> usage (A1 v2.3: at most one LF)
        xdg_lf = ctx.home / "xdg-lf"
        (xdg_lf / "fvapi").mkdir(parents=True)
        (xdg_lf / "fvapi" / "url").write_text(srv.url + "\n\n", encoding="utf-8")
        write_key_file(xdg_lf / "fvapi" / "key", TEST_KEY)
        res_lf = run_cli(fvapi, ["--json", "lookup", "--spec", "demo.spec"], make_clean_env(ctx.home, xdg_config=xdg_lf))
        _assert_usage(res_lf, name_hint="url file double LF")


def _case_key_file_rules(ctx: Ctx) -> None:
    fvapi, _ = stage_bin(ctx.home, ctx.fvapi, ctx.helper)
    bundle = make_bundle()

    with MockService(expected_key=TEST_KEY, bundles=[bundle]) as srv:
        # Valid without trailing LF and with single LF
        for lf in (False, True):
            kf = write_key_file(ctx.home / f"key-ok-{lf}", TEST_KEY, trailing_lf=lf)
            env = make_clean_env(ctx.home, url=srv.url, key_file=kf)
            res = run_cli(fvapi, ["--json", "lookup", "--spec", "demo.spec"], env)
            same(res.rc, 0, f"valid key (lf={lf}) failed: {res.stdout}")

        srv.clear_requests()
        bad_contents = [
            ("double-lf", (TEST_KEY + "\n\n").encode()),
            ("crlf", (TEST_KEY + "\r\n").encode()),
            ("leading-space", (" " + TEST_KEY + "\n").encode()),
            ("trailing-space", (TEST_KEY + " \n").encode()),
            ("short-id", ("fvapi_" + "0" * 11 + "_" + "a" * 64 + "\n").encode()),
            ("long-id", ("fvapi_" + "0" * 13 + "_" + "a" * 64 + "\n").encode()),
            ("short-secret", ("fvapi_" + "0" * 12 + "_" + "a" * 63 + "\n").encode()),
            ("long-secret", ("fvapi_" + "0" * 12 + "_" + "a" * 65 + "\n").encode()),
            ("upper-hex", (TEST_KEY.upper() + "\n").encode()),
            ("wrong-prefix", ("token_" + "0" * 12 + "_" + "a" * 64 + "\n").encode()),
            ("empty", b""),
            ("non-utf8", b"\xff\xfe\xfd"),
        ]
        for label, raw in bad_contents:
            kf = ctx.home / f"bad-key-{label}"
            kf.write_bytes(raw)
            env = make_clean_env(ctx.home, url=srv.url, key_file=kf)
            res = run_cli(fvapi, ["--json", "lookup", "--spec", "demo.spec"], env)
            _assert_usage(res, must_not_leak=TEST_KEY, name_hint=f"bad key {label}")
            # Must not echo key bytes on failure
            if len(raw) >= 20 and raw.isascii():
                check(raw.decode().strip() not in res.stdout + res.stderr, f"key content leaked for {label}")

        # Missing key file + unreadable key file
        missing_kf = ctx.home / "no-such-key"
        env_m = make_clean_env(ctx.home, url=srv.url, key_file=missing_kf)
        _assert_usage(run_cli(fvapi, ["--json", "lookup", "--spec", "demo.spec"], env_m), name_hint="missing key file")

        unreadable_kf = write_key_file(ctx.home / "unreadable-key", TEST_KEY)
        unreadable_kf.chmod(0o000)
        try:
            env_u = make_clean_env(ctx.home, url=srv.url, key_file=unreadable_kf)
            _assert_usage(run_cli(fvapi, ["--json", "lookup", "--spec", "demo.spec"], env_u), must_not_leak=TEST_KEY, name_hint="unreadable key")
        finally:
            unreadable_kf.chmod(0o600)

        same(len(srv.snapshot_requests()), 0, "bad key file caused HTTP request")


def _case_other_settings_bounds(ctx: Ctx) -> None:
    sp = make_synthetic_prefix(ctx.home)
    bundle = make_bundle(profile_id=sp.profile["id"])
    bdir = bundle.materialize_dir(ctx.home / "bundle")
    ch_file = ctx.home / "Ch.lean"
    ch_file.write_text("theorem Caller.thm : True := True.intro\n", encoding="utf-8")
    exp_file = ctx.home / "sol.exp"
    exp_file.write_bytes(bundle.exports[0])

    fvapi, _ = stage_bin(ctx.home, ctx.fvapi, synthetic_helper={"mode": "ok"})
    key_f = write_key_file(ctx.home / "key", TEST_KEY)

    # FVAPI_JOBS bounds: 1 and 16 pass; 0, 17, -1, 01, abc -> usage
    for good_jobs in ("1", "16"):
        env = make_clean_env(ctx.home, profile_file=sp.profile_path, sysroot=sp.prefix, jobs=good_jobs)
        res = run_cli(fvapi, ["--json", "verify", str(bdir), "--challenge", str(ch_file), "--export", str(exp_file)], env)
        same(res.rc, 0, f"FVAPI_JOBS={good_jobs} failed: {res.stdout} {res.stderr}")
    for bad_jobs in ("0", "17", "-1", "01", "abc", "2 "):
        env = make_clean_env(ctx.home, profile_file=sp.profile_path, sysroot=sp.prefix, jobs=bad_jobs)
        res = run_cli(fvapi, ["--json", "verify", str(bdir), "--challenge", str(ch_file), "--export", str(exp_file)], env)
        _assert_usage(res, name_hint=f"FVAPI_JOBS={bad_jobs!r}")

    # FVAPI_CA missing / directory / file without certificate (A1 v2.3) -> usage
    empty_ca = ctx.home / "empty-ca.pem"
    empty_ca.write_bytes(b"")
    text_ca = ctx.home / "text-ca.pem"
    text_ca.write_text("not a certificate at all\n", encoding="utf-8")
    privkey_ca = ctx.home / "privkey-only.pem"
    privkey_ca.write_text("-----BEGIN PRIVATE KEY-----\nAAAA\n-----END PRIVATE KEY-----\n", encoding="utf-8")
    for bad_ca in (ctx.home / "no-ca.pem", ctx.home, empty_ca, text_ca, privkey_ca):
        env = make_clean_env(ctx.home, url="http://127.0.0.1:1", key_file=key_f, ca_file=bad_ca)
        _assert_usage(run_cli(fvapi, ["--json", "lookup", "--spec", "demo.spec"], env), name_hint=f"bad CA {bad_ca}")

    # ca.pem inside config dir without certificate -> usage (A1 v2.3)
    xdg_badca = ctx.home / "xdg-badca"
    (xdg_badca / "fvapi").mkdir(parents=True)
    (xdg_badca / "fvapi" / "ca.pem").write_text("no cert here\n", encoding="utf-8")
    env_badca = make_clean_env(ctx.home, url="http://127.0.0.1:1", key_file=key_f, xdg_config=xdg_badca)
    _assert_usage(run_cli(fvapi, ["--json", "lookup", "--spec", "demo.spec"], env_badca), name_hint="config ca.pem without cert")

    # A2 v2.3: options unknown, twice, or without value -> usage (2)
    env_opt = make_clean_env(ctx.home, url="http://127.0.0.1:1", key_file=key_f, profile_file=sp.profile_path, sysroot=sp.prefix)
    for bad_cli in (
        ["--json", "lookup", "--unknown", "x"],
        ["--json", "lookup", "--spec", "a", "--spec", "b"],
        ["--json", "lookup", "--spec"],
        ["--json", "fetch", "demo.entry", "-o"],
        ["--json", "fetch", "demo.entry", "-o", str(ctx.home / "a"), "-o", str(ctx.home / "b")],
        ["--json", "fetch", "demo.entry", "--revision", "1", "--revision", "2", "-o", str(ctx.home / "a")],
        ["--json", "fetch", "demo.entry", "--bogus", "1", "-o", str(ctx.home / "a")],
        ["--json", "verify", str(bdir), "--challenge"],
        ["--json", "verify", str(bdir), "--challenge", str(ch_file), "--challenge", str(ch_file)],
        ["--json", "verify", str(bdir), "--challenge", str(ch_file), "--axioms"],
        ["--json", "verify", str(bdir), "--challenge", str(ch_file), "--axioms", "propext", "--axioms", "Quot.sound"],
        ["--json", "verify", str(bdir), "--challenge", str(ch_file), "--bogus", "1"],
    ):
        _assert_usage(run_cli(fvapi, bad_cli, env_opt), name_hint=f"bad cli {bad_cli}")

    # FVAPI_LEAN_SYSROOT nonexistent / regular file -> usage
    for bad_sr in (ctx.home / "no-sysroot", ch_file):
        env = make_clean_env(ctx.home, profile_file=sp.profile_path, sysroot=bad_sr)
        _assert_usage(
            run_cli(fvapi, ["--json", "verify", str(bdir), "--challenge", str(ch_file), "--export", str(exp_file)], env),
            name_hint=f"bad sysroot {bad_sr}",
        )

    # FVAPI_CACHE pointing to a regular file -> usage
    env_cf = make_clean_env(ctx.home, profile_file=sp.profile_path, sysroot=sp.prefix, cache_dir=ch_file)
    _assert_usage(
        run_cli(fvapi, ["--json", "verify", str(bdir), "--challenge", str(ch_file), "--export", str(exp_file)], env_cf),
        name_hint="cache is regular file",
    )

    # Profile validation errors (--profile / FVAPI_PROFILE)
    bad_profiles: list[tuple[str, Callable[[J], None]]] = [
        ("bad-id", lambda p: p.update(id="sha256:" + "0" * 64)),
        ("version-1", lambda p: (p.update(version=1), p.update(id=compute_profile_id(p))) and None),
        ("version-3", lambda p: (p.update(version=3), p.update(id=compute_profile_id(p))) and None),
        ("no-indep-kernel", lambda p: (p.update(kernels=[k for k in p["kernels"] if k["name"] in ("leanchecker", "lean4lean")]), p.update(id=compute_profile_id(p))) and None),
        ("no-leanchecker", lambda p: (p.update(kernels=[k for k in p["kernels"] if k["name"] == "nanoda"]), p.update(id=compute_profile_id(p))) and None),
        ("status-map-129", lambda p: (p["kernels"][0]["status_map"].update({"129": "reject"}), p.update(id=compute_profile_id(p))) and None),
        ("zero-timeout", lambda p: (p["kernels"][0].update(timeout_ms=0), p.update(id=compute_profile_id(p))) and None),
        ("keep-gt-output", lambda p: (p["caps"].update(keep_bytes=999999, output_bytes=100), p.update(id=compute_profile_id(p))) and None),
    ]
    for label, mut in bad_profiles:
        p = copy.deepcopy(sp.profile)
        mut(p)
        pp = ctx.home / f"bad-profile-{label}.json"
        pp.write_bytes(canonical_json(p) + b"\n")
        env = make_clean_env(ctx.home, sysroot=sp.prefix)
        res = run_cli(fvapi, ["--json", "verify", str(bdir), "--challenge", str(ch_file), "--export", str(exp_file), "--profile", str(pp)], env)
        _assert_usage(res, name_hint=f"bad profile {label}")

    # --profile overrides invalid FVAPI_PROFILE
    bad_p = ctx.home / "bad-env-profile.json"
    bad_p.write_text("{not-json", encoding="utf-8")
    env_ov = make_clean_env(ctx.home, profile_file=bad_p, sysroot=sp.prefix)
    res_ov = run_cli(
        fvapi,
        ["--json", "verify", str(bdir), "--challenge", str(ch_file), "--export", str(exp_file), "--profile", str(sp.profile_path)],
        env_ov,
    )
    same(res_ov.rc, 0, f"--profile should override FVAPI_PROFILE: {res_ov.stdout} {res_ov.stderr}")


def _case_required_absent(ctx: Ctx) -> None:
    sp = make_synthetic_prefix(ctx.home)
    bundle = make_bundle(profile_id=sp.profile["id"])
    bdir = bundle.materialize_dir(ctx.home / "bundle")
    ch_file = ctx.home / "Ch.lean"
    ch_file.write_text("theorem Caller.thm : True := True.intro\n", encoding="utf-8")
    exp_file = ctx.home / "sol.exp"
    exp_file.write_bytes(bundle.exports[0])
    key_f = write_key_file(ctx.home / "key", TEST_KEY)

    fvapi, _ = stage_bin(ctx.home, ctx.fvapi, synthetic_helper={"mode": "ok"})

    # lookup + fetch need URL + key
    _assert_usage(run_cli(fvapi, ["--json", "lookup", "--spec", "demo.spec"], make_clean_env(ctx.home, key_file=key_f)), name_hint="lookup no url")
    _assert_usage(run_cli(fvapi, ["--json", "lookup", "--spec", "demo.spec"], make_clean_env(ctx.home, url="http://127.0.0.1:1")), name_hint="lookup no key")
    _assert_usage(run_cli(fvapi, ["--json", "fetch", "demo.entry", "-o", str(ctx.home / "o1")], make_clean_env(ctx.home, key_file=key_f)), name_hint="fetch no url")
    _assert_usage(run_cli(fvapi, ["--json", "fetch", "demo.entry", "-o", str(ctx.home / "o2")], make_clean_env(ctx.home, url="http://127.0.0.1:1")), name_hint="fetch no key")

    # verify --export needs neither URL nor key
    env_no_net = make_clean_env(ctx.home, profile_file=sp.profile_path, sysroot=sp.prefix)
    res_exp = run_cli(fvapi, ["--json", "verify", str(bdir), "--challenge", str(ch_file), "--export", str(exp_file)], env_no_net)
    same(res_exp.rc, 0, f"verify --export without URL/key failed: {res_exp.stdout} {res_exp.stderr}")

    # verify without --export and uncached piece -> needs URL + key -> usage (2)
    res_uncached = run_cli(fvapi, ["--json", "verify", str(bdir), "--challenge", str(ch_file)], env_no_net)
    _assert_usage(res_uncached, name_hint="verify uncached without URL/key")

    # Pre-populate cache with the export's pieces -> verify succeeds WITHOUT URL or key!
    check(len(bundle.pieces) >= 1, "bundle must have at least one piece")
    cache = ctx.home / "xdg-cache" / "fvapi"
    for psha, pbytes in bundle.pieces.items():
        p = cache / "objects" / psha[:2] / psha[2:]
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_bytes(pbytes)
        p.chmod(0o600)
    res_cached = run_cli(fvapi, ["--json", "verify", str(bdir), "--challenge", str(ch_file)], env_no_net)
    same(res_cached.rc, 0, f"verify cached without URL/key failed: {res_cached.stdout} {res_cached.stderr}")
    obj = res_cached.json_obj()
    same(obj["verdict"], "pass")
    same(obj["export"]["from"], "bundle")


def _case_sysroot_release_and_cache_uncreatable(ctx: Ctx) -> None:
    """A1/A2 v2.4: fvapi-digest --release fallback, lean --print-prefix fallback, uncreatable FVAPI_CACHE, A2 checks all settings."""
    sp = make_synthetic_prefix(ctx.home / "sp")
    bundle = make_bundle(profile_id=sp.profile["id"])
    sp.set_kernels(solution_sha256=bundle.manifest["exports"][0]["sha256"])
    bdir = bundle.materialize_dir(ctx.home / "bundle")
    ch_file = ctx.home / "Ch.lean"
    ch_file.write_text("theorem Caller.thm : True := True.intro\n", encoding="utf-8")
    exp_file = ctx.home / "sol.exp"
    exp_file.write_bytes(bundle.exports[0])
    key_f = write_key_file(ctx.home / "key", TEST_KEY)

    # Wrong lean on PATH (prints bogus prefix) to prove --release takes precedence when FVAPI_LEAN_SYSROOT is unset
    wrong_bin = ctx.home / "wrong-lean-bin"
    wrong_bin.mkdir()
    wrong_lean = wrong_bin / "lean"
    wrong_lean.write_text("#!/usr/bin/env -S python3 -I -B\nprint('/nonexistent-lean-prefix')\n", encoding="utf-8")
    wrong_lean.chmod(0o755)

    # 1. No FVAPI_LEAN_SYSROOT -> helper --release points to sp.prefix -> verify PASSES!
    fvapi1, _ = stage_bin(ctx.home / "s1", ctx.fvapi, synthetic_helper={"mode": "ok", "release": str(sp.prefix)})
    env1 = make_clean_env(ctx.home / "e1", path_prefix=[wrong_bin], profile_file=sp.profile_path)
    res1 = run_cli(fvapi1, ["--json", "verify", str(bdir), "--challenge", str(ch_file), "--export", str(exp_file)], env1)
    same(res1.rc, 0, f"fvapi-digest --release fallback failed: {res1.stdout} {res1.stderr}")

    # 2. No FVAPI_LEAN_SYSROOT, --release returns nonexistent path -> falls back to `lean --print-prefix` on PATH!
    fvapi2, _ = stage_bin(ctx.home / "s2", ctx.fvapi, synthetic_helper={"mode": "ok", "release": str(ctx.home / "gone-sysroot")})
    env2 = make_clean_env(ctx.home / "e2", path_prefix=[sp.prefix / "bin"], profile_file=sp.profile_path)
    res2 = run_cli(fvapi2, ["--json", "verify", str(bdir), "--challenge", str(ch_file), "--export", str(exp_file)], env2)
    same(res2.rc, 0, f"lean --print-prefix fallback failed: {res2.stdout} {res2.stderr}")

    # 3. FVAPI_CACHE that cannot be created (parent is a regular file, or parent is read-only 0500) -> usage (2) before asking!
    ro_parent = ctx.home / "ro-parent"
    ro_parent.mkdir(mode=0o700)
    ro_parent.chmod(0o500)
    try:
        with MockService(expected_key=TEST_KEY, bundles=[bundle]) as srv:
            for bad_cache in (ch_file / "sub-cache", ro_parent / "cannot-make"):
                env_c = make_clean_env(ctx.home / "ec", url=srv.url, key_file=key_f, cache_dir=bad_cache)
                _assert_usage(run_cli(fvapi1, ["--json", "lookup", "--spec", "demo.spec"], env_c), name_hint=f"uncreatable cache {bad_cache}")
            # 4. A2 v2.4: every command looks at every setting that is there (bad FVAPI_JOBS fails lookup too!)
            env_jobs = make_clean_env(ctx.home / "ej", url=srv.url, key_file=key_f, jobs="99")
            _assert_usage(run_cli(fvapi1, ["--json", "lookup", "--spec", "demo.spec"], env_jobs), name_hint="lookup checks FVAPI_JOBS")
            same(len(srv.snapshot_requests()), 0, "A1/A2 usage errors must not hit server")
    finally:
        ro_parent.chmod(0o700)


def _case_cache_dir_ownership_and_contents(ctx: Ctx) -> None:
    """A1/A2 v2.8: FVAPI_CACHE must be owned by caller and hold only `objects` and `run`; violations -> usage (2), nothing asked, nothing changed."""
    sp = make_synthetic_prefix(ctx.home / "sp")
    bundle = make_bundle(profile_id=sp.profile["id"])
    bdir = bundle.materialize_dir(ctx.home / "bundle")
    ch_file = ctx.home / "Ch.lean"
    ch_file.write_text("theorem Caller.thm : True := True.intro\n", encoding="utf-8")
    exp_file = ctx.home / "sol.exp"
    exp_file.write_bytes(bundle.exports[0])
    key_f = write_key_file(ctx.home / "key", TEST_KEY)
    fvapi, _ = stage_bin(ctx.home, ctx.fvapi, synthetic_helper={"mode": "ok"})

    with MockService(expected_key=TEST_KEY, bundles=[bundle]) as srv:
        # 1. Valid existing cache directories: empty, objects-only, run-only, objects+run
        for label, subdirs in (
            ("empty", []),
            ("objects-only", ["objects"]),
            ("run-only", ["run"]),
            ("both", ["objects", "run"]),
        ):
            cdir = ctx.home / f"ok-{label}"
            cdir.mkdir(mode=0o700)
            for sd in subdirs:
                (cdir / sd).mkdir(mode=0o700)
            env = make_clean_env(ctx.home / f"e-ok-{label}", url=srv.url, key_file=key_f, cache_dir=cdir)
            res = run_cli(fvapi, ["--json", "lookup", "--spec", "demo.spec"], env)
            same(res.rc, 0, f"valid cache ({label}) failed: {res.stdout} {res.stderr}")

        # 1b. A1 v2.9: FVAPI_CACHE itself may lie behind a symlink (directly or via symlinked parent)
        real_cache = ctx.home / "real-linked-cache"
        real_cache.mkdir(mode=0o755)
        real_cache.chmod(0o755)
        link_cache = ctx.home / "link-to-cache"
        link_cache.symlink_to(real_cache)
        env_lc = make_clean_env(ctx.home / "e-link-cache", url=srv.url, key_file=key_f, cache_dir=link_cache)
        res_lc = run_cli(fvapi, ["--json", "lookup", "--spec", "demo.spec"], env_lc)
        same(res_lc.rc, 0, f"symlinked FVAPI_CACHE must succeed (A1 v2.9): {res_lc.stdout} {res_lc.stderr}")
        same(stat.S_IMODE(real_cache.stat().st_mode), 0o700, "target of symlinked cache not tightened to 0700")
        check((real_cache / "objects").is_dir() and (real_cache / "run").is_dir(), "objects/run not created inside symlinked cache target")

        real_parent = ctx.home / "real-parent-dir"
        real_parent.mkdir(mode=0o700)
        link_parent = ctx.home / "link-parent-dir"
        link_parent.symlink_to(real_parent)
        env_lp = make_clean_env(ctx.home / "e-link-parent", url=srv.url, key_file=key_f, cache_dir=link_parent / "fvapi")
        res_lp = run_cli(fvapi, ["--json", "lookup", "--spec", "demo.spec"], env_lp)
        same(res_lp.rc, 0, f"FVAPI_CACHE below symlinked parent must succeed (A1 v2.9): {res_lp.stdout} {res_lp.stderr}")

        srv.clear_requests()

        # 2. Invalid cache directories holding extra entries or non-directory/symlink objects/run -> usage (2), nothing asked, NOTHING CHANGED!
        def _make_polluted(name: str, setup_fn: Callable[[Path], Any]) -> tuple[Path, list[str]]:
            d = ctx.home / f"bad-{name}"
            d.mkdir(mode=0o755)
            d.chmod(0o755)
            setup_fn(d)
            d.chmod(0o755)
            return d, sorted(p.name for p in d.iterdir())

        ext_dir = ctx.home / "ext-target"
        ext_dir.mkdir(mode=0o700)
        polluted_cases: list[tuple[str, Callable[[Path], Any]]] = [
            ("stray-file", lambda d: (d / "stray.txt").write_bytes(b"keep-me")),
            ("stray-dir", lambda d: (d / "other").mkdir(mode=0o755)),
            ("stray-dotfile", lambda d: (d / ".keep").write_bytes(b"dot")),
            ("objects-and-stray", lambda d: ((d / "objects").mkdir(mode=0o700), (d / "README").write_bytes(b"x"))),
            ("objects-is-file", lambda d: (d / "objects").write_bytes(b"not-a-dir")),
            ("run-is-file", lambda d: (d / "run").write_bytes(b"not-a-dir")),
            ("objects-is-symlink", lambda d: (d / "objects").symlink_to(ext_dir)),
            ("run-is-symlink", lambda d: (d / "run").symlink_to(ext_dir)),
        ]
        for label, setup_fn in polluted_cases:
            cdir, before_names = _make_polluted(label, setup_fn)
            env = make_clean_env(ctx.home / f"e-bad-{label}", url=srv.url, key_file=key_f, cache_dir=cdir)
            _assert_usage(run_cli(fvapi, ["--json", "lookup", "--spec", "demo.spec"], env), name_hint=f"polluted cache {label}")
            same(sorted(p.name for p in cdir.iterdir()), before_names, f"polluted cache {label} entries modified!")
            same(stat.S_IMODE(cdir.lstat().st_mode), 0o755, f"polluted cache {label} mode modified!")
            if label == "stray-file":
                same((cdir / "stray.txt").read_bytes(), b"keep-me", "stray file bytes modified!")
                # Also verify `verify --export` refuses polluted cache before doing anything (A2)
                env_v = make_clean_env(ctx.home / "e-bad-verify", profile_file=sp.profile_path, sysroot=sp.prefix, cache_dir=cdir)
                _assert_usage(
                    run_cli(fvapi, ["--json", "verify", str(bdir), "--challenge", str(ch_file), "--export", str(exp_file)], env_v),
                    name_hint="verify --export polluted cache",
                )
                same(sorted(p.name for p in cdir.iterdir()), before_names, "verify modified polluted cache!")
                same(stat.S_IMODE(cdir.lstat().st_mode), 0o755, "verify modified polluted cache mode!")

        # 2b. Symlink at FVAPI_CACHE pointing to a polluted dir or dangling target -> usage (2), nothing changed
        stray_tgt = ctx.home / "stray-link-tgt"
        stray_tgt.mkdir(mode=0o755)
        (stray_tgt / "stray.txt").write_bytes(b"untouched")
        stray_tgt.chmod(0o755)
        link_stray = ctx.home / "link-to-stray"
        link_stray.symlink_to(stray_tgt)
        _assert_usage(
            run_cli(fvapi, ["--json", "lookup", "--spec", "demo.spec"], make_clean_env(ctx.home / "e-ls", url=srv.url, key_file=key_f, cache_dir=link_stray)),
            name_hint="symlink to polluted cache",
        )
        same(sorted(p.name for p in stray_tgt.iterdir()), ["stray.txt"])
        same(stat.S_IMODE(stray_tgt.lstat().st_mode), 0o755)

        dangling_link = ctx.home / "dangling-cache"
        dangling_link.symlink_to(ctx.home / "no-such-target")
        _assert_usage(
            run_cli(fvapi, ["--json", "lookup", "--spec", "demo.spec"], make_clean_env(ctx.home / "e-dl", url=srv.url, key_file=key_f, cache_dir=dangling_link)),
            name_hint="dangling symlink cache",
        )

        # 3. Directory owned by another user -> usage (2), nothing asked
        my_uid = os.getuid()
        if my_uid != 0:
            foreign_empty: Path | None = None
            for cand in ("/var/empty", "/media", "/mnt", "/usr/local/games", "/srv", "/opt"):
                cp = Path(cand)
                if cp.is_dir():
                    try:
                        if cp.stat().st_uid != my_uid and not any(cp.iterdir()):
                            foreign_empty = cp
                            break
                    except OSError:
                        continue
            check(foreign_empty is not None, "no empty foreign-owned directory found on host for A1 other-user check")
            assert foreign_empty is not None
            env_fe = make_clean_env(ctx.home / "e-fe", url=srv.url, key_file=key_f, cache_dir=foreign_empty)
            _assert_usage(run_cli(fvapi, ["--json", "lookup", "--spec", "demo.spec"], env_fe), name_hint=f"foreign empty dir {foreign_empty}")

            # Writable foreign-owned directory (/tmp) -> usage (2)
            tmp_p = Path("/tmp")
            check(tmp_p.is_dir() and tmp_p.stat().st_uid != my_uid, "/tmp expected to be owned by another user")
            env_tmp = make_clean_env(ctx.home / "e-tmp", url=srv.url, key_file=key_f, cache_dir=tmp_p)
            _assert_usage(run_cli(fvapi, ["--json", "lookup", "--spec", "demo.spec"], env_tmp), name_hint="foreign writable /tmp")

        same(len(srv.snapshot_requests()), 0, "invalid FVAPI_CACHE caused HTTP requests!")


def cases() -> list[Case]:
    return [
        Case("a1.url-bounds", "A1/A2", "URL origin grammar, loopback-only http, ports, trailing slash, nearest invalid neighbours", _case_url_bounds),
        Case("a1.config-precedence", "A1", "Env > XDG_CONFIG_HOME > HOME/.config precedence and empty env fallback", _case_config_precedence),
        Case("a1.key-file-rules", "A1/A2", "Key format 83/84 bytes, invalid/unreadable key files refused without leaking bytes", _case_key_file_rules),
        Case("a1.settings-bounds", "A1/A2", "FVAPI_JOBS 1..16, CA, sysroot, cache, caller profile schema 2 and --profile precedence", _case_other_settings_bounds),
        Case("a1.sysroot-release-and-cache", "A1/A2", "fvapi-digest --release and lean --print-prefix sysroot fallback, uncreatable FVAPI_CACHE -> usage, A2 checks all settings", _case_sysroot_release_and_cache_uncreatable),
        Case("a1.cache-dir-rules", "A1/A2", "FVAPI_CACHE rejects foreign-owned dir or any entry outside objects+run without modifying it or hitting server", _case_cache_dir_ownership_and_contents),
        Case("a2.required-absent", "A2", "URL+key required for lookup/fetch and uncached verify, optional for cached verify and --export", _case_required_absent),
    ]
