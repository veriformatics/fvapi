"""Named contract test cases for U9 Section E (lookup and fetch)."""
from __future__ import annotations

import json

from TestsU9.cases_a import Case, Ctx, check, same
from TestsU9.server import JsonResp, MockService, Resp, make_bundle, miss_body
from TestsU9.tools import (
    TEST_KEY,
    make_clean_env,
    make_synthetic_prefix,
    run_cli,
    stage_bin,
    write_key_file,
)


def _case_e1_lookup_hit_miss_and_bad_bundle(ctx: Ctx) -> None:
    fvapi, _ = stage_bin(ctx.home, ctx.fvapi, ctx.helper)
    key_f = write_key_file(ctx.home / "key", TEST_KEY)
    b1 = make_bundle(
        entry_id="demo.one",
        revision=3,
        title="Entry One",
        claim="Proves property one",
        licence_spdx="Apache-2.0",
        terms="provisional: internal evaluation only",
        subject_sha256="b" * 64,
        statement_digest="sd1:" + "a" * 64,
        target_spec="demo.spec",
    )
    b_other = make_bundle(
        entry_id="other.entry",
        revision=1,
        title="Other Entry",
        statement_digest="sd1:" + "a" * 64,
        target_spec="demo.spec",
    )

    # 1. Lookup hit with all 3 keys -> verifies POST body, downloads archive, merges manifest fields
    with MockService(expected_key=TEST_KEY, bundles=[b1]) as srv:
        cache = ctx.home / "cache1"
        env = make_clean_env(ctx.home, url=srv.url, key_file=key_f, cache_dir=cache)
        res = run_cli(
            fvapi,
            ["--json", "lookup", "--spec", "demo.spec", "--sha256", "b" * 64, "--digest", "sd1:" + "a" * 64],
            env,
        )
        same(res.rc, 0, f"lookup hit failed: {res.stdout} {res.stderr}")
        obj = res.json_obj()
        same(obj["outcome"], "hit")
        same(obj["entry"], "demo.one")
        same(obj["revision"], 3)
        same(obj["title"], "Entry One")
        same(obj["claim"], "Proves property one")
        same(obj["terms"], "provisional: internal evaluation only")
        same(obj["licence_spdx"], "Apache-2.0")
        same(obj["bundle"]["sha256"], b1.archive_sha256)
        check(obj["bundle"]["local_path"].endswith(f"/{b1.archive_sha256[:2]}/{b1.archive_sha256[2:]}"), f"bad local_path: {obj['bundle']}")
        reqs = srv.snapshot_requests()
        same(len(reqs), 2)
        same(reqs[0].method, "POST")
        same(reqs[0].path, "/v1/lookup")
        same(
            json.loads(reqs[0].body.decode("utf-8")),
            {"artifact_sha256": "b" * 64, "spec_id": "demo.spec", "statement_digest": "sd1:" + "a" * 64},
        )

    # 2. Lookup miss -> exit 3, no archive fetched!
    with MockService(
        expected_key=TEST_KEY,
        route_handlers={
            ("POST", "/v1/lookup"): lambda _r, _i: JsonResp(
                404,
                miss_body([("spec_id", "missing.spec", [])], row_id="row-miss-1", row_state="queued"),
            ),
        },
    ) as srv:
        env = make_clean_env(ctx.home / "miss", url=srv.url, key_file=key_f)
        res = run_cli(fvapi, ["--json", "lookup", "--spec", "missing.spec"], env)
        same(res.rc, 3, f"lookup miss exit: {res.stdout}")
        obj = res.json_obj()
        same(obj["error"], "miss")
        same(obj["row"]["id"], "row-miss-1")
        same(len(srv.snapshot_requests()), 1, "miss must not fetch any archive")

    # 3. Hit whose archive is 404, spoiled bytes, or another entry's bundle -> verdict fail, bundle_mismatch (1), nothing cached!
    for label, archive_action, hit_override in (
        ("arch-404", JsonResp(404, {"detail": "gone", "error": "unknown_bundle"}), b1.hit_body()),
        ("arch-spoiled", Resp(200, b"X" + b1.archive_bytes[1:], content_type="application/octet-stream"), b1.hit_body()),
        ("other-entry", Resp(200, b_other.archive_bytes, content_type="application/octet-stream"), {**b1.hit_body(), "bundle": b_other.bundle_ref()}),
    ):
        bsha = hit_override["bundle"]["sha256"]
        with MockService(
            expected_key=TEST_KEY,
            route_handlers={
                ("POST", "/v1/lookup"): lambda _r, _i, hb=hit_override: JsonResp(200, hb),
                ("GET", f"/v1/bundles/{bsha}"): lambda _r, _i, act=archive_action: act,
            },
        ) as srv:
            cdir = ctx.home / f"bad-{label}"
            env = make_clean_env(ctx.home / f"env-{label}", url=srv.url, key_file=key_f, cache_dir=cdir)
            res = run_cli(fvapi, ["--json", "lookup", "--spec", "demo.spec"], env)
            same(res.rc, 1, f"{label} exit: {res.stdout}")
            obj = res.json_obj()
            same(obj["verdict"], "fail")
            check("bundle_mismatch" in obj["causes"], f"{label} causes: {obj}")
            check(not (cdir / "objects" / bsha[:2] / bsha[2:]).exists(), f"{label} kept bad archive in cache!")

    # 4. Usage errors: --challenge + --digest together; --theorem/--axioms/--profile without --challenge; no keys
    env_u = make_clean_env(ctx.home, url="http://127.0.0.1:1", key_file=key_f)
    for bad_args in (
        ["--json", "lookup"],
        ["--json", "lookup", "--challenge", "a.lean", "--digest", "sd1:" + "a" * 64],
        ["--json", "lookup", "--spec", "demo.spec", "--theorem", "T"],
        ["--json", "lookup", "--spec", "demo.spec", "--axioms", "propext"],
        ["--json", "lookup", "--spec", "demo.spec", "--profile", "p.json"],
    ):
        r = run_cli(fvapi, bad_args, env_u)
        same(r.rc, 2, f"{bad_args} exit: {r.stdout}")
        same(r.json_obj()["error"], "usage")


def _case_e1_lookup_with_challenge(ctx: Ctx) -> None:
    sp = make_synthetic_prefix(ctx.home)
    bundle = make_bundle(profile_id=sp.profile["id"], statement_digest="sd1:" + "c" * 64)
    sp.set_kernels(solution_sha256=bundle.manifest["exports"][0]["sha256"])
    ch_file = ctx.home / "Ch.lean"
    ch_file.write_text("theorem Caller.thm : True := True.intro\n", encoding="utf-8")
    key_f = write_key_file(ctx.home / "key", TEST_KEY)
    fvapi, helper = stage_bin(ctx.home, ctx.fvapi, synthetic_helper={"mode": "ok", "digest": "sd1:" + "c" * 64})
    assert helper is not None

    # 1. Hit + pass -> exit 0, FILE elaborated ONCE (helper started once!), verification embedded
    with MockService(expected_key=TEST_KEY, bundles=[bundle]) as srv:
        env = make_clean_env(ctx.home / "lc1", url=srv.url, key_file=key_f, profile_file=sp.profile_path, sysroot=sp.prefix)
        res = run_cli(fvapi, ["--json", "lookup", "--challenge", str(ch_file)], env)
        same(res.rc, 0, f"lookup --challenge pass failed: {res.stdout} {res.stderr}")
        obj = res.json_obj()
        same(obj["outcome"], "hit")
        same(obj["verification"]["verdict"], "pass")
        check("receipt" in obj["verification"])
        starts = [r for r in helper.records() if r.get("stage") == "start"]
        same(len(starts), 1, f"FILE must be elaborated exactly once, got {len(starts)} starts")
        lu_req = next(r for r in srv.snapshot_requests() if r.path == "/v1/lookup")
        same(json.loads(lu_req.body.decode("utf-8")), {"statement_digest": "sd1:" + "c" * 64})

    # 2. Hit + verification fail (kernel reject) -> exit 1, verification.verdict == fail
    sp.set_kernels(kernels={"con-ron": {"mode": "reject"}})
    with MockService(expected_key=TEST_KEY, bundles=[bundle]) as srv:
        env = make_clean_env(ctx.home / "lc2", url=srv.url, key_file=key_f, profile_file=sp.profile_path, sysroot=sp.prefix)
        res = run_cli(fvapi, ["--json", "lookup", "--challenge", str(ch_file)], env)
        same(res.rc, 1, f"lookup --challenge fail exit: {res.stdout}")
        obj = res.json_obj()
        same(obj["outcome"], "hit")
        same(obj["verification"]["verdict"], "fail")
        check("kernel_rejected" in obj["verification"]["causes"])
        check("receipt" not in obj["verification"])

    # 3. Miss with --challenge -> helper closed cleanly, exit 3
    with MockService(
        expected_key=TEST_KEY,
        route_handlers={("POST", "/v1/lookup"): lambda _r, _i: JsonResp(404, miss_body([("statement_digest", "sd1:" + "c" * 64, [])]))},
    ) as srv:
        env = make_clean_env(ctx.home / "lc3", url=srv.url, key_file=key_f, profile_file=sp.profile_path, sysroot=sp.prefix)
        res = run_cli(fvapi, ["--json", "lookup", "--challenge", str(ch_file)], env)
        same(res.rc, 3)
        same(res.json_obj()["error"], "miss")

    # 4. F1/D3 v2.4: name_taken behind a hit of lookup --challenge -> exit 2, error=malformed, cause=name_taken, no verdict!
    helper.configure(mode="step3_fail", digest="sd1:" + "c" * 64, step3_cause="name_taken", step3_detail="rename theorem")
    with MockService(expected_key=TEST_KEY, bundles=[bundle]) as srv:
        env = make_clean_env(ctx.home / "lc4", url=srv.url, key_file=key_f, profile_file=sp.profile_path, sysroot=sp.prefix)
        res = run_cli(fvapi, ["--json", "lookup", "--challenge", str(ch_file)], env)
        same(res.rc, 2, f"lookup --challenge name_taken exit: {res.stdout}")
        obj = res.json_obj()
        same(obj.get("error"), "malformed")
        same(obj.get("cause"), "name_taken")
        check("verdict" not in obj and "verification" not in obj, f"name_taken must end without verdict: {obj}")


def _case_e2_fetch_id_revision_sha_and_agrees(ctx: Ctx) -> None:
    fvapi, _ = stage_bin(ctx.home, ctx.fvapi, ctx.helper)
    key_f = write_key_file(ctx.home / "key", TEST_KEY)
    b1 = make_bundle(entry_id="demo.pkg", revision=1, title="Rev 1", extra_files=[("A.lean", b"-- r1\n")])
    b2 = make_bundle(entry_id="demo.pkg", revision=2, title="Rev 2", extra_files=[("A.lean", b"-- r2\n")])

    with MockService(expected_key=TEST_KEY, bundles=[b1, b2]) as srv:
        env = make_clean_env(ctx.home, url=srv.url, key_file=key_f)

        # 1. fetch ID (no --revision) -> newest (rev 2)
        d_new = ctx.home / "out-new"
        res_new = run_cli(fvapi, ["--json", "fetch", "demo.pkg", "-o", str(d_new)], env)
        same(res_new.rc, 0, f"fetch newest failed: {res_new.stdout} {res_new.stderr}")
        obj_new = res_new.json_obj()
        same(obj_new["entry"], "demo.pkg")
        same(obj_new["revision"], 2)
        same(obj_new["title"], "Rev 2")
        same(obj_new["bundle"]["sha256"], b2.archive_sha256)
        same(obj_new["directory"], str(d_new))
        same((d_new / "A.lean").read_bytes(), b"-- r2\n")

        # 2. fetch ID --revision 1 -> exact revision 1
        d_r1 = ctx.home / "out-r1"
        res_r1 = run_cli(fvapi, ["--json", "fetch", "demo.pkg", "--revision", "1", "-o", str(d_r1)], env)
        same(res_r1.rc, 0, f"fetch rev 1 failed: {res_r1.stdout}")
        same(res_r1.json_obj()["revision"], 1)
        same((d_r1 / "A.lean").read_bytes(), b"-- r1\n")
        check(any(r.path == "/v1/entries/demo.pkg" and r.query == "revision=1" for r in srv.snapshot_requests()))

        # 3. fetch SHA (64 lowercase hex) -> NO /v1/entries/ call, direct /v1/bundles/SHA
        srv.clear_requests()
        d_sha = ctx.home / "out-sha"
        env_sha = make_clean_env(ctx.home / "sha-cache", url=srv.url, key_file=key_f)
        res_sha = run_cli(fvapi, ["--json", "fetch", b1.archive_sha256, "-o", str(d_sha)], env_sha)
        same(res_sha.rc, 0, f"fetch SHA failed: {res_sha.stdout}")
        same(res_sha.json_obj()["revision"], 1)
        same([r.path for r in srv.snapshot_requests()], [f"/v1/bundles/{b1.archive_sha256}"])

        # 4. Usage errors before asking: SHA + --revision, leading-zero/zero revision (A1 v2.3), existing output DIR, unknown entry (404 -> exit 5)
        srv.clear_requests()
        for bad_rev in ("0", "01", "-1", "abc"):
            r_br = run_cli(fvapi, ["--json", "fetch", "demo.pkg", "--revision", bad_rev, "-o", str(ctx.home / f"o-br-{bad_rev}")], env)
            same(r_br.rc, 2, f"fetch --revision {bad_rev!r} exit")
            same(r_br.json_obj()["error"], "usage")
        r_sr = run_cli(fvapi, ["--json", "fetch", b1.archive_sha256, "--revision", "1", "-o", str(ctx.home / "o-sr")], env)
        same(r_sr.rc, 2)
        same(r_sr.json_obj()["error"], "usage")
        r_ex = run_cli(fvapi, ["--json", "fetch", "demo.pkg", "-o", str(d_new)], env)
        same(r_ex.rc, 2)
        same(r_ex.json_obj()["error"], "usage")
        same(len(srv.snapshot_requests()), 0, "fetch usage errors must not hit server")

        r_unk = run_cli(fvapi, ["--json", "fetch", "no.such.entry", "-o", str(ctx.home / "o-unk")], env)
        same(r_unk.rc, 5)
        same(r_unk.json_obj()["error"], "unknown_entry")

    # 5. Entry disagrees with manifest (title altered on server) -> exit 1 bundle_mismatch, DIR NOT created, archive deleted from cache (C1 v2.4)!
    bad_entry_resp = b1.entry_body()
    bad_entry_resp["title"] = "Tampered Server Title"
    with MockService(
        expected_key=TEST_KEY,
        bundles=[b1],
        route_handlers={("GET", "/v1/entries/demo.pkg"): lambda _r, _i: JsonResp(200, bad_entry_resp)},
    ) as srv:
        d_bad = ctx.home / "out-bad-agree"
        bad_cache = ctx.home / "bad-ag-cache"
        env_b = make_clean_env(ctx.home / "bad-ag", url=srv.url, key_file=key_f, cache_dir=bad_cache)
        res_b = run_cli(fvapi, ["--json", "fetch", "demo.pkg", "-o", str(d_bad)], env_b)
        same(res_b.rc, 1, f"entryAgrees mismatch exit: {res_b.stdout}")
        same(res_b.json_obj()["verdict"], "fail")
        check("bundle_mismatch" in res_b.json_obj()["causes"])
        check(not d_bad.exists(), "output DIR must not exist on bundle_mismatch")
        check(not (bad_cache / "objects" / b1.archive_sha256[:2] / b1.archive_sha256[2:]).exists(), "mismatched archive must be deleted from cache")

    # 6. fetch WRONG_SHA where server returns a VALID bundle with a DIFFERENT sha256 -> bundle_mismatch (1), DIR NOT created!
    wrong_sha = "f" * 64 if b1.archive_sha256 != "f" * 64 else "e" * 64
    with MockService(
        expected_key=TEST_KEY,
        route_handlers={("GET", f"/v1/bundles/{wrong_sha}"): lambda _r, _i: Resp(200, b1.archive_bytes, content_type="application/octet-stream")},
    ) as srv:
        d_ws = ctx.home / "out-wrong-sha"
        env_ws = make_clean_env(ctx.home / "wrong-sha", url=srv.url, key_file=key_f)
        res_ws = run_cli(fvapi, ["--json", "fetch", wrong_sha, "-o", str(d_ws)], env_ws)
        same(res_ws.rc, 1, f"fetch wrong sha exit: {res_ws.stdout}")
        same(res_ws.json_obj()["verdict"], "fail")
        check("bundle_mismatch" in res_ws.json_obj()["causes"])
        check(not d_ws.exists(), "output DIR must not exist when archive sha256 != requested SHA")

    # 7. E2 v2.4: fetch unknown archive SHA (404 unknown_bundle) -> exit 5, error=unknown_bundle, DIR NOT created!
    unk_sha = "9" * 64
    with MockService(expected_key=TEST_KEY, bundles=[b1]) as srv:
        d_unk = ctx.home / "out-unk-sha"
        env_u = make_clean_env(ctx.home / "unk-sha", url=srv.url, key_file=key_f)
        res_u = run_cli(fvapi, ["--json", "fetch", unk_sha, "-o", str(d_unk)], env_u)
        same(res_u.rc, 5, f"fetch unknown archive SHA exit: {res_u.stdout}")
        same(res_u.json_obj()["error"], "unknown_bundle")
        check(not d_unk.exists(), "output DIR must not exist on unknown_bundle")


def _case_e1_lookup_asked_keys(ctx: Ctx) -> None:
    """E1 v2.6: a hit counts iff the bundle manifest has every asked key; mismatch -> bundle_mismatch + uncached."""
    fvapi, _ = stage_bin(ctx.home, ctx.fvapi, ctx.helper)
    key_f = write_key_file(ctx.home / "key", TEST_KEY)

    d_a = "sd1:" + "1" * 64
    d_b = "sd1:" + "2" * 64
    h_a = "a" * 64
    h_b = "b" * 64

    b_spec_b = make_bundle(entry_id="e.specb", revision=1, target_spec="spec.b", statement_digest=d_a, subject_sha256=h_a)
    b_sha_b = make_bundle(entry_id="e.shab", revision=1, target_spec="spec.a", statement_digest=d_a, subject_sha256=h_b)
    b_no_sha = make_bundle(entry_id="e.nosha", revision=1, target_spec="spec.a", statement_digest=d_a, subject_sha256=None)
    b_dig_b = make_bundle(entry_id="e.digb", revision=1, target_spec="spec.a", statement_digest=d_b, subject_sha256=h_a)

    # 1. Single-key and two-key mismatches: consistent hit + bundle on server, but manifest lacks an asked key -> fail + bundle_mismatch + uncached!
    mismatch_cases = [
        ("spec-mismatch", ["--spec", "spec.a"], b_spec_b, False),
        ("spec-mismatch-precached", ["--spec", "spec.a"], b_spec_b, True),
        ("sha-other", ["--sha256", h_a], b_sha_b, False),
        ("sha-none", ["--sha256", h_a], b_no_sha, False),
        ("digest-other", ["--digest", d_a], b_dig_b, False),
        ("two-spec-ok-dig-bad", ["--spec", "spec.a", "--digest", d_a], b_dig_b, False),
        ("two-dig-ok-spec-bad", ["--spec", "spec.a", "--digest", d_a], b_spec_b, False),
        ("two-spec-ok-sha-bad", ["--spec", "spec.a", "--sha256", h_a], b_sha_b, False),
        ("two-spec-ok-sha-none", ["--spec", "spec.a", "--sha256", h_a], b_no_sha, False),
        ("two-sha-ok-spec-bad", ["--spec", "spec.a", "--sha256", h_a], b_spec_b, False),
    ]
    for label, key_args, bad_bundle, precache in mismatch_cases:
        with MockService(
            expected_key=TEST_KEY,
            bundles=[bad_bundle],
            route_handlers={("POST", "/v1/lookup"): lambda _r, _i, bb=bad_bundle: JsonResp(200, bb.hit_body())},
        ) as srv:
            cdir = ctx.home / f"c-{label}"
            obj_p = cdir / "objects" / bad_bundle.archive_sha256[:2] / bad_bundle.archive_sha256[2:]
            if precache:
                obj_p.parent.mkdir(parents=True, exist_ok=True)
                obj_p.write_bytes(bad_bundle.archive_bytes)
                obj_p.chmod(0o600)
            env = make_clean_env(ctx.home / f"e-{label}", url=srv.url, key_file=key_f, cache_dir=cdir)
            res = run_cli(fvapi, ["--json", "lookup", *key_args], env)
            same(res.rc, 1, f"{label}: expected exit 1, got {res.rc}: {res.stdout} {res.stderr}")
            obj = res.json_obj()
            same(obj.get("verdict"), "fail", f"{label}: {obj}")
            check("bundle_mismatch" in obj.get("causes", []), f"{label}: expected bundle_mismatch, got {obj}")
            check(not obj_p.exists(), f"{label}: mismatched archive must leave cache!")

    # 2. Two keys matching TWO DIFFERENT targets of the same entry -> valid HIT (exit 0)!
    b_multi = make_bundle(
        entry_id="e.multi",
        revision=2,
        subject_sha256=h_a,
        targets=[
            {"declaration": "Multi.t1", "module": "Multi", "spec_id": "spec.alpha", "statement_digest": d_b},
            {"declaration": "Multi.t2", "module": "Multi", "spec_id": "spec.beta", "statement_digest": d_a},
        ],
    )
    with MockService(
        expected_key=TEST_KEY,
        bundles=[b_multi],
        route_handlers={("POST", "/v1/lookup"): lambda _r, _i: JsonResp(200, b_multi.hit_body())},
    ) as srv:
        cdir_ok = ctx.home / "c-multi-ok"
        env_ok = make_clean_env(ctx.home / "e-multi-ok", url=srv.url, key_file=key_f, cache_dir=cdir_ok)
        r_two = run_cli(fvapi, ["--json", "lookup", "--spec", "spec.alpha", "--digest", d_a], env_ok)
        same(r_two.rc, 0, f"two keys across two targets must hit: {r_two.stdout} {r_two.stderr}")
        same(r_two.json_obj()["outcome"], "hit")
        same(r_two.json_obj()["entry"], "e.multi")
        check((cdir_ok / "objects" / b_multi.archive_sha256[:2] / b_multi.archive_sha256[2:]).is_file())

        r_three = run_cli(fvapi, ["--json", "lookup", "--spec", "spec.alpha", "--digest", d_a, "--sha256", h_a], env_ok)
        same(r_three.rc, 0, f"three keys across two targets + subject must hit: {r_three.stdout}")
        same(r_three.json_obj()["outcome"], "hit")

    # 3. lookup --challenge FILE where hit's bundle lacks FILE's statement_digest -> bundle_mismatch (1) + uncached
    sp = make_synthetic_prefix(ctx.home / "sp-ch")
    b_ch_wrong = make_bundle(entry_id="e.chwrong", profile_id=sp.profile["id"], target_spec="spec.a", statement_digest=d_b)
    ch_file = ctx.home / "ChWrong.lean"
    ch_file.write_text("theorem Caller.thm : True := True.intro\n", encoding="utf-8")
    fvapi_ch, _ = stage_bin(ctx.home / "ch-bin", ctx.fvapi, synthetic_helper={"mode": "ok", "digest": d_a})
    with MockService(
        expected_key=TEST_KEY,
        bundles=[b_ch_wrong],
        route_handlers={("POST", "/v1/lookup"): lambda _r, _i: JsonResp(200, b_ch_wrong.hit_body())},
    ) as srv:
        cdir_ch = ctx.home / "c-ch-wrong"
        env_ch = make_clean_env(
            ctx.home / "e-ch-wrong",
            url=srv.url,
            key_file=key_f,
            cache_dir=cdir_ch,
            profile_file=sp.profile_path,
            sysroot=sp.prefix,
        )
        r_ch = run_cli(fvapi_ch, ["--json", "lookup", "--challenge", str(ch_file)], env_ch)
        same(r_ch.rc, 1, f"lookup --challenge wrong digest bundle exit: {r_ch.stdout} {r_ch.stderr}")
        obj_ch = r_ch.json_obj()
        same(obj_ch.get("verdict"), "fail")
        check("bundle_mismatch" in obj_ch.get("causes", []), f"expected bundle_mismatch: {obj_ch}")
        check(not (cdir_ch / "objects" / b_ch_wrong.archive_sha256[:2] / b_ch_wrong.archive_sha256[2:]).exists())


def _case_e2_fetch_id_rev_match(ctx: Ctx) -> None:
    """E2 v2.6: GET /v1/entries/ID answering with wrong id or wrong --revision -> bad_response (5), no archive requested, nothing unpacked."""
    fvapi, _ = stage_bin(ctx.home, ctx.fvapi, ctx.helper)
    key_f = write_key_file(ctx.home / "key", TEST_KEY)

    b_a1 = make_bundle(entry_id="demo.a", revision=1, title="A rev 1", extra_files=[("A.lean", b"-- a1\n")])
    b_a2 = make_bundle(entry_id="demo.a", revision=2, title="A rev 2", extra_files=[("A.lean", b"-- a2\n")])
    b_a7 = make_bundle(entry_id="demo.a", revision=7, title="A rev 7", extra_files=[("A.lean", b"-- a7\n")])
    b_other = make_bundle(entry_id="demo.other", revision=1, title="Other rev 1", extra_files=[("O.lean", b"-- o1\n")])

    # 1. Wrong id (without --revision) -> bad_response (5), nothing unpacked, no archive asked for, no retry
    # 2. Wrong id (with --revision 1) -> bad_response (5), nothing unpacked, no archive asked for, no retry
    # 3. Right id, wrong revision (asked --revision 1, server returns rev 2) -> bad_response (5), nothing unpacked, no archive asked for
    # 4. Right id, wrong revision (asked --revision 2, server returns rev 1) -> bad_response (5), nothing unpacked, no archive asked for
    for label, fetch_args, resp_bundle in (
        ("wrong-id-norev", ["demo.a"], b_other),
        ("wrong-id-rev1", ["demo.a", "--revision", "1"], b_other),
        ("wrong-rev-high", ["demo.a", "--revision", "1"], b_a2),
        ("wrong-rev-low", ["demo.a", "--revision", "2"], b_a1),
    ):
        with MockService(
            expected_key=TEST_KEY,
            bundles=[b_a1, b_a2, b_other],
            route_handlers={
                ("GET", "/v1/entries/demo.a"): lambda _r, _i, rb=resp_bundle: JsonResp(200, rb.entry_body()),
            },
        ) as srv:
            dst = ctx.home / f"out-{label}"
            cdir = ctx.home / f"cache-{label}"
            env = make_clean_env(ctx.home / f"env-{label}", url=srv.url, key_file=key_f, cache_dir=cdir)
            res = run_cli(fvapi, ["--json", "fetch", *fetch_args, "-o", str(dst)], env)
            same(res.rc, 5, f"{label}: expected exit 5, got {res.rc}: {res.stdout} {res.stderr}")
            same(res.json_obj().get("error"), "bad_response", f"{label}: {res.stdout}")
            check(not dst.exists(), f"{label}: output DIR must not be created")
            reqs = srv.snapshot_requests()
            same(len(reqs), 1, f"{label}: expected 1 entry request and 0 archive requests, got {[r.path for r in reqs]}")
            same(reqs[0].path, "/v1/entries/demo.a")
            check(not any(r.path.startswith("/v1/bundles/") for r in reqs), f"{label}: archive must not be requested!")

    # 5. Without --revision, ANY revision counts (rev 7 and rev 1 both succeed)
    for label, resp_bundle in (("any-rev-7", b_a7), ("any-rev-1", b_a1)):
        with MockService(
            expected_key=TEST_KEY,
            bundles=[resp_bundle],
            route_handlers={
                ("GET", "/v1/entries/demo.a"): lambda _r, _i, rb=resp_bundle: JsonResp(200, rb.entry_body()),
            },
        ) as srv:
            dst = ctx.home / f"out-{label}"
            env = make_clean_env(ctx.home / f"env-{label}", url=srv.url, key_file=key_f)
            res = run_cli(fvapi, ["--json", "fetch", "demo.a", "-o", str(dst)], env)
            same(res.rc, 0, f"{label}: without --revision any revision must count: {res.stdout} {res.stderr}")
            same(res.json_obj()["entry"], "demo.a")
            same(res.json_obj()["revision"], resp_bundle.manifest["entry"]["revision"])
            check(dst.is_dir())


def cases() -> list[Case]:
    return [
        Case("e1.lookup-hit-miss-bad-bundle", "E1/F1", "Lookup hit with manifest fields, miss (3), bad/404/mismatched archive -> bundle_mismatch (1) uncached, usage errors", _case_e1_lookup_hit_miss_and_bad_bundle),
        Case("e1.lookup-with-challenge", "E1/D2-D9", "Lookup --challenge elaborates FILE once, embeds verification on pass (0) and fail (1), closes helper on miss (3)", _case_e1_lookup_with_challenge),
        Case("e1.lookup-asked-keys", "E1", "Lookup hit manifest must contain every asked key (spec_id, statement_digest across targets, subject.artifact_sha256); mismatch -> bundle_mismatch + uncached", _case_e1_lookup_asked_keys),
        Case("e2.fetch-id-rev-sha-agrees", "E2/D3", "Fetch newest ID, --revision N, direct 64-hex SHA, usage checks before network, unknown_entry (5), entryAgrees mismatch (1)", _case_e2_fetch_id_revision_sha_and_agrees),
        Case("e2.fetch-id-rev-match", "E2", "Fetch GET /v1/entries/ID returning wrong id or wrong --revision -> bad_response (5), no archive requested, nothing unpacked; without --revision any revision counts", _case_e2_fetch_id_rev_match),
    ]
