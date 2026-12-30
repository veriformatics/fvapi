"""Randomized differential tests: FVAPI vs TestsU9/client.py under random settings, answers, and checker ends."""
from __future__ import annotations

import copy
import random
import socket
import threading
from pathlib import Path
from typing import Any

from TestsU9.cases_a import Case, Ctx, check, same
from TestsU9.server import (
    JsonResp,
    MockService,
    RedirectResp,
    Resp,
    Sequence,
    make_bundle,
    miss_body,
)
from TestsU9.tools import (
    KERNELS,
    TEST_KEY,
    make_clean_env,
    make_synthetic_prefix,
    run_cli,
    stage_bin,
    write_key_file,
)

J = dict[str, Any]
REF_CLIENT = Path(__file__).with_name("client.py").resolve()

_LINEAGES: dict[str, str] = {
    "leanchecker": "lean",
    "leanchecker-paranoid": "lean",
    "lean4lean": "lean",
    "nanoda": "nanoda",
    "con-leche": "con",
    "con-ron": "con",
}

_WAY_LOCK = threading.Lock()
MUTATE_EXPORT_WAYS: dict[str, int] = {"6+6": 0, "0+0": 0}


def _expected_6x6_kernel_outcome(kernel_modes: dict[str, J], cmp_canary: str) -> tuple[list[J], list[str], list[str]]:
    """Compute exact normalized (kernels, accepted_by, causes) for a 6+6 mutate_export run from scenario parameters."""
    kernels_out: list[J] = []
    accepted_by: list[str] = []
    causes: set[str] = {"export_failed"}
    if cmp_canary == "accept":
        causes.add("canary_accepted")

    for kname in KERNELS:
        km = kernel_modes[kname]
        mode: str = km["mode"]
        kcan: str = km["canary_mode"]
        row: J = {"lineage": _LINEAGES[kname], "name": kname}
        if mode == "accept":
            row["status"] = "accept"
            accepted_by.append(kname)
        elif mode.startswith("decline:"):
            row["status"] = "decline"
            row["feature"] = mode.split(":", 1)[1]
        elif mode == "decline_blank":
            row["status"] = "decline"
            row["feature"] = "  \t "
            causes.add("unnamed_unsupported")
        elif mode == "reject":
            row["status"] = "reject"
            causes.add("kernel_rejected")
        elif mode == "crash_unmapped":
            row["status"] = "crash"
            causes.add("kernel_crashed")
        else:
            raise ValueError(f"unsupported generated kernel mode: {mode!r}")
        kernels_out.append(row)

        if kcan == "accept":
            causes.add("canary_accepted")
        elif kcan != "reject":
            raise ValueError(f"unsupported generated kernel canary_mode: {kcan!r}")

    has_default = "leanchecker" in accepted_by
    has_indep = any(_LINEAGES[k] != "lean" for k in accepted_by)
    if not (has_default and has_indep):
        causes.add("insufficient_independent_kernels")

    return kernels_out, accepted_by, sorted(causes)


def decide_mutate_export_expected(
    *,
    cmp_recs: list[J],
    kernel_recs: list[J],
    orig_exp_sha: str,
    kernel_modes: dict[str, J],
    cmp_canary: str,
    ref_norm: J,
    cmd_kind: str,
    tag: str,
) -> tuple[str, J]:
    """Steward ruling (consultant-121): decide exact expected normalized record for a D6 `mutate_export` run from traces.

    Only two trace shapes are valid (both with 2 comparator runs: 1 challenge + 1 canary):
    - '6+6': 6 proof runs (each on `orig_exp_sha`) + 6 false-theorem runs -> exact 6+6 record, exit 1.
    - '0+0': 0 proof runs + 0 false-theorem runs -> exit 1, no receipt, `kernels` + `accepted_by` absent,
      `causes` == {export_failed, kernel_missing, insufficient_independent_kernels} (+ canary_accepted iff cmp_canary == 'accept'),
      all non-kernel members equal to `ref_norm`.
    Anything else raises AssertionError.
    """
    cmp_sol = [r for r in cmp_recs if not r["is_canary"]]
    cmp_can = [r for r in cmp_recs if r["is_canary"]]
    same(len(cmp_sol), 1, f"{tag}: expected 1 challenge comparator run in trace (got {len(cmp_sol)})")
    same(len(cmp_can), 1, f"{tag}: expected 1 canary comparator run in trace (got {len(cmp_can)})")
    same(len(cmp_recs), 2, f"{tag}: expected exactly 2 comparator runs in trace")
    same(cmp_sol[0]["solution_sha256"], orig_exp_sha, f"{tag}: comparator did not read original export sha256")

    proof_runs = [r for r in kernel_recs if not r["is_canary"]]
    canary_runs = [r for r in kernel_recs if r["is_canary"]]

    expected = copy.deepcopy(ref_norm)
    exp_v = expected if cmd_kind == "verify" else expected.get("verification")
    check(isinstance(exp_v, dict), f"{tag}: reference missing verify record for D6 mutate_export")
    assert isinstance(exp_v, dict)
    exp_v["verdict"] = "fail"
    exp_v.pop("receipt", None)

    if len(proof_runs) == 0 and len(canary_runs) == 0:
        exp_v.pop("kernels", None)
        exp_v.pop("accepted_by", None)
        causes_0 = {"export_failed", "kernel_missing", "insufficient_independent_kernels"}
        if cmp_canary == "accept":
            causes_0.add("canary_accepted")
        exp_v["causes"] = sorted(causes_0)
        return "0+0", expected

    if len(proof_runs) == len(KERNELS) and len(canary_runs) == len(KERNELS):
        same({r["name"] for r in proof_runs}, set(KERNELS), f"{tag}: proof runs do not cover all 6 kernels once each")
        same({r["name"] for r in canary_runs}, set(KERNELS), f"{tag}: false-theorem runs do not cover all 6 kernels once each")
        for pr in proof_runs:
            same(
                pr["export_sha256"],
                orig_exp_sha,
                f"{tag}: kernel {pr['name']} read changed export bytes ({pr['export_sha256']} != {orig_exp_sha})",
            )
        for cr in canary_runs:
            check(
                cr["export_sha256"] != orig_exp_sha,
                f"{tag}: kernel {cr['name']} canary run unexpectedly read solution export",
            )
        k_rows, acc, causes_6 = _expected_6x6_kernel_outcome(kernel_modes, cmp_canary)
        exp_v["kernels"] = k_rows
        exp_v["accepted_by"] = acc
        exp_v["causes"] = causes_6
        return "6+6", expected

    raise AssertionError(
        f"{tag}: invalid mutate_export kernel trace: {len(proof_runs)} proof runs and {len(canary_runs)} false-theorem runs "
        f"(only 6+6 or 0+0 permitted by steward ruling consultant-121)"
    )


def normalize_record(obj: J, *, is_verify_root: bool = False) -> J:
    """Strip non-deterministic timestamps, temp paths, and free-form diagnostic wording for differential comparison."""
    out = copy.deepcopy(obj)

    def _norm_verify(v: J) -> None:
        if "causes" in v and isinstance(v["causes"], list):
            v["causes"] = sorted(set(v["causes"]))
        if "diagnostics" in v:
            v["diagnostics"] = "<diagnostics>"
        if "kernels" in v and isinstance(v["kernels"], list):
            cleaned_k = []
            for k in v["kernels"]:
                ck: J = {"lineage": k["lineage"], "name": k["name"], "status": k["status"]}
                if "feature" in k:
                    ck["feature"] = k["feature"]
                cleaned_k.append(ck)
            v["kernels"] = cleaned_k
        if "axioms" in v and isinstance(v["axioms"], dict):
            if isinstance(v["axioms"].get("permitted"), list):
                v["axioms"]["permitted"] = sorted(v["axioms"]["permitted"])
        if "statement" in v and isinstance(v["statement"], dict):
            if isinstance(v["statement"].get("package_modules"), list):
                v["statement"]["package_modules"] = sorted(v["statement"]["package_modules"])
        if "receipt" in v and isinstance(v["receipt"], dict):
            rec = v["receipt"]
            rec["at_ms"] = "<ms>"
            rec["build"] = "<build>"
            if isinstance(rec.get("kernels"), list):
                rec["kernels"] = [
                    {k2: kr[k2] for k2 in ("lineage", "name", "status", "feature") if k2 in kr}
                    for kr in rec["kernels"]
                ]
            if isinstance(rec.get("permitted_axioms"), list):
                rec["permitted_axioms"] = sorted(rec["permitted_axioms"])
            if isinstance(rec.get("statement"), dict) and isinstance(rec["statement"].get("package_modules"), list):
                rec["statement"]["package_modules"] = sorted(rec["statement"]["package_modules"])

    if "detail" in out:
        out["detail"] = "<detail>"
    if "directory" in out:
        out["directory"] = "<dir>"
    if isinstance(out.get("bundle"), dict) and "local_path" in out["bundle"]:
        lp: str = out["bundle"]["local_path"]
        sha = out["bundle"].get("sha256", "")
        if sha and lp.endswith(f"/{sha[:2]}/{sha[2:]}"):
            out["bundle"]["local_path"] = f"<cache>/objects/{sha[:2]}/{sha[2:]}"
    if is_verify_root or "verdict" in out:
        _norm_verify(out)
    if isinstance(out.get("verification"), dict):
        _norm_verify(out["verification"])
    return out


def _assert_contract_invariants(rc: int, obj: J, raw_stdout: str, raw_stderr: str) -> None:
    check(rc in (0, 1, 2, 3, 5, 6), f"exit code {rc} outside F2 set {{0,1,2,3,5,6}}")
    check(TEST_KEY not in raw_stdout and TEST_KEY not in raw_stderr, "secret key leaked in generated run!")
    if "verdict" in obj:
        v = obj["verdict"]
        check(v in ("pass", "fail"), f"bad verdict {v!r}")
        check(isinstance(obj.get("causes"), list), "missing causes list")
        if v == "pass":
            same(obj["causes"], [], "pass must have empty causes")
            check("receipt" in obj, "pass must carry receipt")
            same(rc, 0, "pass must exit 0")
        else:
            check(len(obj["causes"]) >= 1, "fail must have >= 1 cause")
            check("receipt" not in obj, "fail must not carry receipt")
            same(rc, 1, "fail must exit 1")
    if isinstance(obj.get("verification"), dict):
        vv = obj["verification"]
        if vv["verdict"] == "pass":
            same(rc, 0, "hit + pass must exit 0")
            check("receipt" in vv)
        else:
            same(rc, 1, "hit + fail must exit 1")
            check("receipt" not in vv)


def _run_scenario(rng_seed: int, ctx: Ctx) -> None:
    rng = random.Random(rng_seed)
    cmd_kind = rng.choice(["lookup", "fetch", "verify", "lookup_challenge"])
    use_https = rng.choice([True, False])
    use_v6 = socket.has_ipv6 and rng.choice([False, False, True])
    trailing_slash = rng.choice(["", "/"])
    use_xdg = rng.choice([True, False])
    jobs = rng.randint(1, 6)
    ax_choice = rng.choice([None, "", "propext", "propext,Classical.choice", "propext,Classical.choice,Quot.sound"])
    pre_cache = rng.choice([True, False])

    # Random server behaviour
    srv_mode = rng.choices(
        [
            "ok", "miss", "busy_once", "redirect", "unauth", "internal",
            "rf_unknown", "bad_archive", "bad_entry", "wrong_keys", "wrong_id_or_rev",
        ],
        weights=[40, 9, 7, 5, 5, 5, 5, 6, 6, 6, 6],
        k=1,
    )[0]
    fetch_with_rev = rng.choice([True, False])
    wrong_rev_only = rng.choice([True, False])
    lookup_key_mode = rng.choice(["spec", "sha256", "digest", "split_targets"])
    tls_fault = rng.choices(["none", "wrong_name", "unknown_ca"], weights=[85, 8, 7], k=1)[0] if use_https else "none"

    # Random checker & helper behaviour (for verify / lookup_challenge)
    helper_mode = rng.choices(
        ["ok", "step1_elab", "step1_mod", "step1_unsup", "step3_taken", "step3_eof"],
        weights=[68, 6, 6, 6, 7, 7],
        k=1,
    )[0]
    cmp_mode = rng.choices(
        ["accept", "challenge_mismatch", "forbidden_axiom", "comparator_error", "mutate_export"],
        weights=[65, 10, 10, 8, 7],
        k=1,
    )[0]
    cmp_canary = rng.choices(["forbidden_axiom", "accept"], weights=[90, 10], k=1)[0]

    kernel_modes: dict[str, J] = {}
    for kname in KERNELS:
        km = rng.choices(
            ["accept", "decline:feat_g", "reject", "crash_unmapped", "decline_blank"],
            weights=[74, 10, 6, 5, 5],
            k=1,
        )[0]
        kcan = rng.choices(["reject", "accept"], weights=[94, 6], k=1)[0]
        kernel_modes[kname] = {"mode": km, "canary_mode": kcan}

    digest = "sd1:" + f"{rng_seed:064x}"[-64:]
    digest_alt = "sd1:" + f"{(rng_seed + 1):064x}"[-64:]
    subj_sha = f"{(rng_seed * 7 + 3):064x}"[-64:]
    exp_bytes = f'{{"meta":{{"seed":{rng_seed}}}}}\n{{"thm":{{"name":"Gen.t"}}}}\n'.encode("utf-8")
    entry_rev = rng.randint(1, 5)

    # Shared synthetic prefix + bundle so FVAPI and reference client see identical profile_id & bundle_sha256
    sp = make_synthetic_prefix(ctx.home / "shared", timeout_ms=4000)
    bundle = make_bundle(
        entry_id=f"gen.e{rng_seed % 100}",
        revision=entry_rev,
        profile_id=sp.profile["id"],
        subject_sha256=subj_sha,
        targets=[
            {"declaration": "Gen.thm", "module": "Gen", "spec_id": "gen.spec2", "statement_digest": digest},
            {"declaration": "Gen.other", "module": "Gen", "spec_id": "gen.spec", "statement_digest": digest_alt},
        ],
        export_bytes=exp_bytes,
        export_axioms=["Classical.choice", "propext"],
        proof_axioms=["propext"],
    )
    other_bundle = make_bundle(
        entry_id=f"gen.other{rng_seed % 100}",
        revision=entry_rev,
        profile_id=sp.profile["id"],
        subject_sha256=None,
        statement_digest="sd1:" + f"{(rng_seed + 99):064x}"[-64:],
        target_decl="Gen.wrong",
        target_spec="gen.wrongspec",
        export_bytes=exp_bytes,
        export_axioms=["Classical.choice", "propext"],
        proof_axioms=["propext"],
    )
    wrong_rev_bundle = make_bundle(
        entry_id=f"gen.e{rng_seed % 100}",
        revision=entry_rev + 1,
        profile_id=sp.profile["id"],
        subject_sha256=subj_sha,
        statement_digest=digest,
        target_decl="Gen.thm",
        target_spec="gen.spec",
        export_bytes=exp_bytes,
        export_axioms=["Classical.choice", "propext"],
        proof_axioms=["propext"],
    )
    sp.set_comparator(mode=cmp_mode, canary_mode=cmp_canary)
    sp.set_kernels(solution_sha256=bundle.manifest["exports"][0]["sha256"], kernels=kernel_modes)

    def execute_one(tag: str, bin_path: Path) -> tuple[int, J, str, str]:
        sub = ctx.home / tag
        sub.mkdir(parents=True, exist_ok=True)

        hcfg: J = {"mode": "ok", "digest": digest}
        if helper_mode == "step1_elab":
            hcfg = {"mode": "step1_fail", "cause": "elaboration_failed", "error": "malformed", "rc": 2}
        elif helper_mode == "step1_mod":
            hcfg = {"mode": "step1_fail", "cause": "module_file", "error": "malformed", "rc": 2}
        elif helper_mode == "step1_unsup":
            hcfg = {"mode": "step1_fail", "cause": "unsupported_declaration", "error": "unsupported", "rc": 6}
        elif helper_mode == "step3_taken":
            hcfg = {"mode": "step3_fail", "digest": digest, "step3_cause": "name_taken"}
        elif helper_mode == "step3_eof":
            hcfg = {"mode": "step3_eof", "digest": digest}

        fvapi_bin, _ = stage_bin(sub, bin_path, synthetic_helper=hcfg)
        ch_file = sub / "Ch.lean"
        ch_file.write_text("theorem Gen.caller : True := True.intro\n", encoding="utf-8")
        bdir = bundle.materialize_dir(sub / "bdir")

        # Server TLS cert selection
        host = "::1" if use_v6 else "127.0.0.1"
        tls_cert = None
        tls_key = None
        if use_https:
            if tls_fault == "wrong_name":
                tls_cert, tls_key = ctx.certs.srv_wrong_cert, ctx.certs.srv_wrong_key
            elif tls_fault == "unknown_ca":
                tls_cert, tls_key = ctx.certs.srv_unknown_cert, ctx.certs.srv_unknown_key
            elif use_v6:
                tls_cert, tls_key = ctx.certs.srv_v6_cert, ctx.certs.srv_v6_key
            else:
                tls_cert, tls_key = ctx.certs.srv_127_cert, ctx.certs.srv_127_key

        route_handlers: dict[tuple[str, str], Any] = {}
        eid = bundle.manifest["entry"]["id"]
        if srv_mode == "miss":
            route_handlers[("POST", "/v1/lookup")] = lambda _r, _i: JsonResp(404, miss_body([("spec_id", "gen.spec", [])]))
        elif srv_mode == "busy_once":
            route_handlers[("POST", "/v1/lookup")] = Sequence([
                JsonResp(503, {"detail": "busy", "error": "busy"}),
                JsonResp(200, bundle.hit_body()),
            ])
            route_handlers[("GET", f"/v1/entries/{eid}")] = Sequence([
                JsonResp(503, {"detail": "busy", "error": "busy"}),
                JsonResp(200, bundle.entry_body()),
            ])
        elif srv_mode == "redirect":
            route_handlers[("POST", "/v1/lookup")] = lambda _r, _i: RedirectResp(302, "/elsewhere")
            route_handlers[("GET", f"/v1/entries/{eid}")] = lambda _r, _i: RedirectResp(302, "/elsewhere")
        elif srv_mode == "unauth":
            route_handlers[("POST", "/v1/lookup")] = lambda _r, _i: JsonResp(401, {"detail": "bad key", "error": "unauthorized"})
            route_handlers[("GET", f"/v1/entries/{eid}")] = lambda _r, _i: JsonResp(401, {"detail": "bad key", "error": "unauthorized"})
        elif srv_mode == "internal":
            route_handlers[("POST", "/v1/lookup")] = lambda _r, _i: JsonResp(500, {"detail": "err", "error": "internal"})
            route_handlers[("GET", f"/v1/entries/{eid}")] = lambda _r, _i: JsonResp(500, {"detail": "err", "error": "internal"})
        elif srv_mode == "rf_unknown":
            route_handlers[("POST", "/v1/lookup")] = lambda _r, _i: JsonResp(200, bundle.hit_body(extra={"required_features": ["v99"]}))
            route_handlers[("GET", f"/v1/entries/{eid}")] = lambda _r, _i: JsonResp(200, bundle.entry_body(extra={"required_features": ["v99"]}))
        elif srv_mode == "bad_archive":
            route_handlers[("GET", f"/v1/bundles/{bundle.archive_sha256}")] = lambda _r, _i: Resp(
                200, b"Z" + bundle.archive_bytes[1:], content_type="application/octet-stream"
            )
            p0 = bundle.manifest["exports"][0]["pieces"][0]
            route_handlers[("GET", f"/v1/bundles/{bundle.archive_sha256}/pieces/{p0}")] = lambda _r, _i: Resp(
                200, b"Z" + bundle.pieces[p0][1:], content_type="application/octet-stream"
            )
        elif srv_mode == "bad_entry":
            bad_e = bundle.entry_body()
            bad_e["title"] = "Wrong Server Title"
            route_handlers[("GET", f"/v1/entries/{eid}")] = lambda _r, _i: JsonResp(200, bad_e)
        elif srv_mode == "wrong_keys":
            route_handlers[("POST", "/v1/lookup")] = lambda _r, _i: JsonResp(200, other_bundle.hit_body())
        elif srv_mode == "wrong_id_or_rev":
            resp_b = wrong_rev_bundle if (fetch_with_rev and wrong_rev_only) else other_bundle
            route_handlers[("GET", f"/v1/entries/{eid}")] = lambda _r, _i, rb=resp_b: JsonResp(200, rb.entry_body())

        srv_bundles = [bundle]
        if srv_mode == "wrong_keys":
            srv_bundles.append(other_bundle)
        elif srv_mode == "wrong_id_or_rev":
            srv_bundles.append(wrong_rev_bundle if (fetch_with_rev and wrong_rev_only) else other_bundle)

        with MockService(
            host=host,
            tls_cert=tls_cert,
            tls_key=tls_key,
            expected_key=TEST_KEY,
            bundles=srv_bundles,
            route_handlers=route_handlers,
        ) as srv:
            cache_dir = sub / "cache"
            if pre_cache:
                for psha, pbytes in bundle.pieces.items():
                    pp = cache_dir / "objects" / psha[:2] / psha[2:]
                    pp.parent.mkdir(parents=True, exist_ok=True)
                    pp.write_bytes(pbytes)
                    pp.chmod(0o600)
            url_str = srv.url + trailing_slash
            key_f = write_key_file(sub / "key", TEST_KEY)
            if use_xdg:
                xdg = sub / "xdg"
                (xdg / "fvapi").mkdir(parents=True, exist_ok=True)
                (xdg / "fvapi" / "url").write_text(url_str + "\n", encoding="utf-8")
                write_key_file(xdg / "fvapi" / "key", TEST_KEY)
                if use_https:
                    (xdg / "fvapi" / "ca.pem").write_bytes(ctx.certs.ca_cert.read_bytes())
                env = make_clean_env(
                    sub,
                    xdg_config=xdg,
                    cache_dir=cache_dir,
                    profile_file=sp.profile_path,
                    sysroot=sp.prefix,
                    jobs=jobs,
                )
            else:
                env = make_clean_env(
                    sub,
                    url=url_str,
                    key_file=key_f,
                    ca_file=ctx.certs.ca_cert if use_https else None,
                    cache_dir=cache_dir,
                    profile_file=sp.profile_path,
                    sysroot=sp.prefix,
                    jobs=jobs,
                )

            if cmd_kind == "lookup":
                if lookup_key_mode == "spec":
                    argv = ["--json", "lookup", "--spec", "gen.spec"]
                elif lookup_key_mode == "sha256":
                    argv = ["--json", "lookup", "--sha256", subj_sha]
                elif lookup_key_mode == "digest":
                    argv = ["--json", "lookup", "--digest", digest]
                else:
                    argv = ["--json", "lookup", "--spec", "gen.spec", "--digest", digest]
            elif cmd_kind == "fetch":
                argv = ["--json", "fetch", eid]
                if fetch_with_rev:
                    argv.extend(["--revision", str(entry_rev)])
                argv.extend(["-o", str(sub / "unpacked")])
            elif cmd_kind == "verify":
                argv = ["--json", "verify", str(bdir), "--challenge", str(ch_file)]
                if ax_choice is not None:
                    argv.extend(["--axioms", ax_choice])
            else:
                argv = ["--json", "lookup", "--challenge", str(ch_file)]
                if ax_choice is not None:
                    argv.extend(["--axioms", ax_choice])

            res = run_cli(fvapi_bin, argv, env)
            obj = res.json_obj()
            _assert_contract_invariants(res.rc, obj, res.stdout, res.stderr)
            return res.rc, obj, res.stdout, res.stderr

    # Run FVAPI under test and snapshot its tool traces BEFORE running the reference client!
    sp.clear_traces()
    got_rc, got_obj, got_out, got_err = execute_one("sut", ctx.fvapi)
    sut_cmp_recs = sp.cmp_records()
    sut_k_recs = sp.kernel_records()

    orig_exp_sha: str = bundle.manifest["exports"][0]["sha256"]
    tag = f"gen seed={rng_seed} ({cmd_kind}/{srv_mode}/{helper_mode}/{cmp_mode})"
    got_norm = normalize_record(got_obj, is_verify_root=(cmd_kind == "verify"))

    # Differential comparison against reference client.py whenever FVAPI != client.py
    if ctx.fvapi.resolve() != REF_CLIENT:
        sp.clear_traces()
        ref_rc, ref_obj, ref_out, _ref_err = execute_one("ref", REF_CLIENT)
        ref_cmp_recs = sp.cmp_records()
        ref_k_recs = sp.kernel_records()
        ref_norm = normalize_record(ref_obj, is_verify_root=(cmd_kind == "verify"))

        if cmp_mode == "mutate_export" and len(ref_cmp_recs) > 0:
            # Verify reference's own trace/record consistency too (independent of which way ref went)
            _ref_way, ref_expected = decide_mutate_export_expected(
                cmp_recs=ref_cmp_recs,
                kernel_recs=ref_k_recs,
                orig_exp_sha=orig_exp_sha,
                kernel_modes=kernel_modes,
                cmp_canary=cmp_canary,
                ref_norm=ref_norm,
                cmd_kind=cmd_kind,
                tag=f"{tag} [ref]",
            )
            same(ref_rc, 1, f"{tag} [ref] expected exit 1")
            same(ref_norm, ref_expected, f"{tag} [ref] self-consistency mismatch")

            sut_way, sut_expected = decide_mutate_export_expected(
                cmp_recs=sut_cmp_recs,
                kernel_recs=sut_k_recs,
                orig_exp_sha=orig_exp_sha,
                kernel_modes=kernel_modes,
                cmp_canary=cmp_canary,
                ref_norm=ref_norm,
                cmd_kind=cmd_kind,
                tag=tag,
            )
            with _WAY_LOCK:
                MUTATE_EXPORT_WAYS[sut_way] += 1
            same(got_rc, 1, f"{tag} ({sut_way}) exit mismatch (got={got_out!r})")
            same(got_norm, sut_expected, f"{tag} ({sut_way}) record mismatch")
        else:
            same(got_rc, ref_rc, f"{tag} exit mismatch (got={got_out!r} vs ref={ref_out!r})")
            same(got_norm, ref_norm, f"{tag} record mismatch")
    elif cmp_mode == "mutate_export" and len(sut_cmp_recs) > 0:
        sut_way, sut_expected = decide_mutate_export_expected(
            cmp_recs=sut_cmp_recs,
            kernel_recs=sut_k_recs,
            orig_exp_sha=orig_exp_sha,
            kernel_modes=kernel_modes,
            cmp_canary=cmp_canary,
            ref_norm=got_norm,
            cmd_kind=cmd_kind,
            tag=tag,
        )
        with _WAY_LOCK:
            MUTATE_EXPORT_WAYS[sut_way] += 1
        same(got_rc, 1, f"{tag} ({sut_way}) exit mismatch")
        same(got_norm, sut_expected, f"{tag} ({sut_way}) record mismatch")


def cases(seed: int, count: int) -> list[Case]:
    out: list[Case] = []
    for i in range(count):
        case_seed = seed * 100003 + i
        out.append(
            Case(
                name=f"gen.{i:03d}",
                clause="A-F",
                why=f"Differential generated run #{i} (seed {case_seed})",
                fn=lambda ctx, s=case_seed: _run_scenario(s, ctx),
            )
        )
    return out
