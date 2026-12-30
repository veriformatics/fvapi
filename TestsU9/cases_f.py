"""Named contract test cases for U9 Section F (Output JSON/plain, pass record truth, exit codes)."""
from __future__ import annotations

from TestsU9.cases_a import Case, Ctx, check, same
from TestsU9.cases_d import _setup_verify
from TestsU9.server import JsonResp, MockService, miss_body, sha256_hex
from TestsU9.tools import (
    KERNELS,
    TEST_KEY,
    make_clean_env,
    run_cli,
    write_key_file,
)


def _case_f1_pass_truth_and_stdout_purity(ctx: Ctx) -> None:
    """F1: compare every field of a pass record + receipt against what the synthetic tools really received."""
    ch_bytes = b'{"challenge":"custom-bytes"}\n'
    sp, bundle, bdir, ch_file, exp_file, fvapi, helper = _setup_verify(
        ctx.home,
        ctx,
        bundle_kwargs={
            "entry_id": "truth.entry",
            "revision": 7,
            "target_decl": "Truth.thm",
            "target_module": "Truth",
            "target_spec": "truth.spec",
            "statement_digest": "sd1:" + "d" * 64,
            "export_axioms": ["Classical.choice", "propext"],
            "proof_axioms": ["propext"],
            "extra_files": [("Truth/Defs.lean", b"def Truth.x := 1\n")],
        },
        helper_cfg={
            "mode": "ok",
            "declaration": "Caller.my_thm",
            "digest": "sd1:" + "d" * 64,
            "imports": ["Init", "Truth.Defs"],
            "env_modules": ["Init", "Truth.Defs"],
            "env_axioms": ["propext", "Classical.choice", "Quot.sound"],
            "challenge_bytes": ch_bytes.decode("utf-8"),
        },
    )
    key_f = write_key_file(ctx.home / "key", TEST_KEY)

    with MockService(expected_key=TEST_KEY, bundles=[bundle]) as srv:
        env = make_clean_env(ctx.home, url=srv.url, key_file=key_f, profile_file=sp.profile_path, sysroot=sp.prefix)
        res = run_cli(fvapi, ["--json", "verify", str(bdir), "--challenge", str(ch_file)], env)
        same(res.rc, 0, f"verify pass failed: {res.stdout} {res.stderr}")
        obj = res.json_obj()

        # Exact F1 members on pass
        for req_key in ("verdict", "causes", "statement", "theorem", "axioms", "export", "kernels", "accepted_by", "manifest", "diagnostics", "receipt"):
            check(req_key in obj, f"missing F1 member {req_key}")

        same(obj["verdict"], "pass")
        same(obj["causes"], [])
        same(obj["theorem"], "Truth.thm")
        same(obj["statement"]["declaration"], "Caller.my_thm")
        same(obj["statement"]["statement_digest"], "sd1:" + "d" * 64)
        same(obj["statement"]["imports"], ["Init", "Truth.Defs"])
        same(obj["statement"]["package_modules"], ["Truth.Defs"])
        same(set(obj["axioms"]["permitted"]), {"propext", "Classical.choice"})
        same(obj["axioms"]["bundle"], ["propext"])
        same(obj["export"], {
            "bytes": len(bundle.exports[0]),
            "from": "bundle",
            "sha256": bundle.manifest["exports"][0]["sha256"],
        })
        same(obj["accepted_by"], KERNELS)
        same(obj["manifest"]["bundle_sha256"], bundle.archive_sha256)
        same(obj["manifest"]["entry"], {"id": "truth.entry", "revision": 7})
        same(obj["manifest"]["target"]["declaration"], "Truth.thm")

        # Cross-check receipt against actual comparator + kernel traces!
        rec = obj["receipt"]
        same(rec["verification_profile"], sp.profile["id"])
        same(rec["export_sha256"], bundle.manifest["exports"][0]["sha256"])
        same(rec["export_from"], "bundle")
        same(rec["challenge_sha256"], sha256_hex(ch_bytes))
        same(rec["theorem"], "Truth.thm")
        same(rec["statement"], obj["statement"])
        same(rec["permitted_axioms"], obj["axioms"]["permitted"])
        same(rec["manifest"], obj["manifest"])
        check(isinstance(rec["build"], str) and len(rec["build"]) > 0, "receipt.build")
        same(rec["comparator"], f"sha256:{sp.profile['comparator']['sha256']}", "receipt.comparator pin")
        check(type(rec["at_ms"]) is int and rec["at_ms"] >= 0, "receipt.at_ms")

        cmp_sol = [r for r in sp.cmp_records() if not r["is_canary"]]
        same(len(cmp_sol), 1, "expected 1 solution comparator run")
        same(cmp_sol[0]["challenge_sha256"], rec["challenge_sha256"])
        same(cmp_sol[0]["solution_sha256"], rec["export_sha256"])
        same(cmp_sol[0]["config"]["theorem_names"], [rec["theorem"]])
        same(set(cmp_sol[0]["config"]["permitted_axioms"]), set(rec["permitted_axioms"]))
        check("--paranoid" not in cmp_sol[0]["argv"], "comparator must not enable --paranoid")

        k_sol = [r for r in sp.kernel_records() if not r["is_canary"]]
        same({r["name"] for r in k_sol}, set(KERNELS), "all profile kernels must run on solution")
        for kr in k_sol:
            same(kr["export_sha256"], rec["export_sha256"], f"kernel {kr['name']} received wrong export")

        # Plain output (no --json): answer on stdout, error on stderr with empty stdout
        res_plain = run_cli(fvapi, ["verify", str(bdir), "--challenge", str(ch_file)], env)
        same(res_plain.rc, 0)
        check("pass" in res_plain.stdout.lower(), f"plain pass missing verdict: {res_plain.stdout}")
        check("Truth.thm" in res_plain.stdout, f"plain pass missing theorem: {res_plain.stdout}")
        check("Truth.Defs" in res_plain.stdout, f"plain pass missing package_modules: {res_plain.stdout}")

        # Error in plain mode -> stdout EMPTY, error on stderr
        res_err_plain = run_cli(fvapi, ["verify"], env)
        same(res_err_plain.rc, 2)
        same(res_err_plain.stdout, "", "plain error must keep stdout empty")
        check(len(res_err_plain.stderr.strip()) > 0, "plain error must write stderr")


def _case_f2_exit_codes_all(ctx: Ctx) -> None:
    """F2: verify every exit code (0, 1, 2, 3, 5, 6) and --json validation."""
    sp, bundle, bdir, ch_file, exp_file, fvapi, helper = _setup_verify(ctx.home, ctx)
    assert helper is not None
    key_f = write_key_file(ctx.home / "key", TEST_KEY)

    with MockService(
        expected_key=TEST_KEY,
        bundles=[bundle],
        route_handlers={
            ("POST", "/v1/lookup"): lambda r, _i: (
                JsonResp(404, miss_body([("spec_id", "miss.spec", [])]))
                if b"miss.spec" in r.body
                else JsonResp(400, {"detail": "bad tag", "error": "unsupported"})
                if b"sd9:" in r.body
                else JsonResp(500, {"detail": "srv err", "error": "internal"})
                if b"err.spec" in r.body
                else JsonResp(200, bundle.hit_body())
            ),
        },
    ) as srv:
        env = make_clean_env(ctx.home, url=srv.url, key_file=key_f, profile_file=sp.profile_path, sysroot=sp.prefix)

        # Exit 0: hit, fetch, verify pass
        same(run_cli(fvapi, ["--json", "lookup", "--spec", "demo.spec"], env).rc, 0)
        same(run_cli(fvapi, ["--json", "fetch", "demo.entry", "-o", str(ctx.home / "f-ok")], env).rc, 0)
        same(run_cli(fvapi, ["--json", "verify", str(bdir), "--challenge", str(ch_file), "--export", str(exp_file)], env).rc, 0)

        # Exit 1: verify fail
        sp.set_comparator(mode="challenge_mismatch")
        same(run_cli(fvapi, ["--json", "verify", str(bdir), "--challenge", str(ch_file), "--export", str(exp_file)], env).rc, 1)
        sp.set_comparator(mode="accept")

        # Exit 2: usage, double --json, unknown cmd, module_file, incomplete_environment, name_taken
        same(run_cli(fvapi, ["--json", "--json", "lookup", "--spec", "demo.spec"], env).rc, 2)
        same(run_cli(fvapi, ["--json", "no-such-cmd"], env).rc, 2)
        same(run_cli(fvapi, ["--json"], env).rc, 2)
        helper.configure(mode="step1_fail", cause="module_file", error="malformed", rc=2)
        same(run_cli(fvapi, ["--json", "verify", str(bdir), "--challenge", str(ch_file), "--export", str(exp_file)], env).rc, 2)
        helper.configure(mode="step1_fail", cause="incomplete_environment", error="malformed", rc=2)
        same(run_cli(fvapi, ["--json", "verify", str(bdir), "--challenge", str(ch_file), "--export", str(exp_file)], env).rc, 2)
        helper.configure(mode="step3_fail", step3_cause="name_taken")
        same(run_cli(fvapi, ["--json", "verify", str(bdir), "--challenge", str(ch_file), "--export", str(exp_file)], env).rc, 2)

        # Exit 3: miss (--json AND plain on stdout per F2 v2.4)
        same(run_cli(fvapi, ["--json", "lookup", "--spec", "miss.spec"], env).rc, 3)
        res_miss_plain = run_cli(fvapi, ["lookup", "--spec", "miss.spec"], env)
        same(res_miss_plain.rc, 3, "plain miss exit")
        check(len(res_miss_plain.stdout.strip()) > 0, "plain miss must print answer on stdout (F2 v2.4)")
        same(res_miss_plain.stderr, "", "plain miss must leave stderr empty")

        # Exit 5: server internal error + unreachable
        same(run_cli(fvapi, ["--json", "lookup", "--spec", "err.spec"], env).rc, 5)
        env_unr = make_clean_env(ctx.home / "unr", url="http://127.0.0.1:1", key_file=key_f)
        same(run_cli(fvapi, ["--json", "lookup", "--spec", "demo.spec"], env_unr).rc, 5)

        # Exit 6: server 400 unsupported + helper wrong_toolchain + helper unsupported_declaration
        same(run_cli(fvapi, ["--json", "lookup", "--digest", "sd9:" + "a" * 64], env).rc, 6)
        helper.configure(mode="step1_fail", cause="wrong_toolchain", error="unsupported", rc=6)
        same(run_cli(fvapi, ["--json", "verify", str(bdir), "--challenge", str(ch_file), "--export", str(exp_file)], env).rc, 6)
        helper.configure(mode="step1_fail", cause="unsupported_declaration", error="unsupported", rc=6)
        same(run_cli(fvapi, ["--json", "verify", str(bdir), "--challenge", str(ch_file), "--export", str(exp_file)], env).rc, 6)


# At least one representative from EVERY range of Unicode Default_Ignorable_Code_Point
# plus U+2028, U+2029, and U+FFF9..U+FFFB (U9 F2 v2.10).
_V210_IGNORABLE_SAMPLES: tuple[str, ...] = (
    "\u00ad",      # 00AD SOFT HYPHEN
    "\u034f",      # 034F COMBINING GRAPHEME JOINER
    "\u061c",      # 061C ARABIC LETTER MARK
    "\u115f",      # 115F..1160 HANGUL CHOSEONG FILLER
    "\u17b4",      # 17B4..17B5 KHMER VOWEL INHERENT AQ
    "\u180b",      # 180B..180D MONGOLIAN FVS1
    "\u180e",      # 180E MONGOLIAN VOWEL SEPARATOR
    "\u200b",      # 200B..200F ZERO WIDTH SPACE
    "\u2028",      # 2028 LINE SEPARATOR
    "\u2029",      # 2029 PARAGRAPH SEPARATOR
    "\u202e",      # 202A..202E RIGHT-TO-LEFT OVERRIDE
    "\u2060",      # 2060..2064 WORD JOINER
    "\u2066",      # 2066..206F LEFT-TO-RIGHT ISOLATE
    "\u3164",      # 3164 HANGUL FILLER
    "\ufe00",      # FE00..FE0F VARIATION SELECTOR-1
    "\ufeff",      # FEFF ZERO WIDTH NO-BREAK SPACE
    "\uffa0",      # FFA0 HALFWIDTH HANGUL FILLER
    "\ufff0",      # FFF0..FFF8 reserved default-ignorable
    "\ufff9",      # FFF9..FFFB INTERLINEAR ANNOTATION ANCHOR
    "\ufffb",      # FFF9..FFFB INTERLINEAR ANNOTATION TERMINATOR
    "\U0001bca0",  # 1BCA0..1BCA3 SHORTHAND FORMAT
    "\U0001d173",  # 1D173..1D17A MUSICAL SYMBOL FORMAT
    "\U000e0041",  # E0000..E007F TAG LATIN CAPITAL LETTER A
    "\U000e0100",  # E0100..E01EF VARIATION SELECTOR-17
)
_FORBIDDEN_RAW_PLAIN: tuple[str, ...] = (
    "\r", "\x1b", "\x08", "\x07", "\x7f", "\x9b", "\u0085",
    *_V210_IGNORABLE_SAMPLES,
)
_V210_IGNORABLE_EXACT_TOKENS: tuple[str, ...] = tuple(f"<U+{ord(ch):04X}>" for ch in _V210_IGNORABLE_SAMPLES)


def _assert_no_raw_terminal_chars(text: str, label: str) -> None:
    for ch in _FORBIDDEN_RAW_PLAIN:
        check(ch not in text, f"{label}: raw U+{ord(ch):04X} leaked into plain output: {text!r}")


def _assert_same_line(lines: list[str], left: str, right: str, label: str) -> int:
    hits = [idx for idx, ln in enumerate(lines) if left in ln]
    check(len(hits) >= 1, f"{label}: marker {left!r} missing from plain output")
    for idx in hits:
        check(right in lines[idx], f"{label}: {left!r} and {right!r} were split across lines: {lines!r}")
    return hits[0]


def _case_f2_plain_output_safety(ctx: Ctx) -> None:
    """F2 v2.10: plain output labels entry words behind an unchecked line, blocks newline/cursor escapes, and shows Default_Ignorable + 2028/2029/FFF9-FFFB as `<U+XXXX>`."""
    hostile_title = (
        "TITLE_A\nforged-title-line: PASS\r\x1b[31mRED\x1b[2J\x9b1Aα"
        + "".join(_V210_IGNORABLE_SAMPLES)
        + "TITLE_B"
    )
    hostile_claim = "CLAIM_A\nforged-claim-line\x1b[32m\u202e\u200b\ufff9CLAIM_B"
    hostile_terms = "TERMS_A\nforged-terms-line\x1b[33m\u2066\ufeff\ufffbTERMS_B"

    sp, bundle, bdir, ch_file, exp_file, fvapi, _ = _setup_verify(
        ctx.home,
        ctx,
        bundle_kwargs={
            "entry_id": "hostile.entry",
            "title": hostile_title,
            "claim": hostile_claim,
            "terms": hostile_terms,
            "target_spec": "hostile.spec",
            "statement_digest": "sd1:" + "a" * 64,
        },
        helper_cfg={"mode": "ok", "digest": "sd1:" + "a" * 64},
    )
    key_f = write_key_file(ctx.home / "key", TEST_KEY)
    hostile_err_detail = "ERR_A\nforged-err-line\r\x1b[31m\u202e\u200b\ufff9\U000e0041ERR_B"
    hostile_miss_detail = "MISS_A\nforged-miss-line\x1b[31m\u202e\u200b\ufff9\U000e0041MISS_B"

    with MockService(
        expected_key=TEST_KEY,
        bundles=[bundle],
        route_handlers={
            ("POST", "/v1/lookup"): lambda r, _i: (
                JsonResp(500, {"detail": hostile_err_detail, "error": "internal"})
                if b"err.spec" in r.body
                else JsonResp(404, miss_body([("spec_id", "miss.spec", [])], detail=hostile_miss_detail))
                if b"miss.spec" in r.body
                else JsonResp(200, bundle.hit_body())
            ),
        },
    ) as srv:
        env = make_clean_env(ctx.home, url=srv.url, key_file=key_f, profile_file=sp.profile_path, sysroot=sp.prefix)

        # 1. Plain lookup hit, plain fetch, and plain lookup --challenge:
        #    entry words stand behind a line calling them unchecked, never break a line or move cursor,
        #    every Default_Ignorable / 2028 / 2029 / FFF9-FFFB character is shown as `<U+XXXX>`, normal `α` stays literal!
        for label, argv in (
            ("plain-lookup", ["lookup", "--spec", "hostile.spec"]),
            ("plain-fetch", ["fetch", "hostile.entry", "-o", str(ctx.home / "out-plain")]),
            ("plain-lookup-challenge", ["lookup", "--challenge", str(ch_file)]),
        ):
            res = run_cli(fvapi, argv, env)
            same(res.rc, 0, f"{label} failed: {res.stdout} {res.stderr}")
            _assert_no_raw_terminal_chars(res.stdout, f"{label} stdout")
            _assert_no_raw_terminal_chars(res.stderr, f"{label} stderr")
            lines = res.stdout.splitlines()
            check(len(lines) >= 2, f"{label}: expected multi-line plain output, got {res.stdout!r}")
            for ln in lines:
                check(not ln.lstrip().startswith("forged-"), f"{label}: embedded newline forged a new output line: {ln!r}")

            # Strip ctx.home path before checking for the unchecked label so a temp dir path never falsely matches
            home_low = str(ctx.home).lower()
            unchecked_lines = [
                i for i, ln in enumerate(lines)
                if "unchecked" in ln.lower().replace(home_low, "")
            ]
            check(len(unchecked_lines) >= 1, f"{label}: missing line calling entry words unchecked: {lines!r}")
            first_unchecked = unchecked_lines[0]

            title_line = _assert_same_line(lines, "TITLE_A", "TITLE_B", label)
            check(
                title_line > first_unchecked,
                f"{label}: entry title (line {title_line}) must appear behind an 'unchecked' line ({first_unchecked}): {lines!r}",
            )
            check("α" in lines[title_line], f"{label}: normal non-ASCII printable char α was wrongly escaped: {lines[title_line]!r}")
            if "CLAIM_A" in res.stdout:
                claim_line = _assert_same_line(lines, "CLAIM_A", "CLAIM_B", label)
                check(claim_line > first_unchecked, f"{label}: claim must stand behind unchecked line")
            if "TERMS_A" in res.stdout:
                terms_line = _assert_same_line(lines, "TERMS_A", "TERMS_B", label)
                check(terms_line > first_unchecked, f"{label}: terms must stand behind unchecked line")

            for tok in _V210_IGNORABLE_EXACT_TOKENS:
                check(tok in res.stdout, f"{label}: missing exact F2 v2.10 spelling {tok}: {res.stdout!r}")

        # 2. Plain server error (500 internal -> stderr) with hostile detail
        res_err = run_cli(fvapi, ["lookup", "--spec", "err.spec"], env)
        same(res_err.rc, 5, f"plain 500 exit: {res_err.stderr}")
        same(res_err.stdout, "", "plain error must leave stdout empty")
        _assert_no_raw_terminal_chars(res_err.stderr, "plain 500 stderr")
        err_lines = res_err.stderr.splitlines()
        for ln in err_lines:
            check(not ln.lstrip().startswith("forged-err-line"), f"error detail forged line: {ln!r}")
        if "ERR_A" in res_err.stderr:
            _assert_same_line(err_lines, "ERR_A", "ERR_B", "plain 500 stderr")
            for tok in ("<U+202E>", "<U+200B>", "<U+FFF9>", "<U+E0041>"):
                check(tok in res_err.stderr, f"plain 500 stderr missing {tok}: {res_err.stderr!r}")

        # 3. Plain miss (404 miss -> stdout, exit 3) with hostile detail
        res_miss = run_cli(fvapi, ["lookup", "--spec", "miss.spec"], env)
        same(res_miss.rc, 3, f"plain miss exit: {res_miss.stdout} {res_miss.stderr}")
        same(res_miss.stderr, "", "plain miss must leave stderr empty")
        _assert_no_raw_terminal_chars(res_miss.stdout, "plain miss stdout")
        miss_lines = res_miss.stdout.splitlines()
        for ln in miss_lines:
            check(not ln.lstrip().startswith("forged-miss-line"), f"miss detail forged line: {ln!r}")
        if "MISS_A" in res_miss.stdout:
            _assert_same_line(miss_lines, "MISS_A", "MISS_B", "plain miss stdout")
            for tok in ("<U+202E>", "<U+200B>", "<U+FFF9>", "<U+E0041>"):
                check(tok in res_miss.stdout, f"plain miss stdout missing {tok}: {res_miss.stdout!r}")

        # 4. Plain verify with hostile kernel decline feature text
        hostile_feat = "FEAT_A\x1b[31m\u202e\u200b\ufff9\U000e0041FEAT_B"
        sp.set_kernels(kernels={
            k: {"mode": f"decline:{hostile_feat}" if k == "con-ron" else "accept"}
            for k in KERNELS
        })
        res_vf = run_cli(fvapi, ["verify", str(bdir), "--challenge", str(ch_file), "--export", str(exp_file)], env)
        same(res_vf.rc, 0, f"plain verify decline failed: {res_vf.stdout} {res_vf.stderr}")
        _assert_no_raw_terminal_chars(res_vf.stdout, "plain verify stdout")
        _assert_no_raw_terminal_chars(res_vf.stderr, "plain verify stderr")
        if "FEAT_A" in res_vf.stdout:
            _assert_same_line(res_vf.stdout.splitlines(), "FEAT_A", "FEAT_B", "plain verify feature")
            for tok in ("<U+202E>", "<U+200B>", "<U+FFF9>", "<U+E0041>"):
                check(tok in res_vf.stdout, f"plain verify feature missing {tok}: {res_vf.stdout!r}")


def cases() -> list[Case]:
    return [
        Case("f1.pass-truth-and-output", "F1/F2", "Cross-check pass JSON + receipt fields against synthetic tool traces; verify --json single-line purity and plain stdout/stderr", _case_f1_pass_truth_and_stdout_purity),
        Case("f2.exit-codes-all", "F2", "Every exit code (0, 1, 2, 3, 5, 6) exercised by each contract reason and double --json refusal", _case_f2_exit_codes_all),
        Case("f2.plain-output-safety", "F2", "Plain output places entry words behind an unchecked header line, blocks newline/cursor escapes, and shows invisible Unicode by codepoint", _case_f2_plain_output_safety),
    ]
