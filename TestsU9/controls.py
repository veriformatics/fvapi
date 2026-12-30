"""Sensitivity controls (--controls): 43 one-line mutations of client.py, each caught by the suite."""
from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor, as_completed
import tempfile
from pathlib import Path

from TestsU9 import cases_a, cases_b, cases_c, cases_d, cases_e, cases_f, generated
from TestsU9.cases_a import Case, Ctx
from TestsU9.server import CertBundle

CLIENT_PATH = Path(__file__).with_name("client.py")

# (control_id, exact 1-line target in client.py, 1-line replacement, catching case name)
MUTATIONS: list[tuple[str, str, str, str]] = [
    (
        "sum-not-checked",
        "    return len(data) == expected_bytes and sha256_hex(data) == expected_sha256",
        "    return len(data) == expected_bytes",
        "e2.fetch-id-rev-sha-agrees",
    ),
    (
        "redirect-followed",
        "    # CTRL:redirect-followed",
        '    lines.append("location")',
        "b3.redirects-statuses-features",
    ),
    (
        "retry-too-many",
        "    max_attempts = 3",
        "    max_attempts = 4",
        "b5.retries-get",
    ),
    (
        "lookup-retry-lost",
        '            if (last.outcome == "error" and last.status == 503 and last.error == "busy") or (',
        '            if (last.outcome == "error" and last.status == 503 and last.error == "busy") or (last.outcome == "unreachable") or (',
        "b5.retries-lookup-strict",
    ),
    (
        "canary-yes-ignored",
        '                if kstatus is not None and kstatus["status"] in ("reject", "crash"):',
        '                if kstatus is not None and kstatus["status"] in ("reject", "crash", "accept"):',
        "d6.canaries-and-rehash",
    ),
    (
        "cmp-canary-ignored",
        '                if out_c == "forbidden_axiom":',
        '                if out_c in ("forbidden_axiom", "ok"):',
        "d6.canaries-and-rehash",
    ),
    (
        "manifest-path-opened-unread",
        '    if not proper_paths(["manifest.json", *listed_paths]):',
        "    if False:",
        "d1.manifest-path-not-opened",
    ),
    (
        "manifest-axioms-trusted",
        "    permitted_input = list(caller_axioms)",
        "    permitted_input = list(bundle_axioms)",
        "d4.axioms-and-forged-manifest",
    ),
    (
        "export-not-rehashed",
        "            sha256_hex(run_export.read_bytes()) != exp_sha_before",
        "            False",
        "d6.canaries-and-rehash",
    ),
    (
        "wrong-exit-code",
        '    return "verdict", record, 1',
        '    return "verdict", record, 0',
        "f2.exit-codes-all",
    ),
    (
        "http-non-loopback",
        '        if host not in ("127.0.0.1", "[::1]"):',
        "        if False:",
        "a1.url-bounds",
    ),
    (
        "key-in-argv",
        '    curl_argv = ["curl", "-q", "--config", "-"]',
        '    curl_argv = ["curl", "-q", "-H", f"Authorization: Bearer {settings.key}", "--config", "-"]',
        "b1.curl-invocation-config",
    ),
    (
        "env-leaked-to-curl",
        '    curl_env = {"PATH": os.environ.get("PATH", ""), "LC_ALL": "C"}',
        "    curl_env = dict(os.environ)",
        "b1.curl-invocation-config",
    ),
    (
        "bundle-used-before-sum",
        '        if not take_object_counts("archive", want_size, archive_sha, data):',
        "        if False:",
        "e2.fetch-id-rev-sha-agrees",
    ),
    (
        "hit-agree-skipped",
        "    # CTRL:hit-agree-skipped",
        "    return True",
        "e1.lookup-hit-miss-bad-bundle",
    ),
    (
        "entry-agree-skipped",
        "    # CTRL:entry-agree-skipped",
        "    return True",
        "e2.fetch-id-rev-sha-agrees",
    ),
    (
        "required-features-ignored",
        "        if rf:",
        "        if False:",
        "b3.redirects-statuses-features",
    ),
    (
        "sorry-axiom-allowed",
        '    return len(parts) == 1 and parts[0] == ("str", "sorryAx")',
        "    return False",
        "d4.axioms-and-forged-manifest",
    ),
    (
        "symlink-followed-in-dir",
        "                nofollow = os.O_NOFOLLOW",
        "                nofollow = 0",
        "d1.dir-rules-and-tamper",
    ),
    (
        "target-name-not-checked",
        "    # CTRL:target-name-not-checked",
        "    if target_idx is None: target_idx = 0",
        "d2.step1-causes-and-target",
    ),
    (
        "nanoda-missing-propext",
        '    if "propext" not in nanoda_axioms:',
        "    if False:",
        "d4.axioms-and-forged-manifest",
    ),
    (
        "hit-keys-not-checked",
        "    # CTRL:hit-keys-not-checked",
        "    return True",
        "e1.lookup-asked-keys",
    ),
    (
        "fetch-id-rev-unchecked",
        '            if entry_resp["id"] != target_arg or (rev_arg is not None and entry_resp["revision"] != rev_arg):',
        "            if False:",
        "e2.fetch-id-rev-match",
    ),
    (
        "cache-extra-entries-allowed",
        "        for ent in existing_entries:",
        "        for ent in []:",
        "a1.cache-dir-rules",
    ),
    (
        "cache-dir-no-chmod",
        "    # CTRL:cache-dir-no-chmod\n    os.chmod(path, 0o700)",
        "    # CTRL:cache-dir-no-chmod\n    pass",
        "c3.modes-and-key-secrecy",
    ),
    (
        "capath-missing",
        '            lines.append(\'capath = "none"\')',
        "            pass",
        "b1.curl-invocation-config",
    ),
    (
        "capath-dir-missing",
        "        # CTRL:capath-dir-missing\n        os.mkdir(none_dir, 0o700)\n        os.chmod(none_dir, 0o700)",
        "        # CTRL:capath-dir-missing\n        pass",
        "b1.curl-invocation-config",
    ),
    (
        "curl-detail-last-line",
        '        curl_lines = [ln for ln in lines if ln.startswith("curl: (")]',
        "        curl_lines = []",
        "b3.cut-silent-key-scrub",
    ),
    (
        "run-name-not-32hex",
        "        self.run_dir: Path = self.runs_dir / secrets.token_hex(16)",
        "        self.run_dir: Path = self.runs_dir / secrets.token_hex(8)",
        "c2.run-cleanup-and-sweep",
    ),
    (
        "run-sweep-nonhex",
        "            if not _RUN_DIR_RE.fullmatch(entry.name):",
        "            if False:",
        "c2.run-cleanup-and-sweep",
    ),
    (
        "plain-no-unchecked-header",
        '    lines.append("entry (unchecked):")',
        '    lines.append("entry:")',
        "f2.plain-output-safety",
    ),
    (
        "plain-no-sanitize",
        "    # CTRL:plain-no-sanitize",
        "    return text",
        "f2.plain-output-safety",
    ),
    (
        "plain-strip-invisible",
        '            out.append(f"<U+{ord(ch):04X}>")',
        "            pass",
        "f2.plain-output-safety",
    ),
    (
        "plain-wrong-spelling",
        '            # CTRL:plain-wrong-spelling\n            out.append(f"<U+{ord(ch):04X}>")',
        '            # CTRL:plain-wrong-spelling\n            out.append(f"U+{ord(ch):04X}")',
        "f2.plain-output-safety",
    ),
    (
        "plain-miss-interlinear",
        "    # CTRL:plain-miss-interlinear\n    (0xFFF9, 0xFFFB),",
        "    # CTRL:plain-miss-interlinear",
        "f2.plain-output-safety",
    ),
    (
        "manifest-open-then-reject",
        "        # CTRL:manifest-open-then-reject",
        "        (bundle_dir / listed_paths[0]).read_bytes() if listed_paths and (bundle_dir / listed_paths[0]).is_file() else None",
        "d1.manifest-path-not-opened",
    ),
    (
        "cache-link-rejected",
        "            st_cache = cache_dir.stat()",
        "            st_cache = cache_dir.lstat()",
        "a1.cache-dir-rules",
    ),
    (
        "cache-sub-link-allowed",
        "                est = ent.lstat()",
        "                est = ent.stat()",
        "a1.cache-dir-rules",
    ),
    (
        "d5-omit-export-on-fail",
        "            # CTRL:d5-omit-export-on-fail\n            export_info=export_info,",
        "            # CTRL:d5-omit-export-on-fail\n            export_info=None,",
        "d3.step3-and-d7-parallel",
    ),
    (
        "d6-first-look-rebaselines",
        "    # CTRL:d6-first-look-rebaselines",
        "    exp_sha_before = exp_sha_check",
        "d6.canaries-and-rehash",
    ),
    (
        "d6-first-look-runs-checkers",
        '        # CTRL:d6-first-look-runs-checkers\n        return fail_record(\n            ["export_failed"],\n            ["export digest changed before checkers"],\n            theorem=thm_text,\n            axioms_info=axioms_info,\n            export_info=export_info,\n        )',
        '        # CTRL:d6-first-look-runs-checkers\n        causes_d6.append("export_failed"); exp_sha_before = exp_sha_check',
        "d6.canaries-and-rehash",
    ),
    (
        "curl-detail-scrubs-whole-stderr",
        "    if secret_key and secret_key in chosen:",
        "    if secret_key and secret_key in text:",
        "b3.cut-silent-key-scrub",
    ),
    (
        "cache-walks-shards",
        "            # CTRL:cache-walks-shards",
        "            [os.chmod(p, 0o700) for p in self.objects_dir.iterdir() if p.is_dir()]",
        "c3.modes-and-key-secrecy",
    ),
]


def _case_index(seed: int) -> dict[str, Case]:
    all_c: list[Case] = [
        *cases_a.cases(),
        *cases_b.cases(),
        *cases_c.cases(),
        *cases_d.cases(),
        *cases_e.cases(),
        *cases_f.cases(),
        *generated.cases(seed, 4),
    ]
    return {c.name: c for c in all_c}


def _check_one(
    name: str,
    target: str,
    replacement: str,
    case: Case,
    src_text: str,
    certs: CertBundle,
) -> str:
    count = src_text.count(target)
    if count != 1:
        return f"control {name}: target matched {count} times in client.py (expected 1)"
    mutated = src_text.replace(target, replacement, 1)
    try:
        compile(mutated, f"mut_{name}.py", "exec")
    except SyntaxError as exc:
        return f"control {name}: invalid Python syntax after mutation: {exc}"
    with tempfile.TemporaryDirectory(prefix=f"u9-ctrl-{name}-") as td:
        root = Path(td)
        mut_bin = root / "mut_client.py"
        mut_bin.write_text(mutated, encoding="utf-8")
        mut_bin.chmod(0o755)
        try:
            case.fn(Ctx(fvapi=mut_bin, helper=None, home=root / "work", certs=certs))
        except AssertionError:
            # Caught by a contract assertion as required!
            return ""
        except Exception as exc:
            return f"control {name}: unexpected {type(exc).__name__} in {case.name} (not AssertionError): {exc}"
        return f"control {name} ESCAPED {case.name}!"


def verify(certs: CertBundle, seed: int = 9091) -> int:
    src_text = CLIENT_PATH.read_text(encoding="utf-8")
    idx = _case_index(seed)
    failures: list[str] = []
    with ThreadPoolExecutor(max_workers=4) as pool:
        futs = {
            pool.submit(_check_one, name, target, repl, idx[cname], src_text, certs): name
            for name, target, repl, cname in MUTATIONS
        }
        for fut in as_completed(futs):
            err = fut.result()
            if err:
                failures.append(err)
    if failures:
        raise AssertionError("escaped controls:\n" + "\n".join(sorted(failures)))
    return len(MUTATIONS)
