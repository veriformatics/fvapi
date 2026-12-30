"""Named test cases for U8 sections B1 and B2."""
from __future__ import annotations

import copy
from collections.abc import Iterator
from typing import Any

from TestsU8 import reference as ref
from TestsU8.probe import (
    Case,
    Env,
    J,
    Probe,
    assert_refused,
    h,
    make_bundle,
    make_manifest,
    make_target,
    same,
)


def _check_manifest(p: Probe, raw: bytes, expect_ok: bool, label: str) -> None:
    parsed = ref.read_manifest(raw)
    same(parsed is not None, expect_ok, f"reference mismatch on {label}")
    res = p.manifest(raw)
    if expect_ok:
        assert parsed is not None
        same(res, {"pieces": ref.export_pieces(parsed)}, f"manifest ok: {label}")
    else:
        assert_refused(res, f"manifest bad: {label}")


def _check_manifest_obj(p: Probe, obj: J, expect_ok: bool, label: str) -> None:
    _check_manifest(p, ref.canonical_json(obj), expect_ok, label)


def b1_baseline(env: Env) -> None:
    with env.open_probe() as p:
        _check_manifest_obj(p, make_manifest(full=False), True, "minimal")
        _check_manifest_obj(
            p,
            make_manifest(extra_files=[("A.lean", b"x"), ("B.lean", b"")], full=True),
            True,
            "full",
        )


def b1_noncanonical_ws_and_order(env: Env) -> None:
    m = make_manifest(extra_files=[("A.lean", b"x")], full=True)
    good = ref.canonical_json(m)
    ws_variants = [
        ("lead-space", b" " + good),
        ("trail-space", good + b" "),
        ("trail-lf", good + b"\n"),
        ("space-colon", good.replace(b":", b": ", 1)),
        ("space-comma", good.replace(b",", b", ", 1)),
        ("tab-inside", good.replace(b"{", b"{\t", 1)),
        ("bom", b"\xef\xbb\xbf" + good),
        ("trail-garbage", good + b"x"),
        ("invalid-utf8", good.replace(b"Demo Entry", b"Demo\xffEntry")),
    ]
    # Construct explicit raw JSON with two adjacent keys swapped at each depth
    def raw_swap_in(obj: Any, path: tuple[Any, ...]) -> bytes:
        if not path:
            assert isinstance(obj, dict) and len(obj) >= 2
            keys = sorted(obj.keys(), key=lambda k: k.encode("utf-8"))
            keys[0], keys[1] = keys[1], keys[0]
            return b"{" + b",".join(ref.canonical_json(k) + b":" + ref.canonical_json(obj[k]) for k in keys) + b"}"
        head, *rest = path
        if isinstance(obj, dict):
            keys = sorted(obj.keys(), key=lambda k: k.encode("utf-8"))
            parts = []
            for k in keys:
                val_b = raw_swap_in(obj[k], tuple(rest)) if k == head else ref.canonical_json(obj[k])
                parts.append(ref.canonical_json(k) + b":" + val_b)
            return b"{" + b",".join(parts) + b"}"
        assert isinstance(obj, list)
        parts = []
        for i, item in enumerate(obj):
            parts.append(raw_swap_in(item, tuple(rest)) if i == head else ref.canonical_json(item))
        return b"[" + b",".join(parts) + b"]"

    depths: list[tuple[str, tuple[Any, ...]]] = [
        ("root", ()),
        ("entry", ("entry",)),
        ("subject", ("entry", "subject")),
        ("target", ("entry", "targets", 0)),
        ("checker", ("entry", "checker")),
        ("code", ("entry", "code")),
        ("code-fn", ("entry", "code", "functions", 0)),
        ("file", ("files", 0)),
        ("proof", ("proofs", 0)),
        ("export", ("exports", 0)),
        ("third-party", ("third_party", 0)),
    ]
    with env.open_probe() as p:
        for label, raw in ws_variants:
            _check_manifest(p, raw, False, label)
        for label, path in depths:
            _check_manifest(p, raw_swap_in(m, path), False, f"order-{label}")
        for label, raw in [("arr-root", b"[]"), ("null-root", b"null"), ("str-root", b'"a"'), ("int-root", b"0")]:
            _check_manifest(p, raw, False, label)


def b1_escapes_and_ints(env: Env) -> None:
    # Valid canonical escapes & raw UTF-8 in text fields
    m_esc = make_manifest()
    m_esc["entry"]["title"] = '\x00\x08\x09\x0a\x0c\x0d\x0b\x1f\x7f"\\/\u00e9\U0001f600'
    good_esc = ref.canonical_json(m_esc)

    m_base = make_manifest()
    m_base["entry"]["title"] = "a/b"
    base_raw = ref.canonical_json(m_base)

    bad_raws: list[tuple[str, bytes]] = [
        ("esc-slash", base_raw.replace(b'"a/b"', b'"a\\/b"')),
        ("esc-ascii-u", base_raw.replace(b'"a/b"', b'"\\u0061/b"')),
        ("esc-lf-u", base_raw.replace(b'"a/b"', b'"a\\u000ab"')),
        ("esc-bs-u", base_raw.replace(b'"a/b"', b'"a\\u0008b"')),
        ("esc-ff-u", base_raw.replace(b'"a/b"', b'"a\\u000cb"')),
        ("esc-cr-u", base_raw.replace(b'"a/b"', b'"a\\u000db"')),
        ("esc-tab-u", base_raw.replace(b'"a/b"', b'"a\\u0009b"')),
        ("esc-upper-0B", base_raw.replace(b'"a/b"', b'"a\\u000Bb"')),
        ("esc-upper-7F", base_raw.replace(b'"a/b"', b'"a\\u007Fb"')),
        ("raw-del", base_raw.replace(b'"a/b"', b'"a\x7fb"')),
        ("surrogate-pair-esc", base_raw.replace(b'"a/b"', b'"\\ud83d\\ude00"')),
        ("lone-surrogate", base_raw.replace(b'"a/b"', b'"\\ud800"')),
        ("raw-ctrl", base_raw.replace(b'"a/b"', b'"a\x01b"')),
        ("int-lead-zero", base_raw.replace(b'"revision":1', b'"revision":01')),
        ("int-plus", base_raw.replace(b'"revision":1', b'"revision":+1')),
        ("int-float", base_raw.replace(b'"revision":1', b'"revision":1.0')),
        ("int-exp", base_raw.replace(b'"revision":1', b'"revision":1e0')),
        ("int-exp-upper", base_raw.replace(b'"revision":1', b'"revision":1E0')),
        ("int-neg-zero", base_raw.replace(b'"export":0', b'"export":-0')),
        ("int-over-max", base_raw.replace(b'"revision":1', b'"revision":9007199254740992')),
    ]
    with env.open_probe() as p:
        _check_manifest(p, good_esc, True, "canonical-escapes-utf8")
        for label, raw in bad_raws:
            _check_manifest(p, raw, False, label)


def b1_duplicate_keys(env: Env) -> None:
    m = make_manifest(extra_files=[("A.lean", b"x")], full=True)

    def raw_dup_in(obj: Any, path: tuple[Any, ...], alias: bool) -> bytes:
        if not path:
            assert isinstance(obj, dict)
            keys = sorted(obj.keys(), key=lambda k: k.encode("utf-8"))
            k0 = keys[0]
            dup_k = (f'"\\u{ord(k0[0]):04x}' + k0[1:] + '"').encode("ascii") if alias else ref.canonical_json(k0)
            parts = [dup_k + b":" + ref.canonical_json(obj[k0])]
            for k in keys:
                parts.append(ref.canonical_json(k) + b":" + ref.canonical_json(obj[k]))
            return b"{" + b",".join(parts) + b"}"
        head, *rest = path
        if isinstance(obj, dict):
            keys = sorted(obj.keys(), key=lambda k: k.encode("utf-8"))
            return b"{" + b",".join(
                ref.canonical_json(k) + b":" + (raw_dup_in(obj[k], tuple(rest), alias) if k == head else ref.canonical_json(obj[k]))
                for k in keys
            ) + b"}"
        assert isinstance(obj, list)
        return b"[" + b",".join(
            raw_dup_in(item, tuple(rest), alias) if i == head else ref.canonical_json(item)
            for i, item in enumerate(obj)
        ) + b"]"

    depths: list[tuple[str, tuple[Any, ...]]] = [
        ("root", ()), ("entry", ("entry",)), ("subject", ("entry", "subject")),
        ("target", ("entry", "targets", 0)), ("checker", ("entry", "checker")),
        ("code", ("entry", "code")), ("code-fn", ("entry", "code", "functions", 0)),
        ("file", ("files", 0)), ("proof", ("proofs", 0)),
        ("export", ("exports", 0)), ("third-party", ("third_party", 0)),
    ]
    with env.open_probe() as p:
        for label, path in depths:
            _check_manifest(p, raw_dup_in(m, path, False), False, f"dup-{label}")
            _check_manifest(p, raw_dup_in(m, path, True), False, f"dup-alias-{label}")


def _set_at(obj: Any, path: tuple[Any, ...], value: Any, *, delete: bool = False) -> Any:
    cp = copy.deepcopy(obj)
    cur = cp
    for k in path[:-1]:
        cur = cur[k]
    if delete:
        del cur[path[-1]]
    else:
        cur[path[-1]] = value
    return cp


def b1_missing_members(env: Env) -> None:
    m = make_manifest(extra_files=[("A.lean", b"x")], full=True)
    required_paths: list[tuple[str, tuple[Any, ...]]] = [
        ("format", ("format",)), ("entry", ("entry",)), ("files", ("files",)),
        ("profile", ("profile",)), ("proofs", ("proofs",)), ("exports", ("exports",)),
        ("entry.id", ("entry", "id")), ("entry.revision", ("entry", "revision")),
        ("entry.title", ("entry", "title")), ("entry.kind", ("entry", "kind")),
        ("entry.claim", ("entry", "claim")), ("entry.subject", ("entry", "subject")),
        ("entry.targets", ("entry", "targets")), ("entry.toolchain", ("entry", "toolchain")),
        ("entry.licence_spdx", ("entry", "licence_spdx")), ("entry.terms", ("entry", "terms")),
        ("subject.name", ("entry", "subject", "name")),
        ("target.spec_id", ("entry", "targets", 0, "spec_id")),
        ("target.statement_digest", ("entry", "targets", 0, "statement_digest")),
        ("target.module", ("entry", "targets", 0, "module")),
        ("target.declaration", ("entry", "targets", 0, "declaration")),
        ("checker.spec_id", ("entry", "checker", "spec_id")),
        ("checker.declaration", ("entry", "checker", "declaration")),
        ("checker.coverage", ("entry", "checker", "coverage")),
        ("code.imports", ("entry", "code", "imports")),
        ("code.data_bytes", ("entry", "code", "data_bytes")),
        ("code.functions", ("entry", "code", "functions")),
        ("code.fn.fingerprint", ("entry", "code", "functions", 0, "fingerprint")),
        ("code.fn.things", ("entry", "code", "functions", 0, "things")),
        ("file.path", ("files", 0, "path")),
        ("file.bytes", ("files", 0, "bytes")),
        ("file.sha256", ("files", 0, "sha256")),
        ("proof.axioms", ("proofs", 0, "axioms")),
        ("proof.export", ("proofs", 0, "export")),
        ("export.axioms", ("exports", 0, "axioms")),
        ("export.bytes", ("exports", 0, "bytes")),
        ("export.pieces", ("exports", 0, "pieces")),
        ("export.sha256", ("exports", 0, "sha256")),
        ("tp.path", ("third_party", 0, "path")),
        ("tp.licence_spdx", ("third_party", 0, "licence_spdx")),
        ("tp.source", ("third_party", 0, "source")),
    ]
    with env.open_probe() as p:
        for label, path in required_paths:
            _check_manifest_obj(p, _set_at(m, path, None, delete=True), False, f"missing-{label}")


def b1_wrong_types_and_nulls(env: Env) -> None:
    m = make_manifest(extra_files=[("A.lean", b"x")], full=True)
    # Wrong types for every field (including bool-as-int trap!)
    wrong_vals: list[tuple[str, tuple[Any, ...], Any]] = [
        ("format-int", ("format",), 1),
        ("profile-null", ("profile",), None),
        ("entry-arr", ("entry",), []),
        ("files-obj", ("files",), {}),
        ("proofs-obj", ("proofs",), {}),
        ("exports-obj", ("exports",), {}),
        ("tp-null", ("third_party",), None),
        ("tp-obj", ("third_party",), {}),
        ("entry.id-int", ("entry", "id"), 1),
        ("entry.revision-bool", ("entry", "revision"), True),
        ("entry.revision-str", ("entry", "revision"), "1"),
        ("entry.title-int", ("entry", "title"), 1),
        ("entry.kind-int", ("entry", "kind"), 1),
        ("entry.claim-arr", ("entry", "claim"), []),
        ("entry.subject-str", ("entry", "subject"), "s"),
        ("entry.targets-obj", ("entry", "targets"), {}),
        ("entry.targets0-str", ("entry", "targets", 0), "t"),
        ("entry.toolchain-bool", ("entry", "toolchain"), False),
        ("entry.licence-int", ("entry", "licence_spdx"), 0),
        ("entry.terms-null", ("entry", "terms"), None),
        ("entry.checker-null", ("entry", "checker"), None),
        ("entry.code-null", ("entry", "code"), None),
        ("subject.name-int", ("entry", "subject", "name"), 1),
        ("subject.art-null", ("entry", "subject", "artifact_sha256"), None),
        ("target.spec-int", ("entry", "targets", 0, "spec_id"), 1),
        ("target.digest-int", ("entry", "targets", 0, "statement_digest"), 1),
        ("target.mod-null", ("entry", "targets", 0, "module"), None),
        ("target.decl-arr", ("entry", "targets", 0, "declaration"), []),
        ("checker.spec-int", ("entry", "checker", "spec_id"), 1),
        ("checker.decl-int", ("entry", "checker", "declaration"), 1),
        ("checker.cov-bool", ("entry", "checker", "coverage"), True),
        ("code.imports-bool", ("entry", "code", "imports"), False),
        ("code.data-bool", ("entry", "code", "data_bytes"), True),
        ("code.segments-null", ("entry", "code", "segments"), None),
        ("code.start-null", ("entry", "code", "start"), None),
        ("code.start-bool", ("entry", "code", "start"), True),
        ("code.call_ctors-null", ("entry", "code", "call_ctors"), None),
        ("code.relocs-null", ("entry", "code", "apply_data_relocs"), None),
        ("code.init-null", ("entry", "code", "initialize"), None),
        ("code.fns-obj", ("entry", "code", "functions"), {}),
        ("code.fn0-str", ("entry", "code", "functions", 0), "f"),
        ("code.fn.name-null", ("entry", "code", "functions", 0, "name"), None),
        ("code.fn.fp-int", ("entry", "code", "functions", 0, "fingerprint"), 1),
        ("code.fn.things-int", ("entry", "code", "functions", 0, "things"), 1),
        ("file0-str", ("files", 0), "A.lean"),
        ("file.path-int", ("files", 0, "path"), 1),
        ("file.bytes-bool", ("files", 0, "bytes"), True),
        ("file.sha-int", ("files", 0, "sha256"), 1),
        ("proof0-str", ("proofs", 0), "p"),
        ("proof.axioms-str", ("proofs", 0, "axioms"), "propext"),
        ("proof.axioms0-int", ("proofs", 0, "axioms", 0), 1),
        ("proof.export-bool", ("proofs", 0, "export"), False),
        ("proof.export-str", ("proofs", 0, "export"), "0"),
        ("export0-str", ("exports", 0), "x"),
        ("export.axioms-obj", ("exports", 0, "axioms"), {}),
        ("export.axioms0-int", ("exports", 0, "axioms", 0), 1),
        ("export.bytes-bool", ("exports", 0, "bytes"), True),
        ("export.pieces-str", ("exports", 0, "pieces"), h("x")),
        ("export.pieces0-int", ("exports", 0, "pieces", 0), 1),
        ("export.sha-int", ("exports", 0, "sha256"), 1),
        ("tp0-str", ("third_party", 0), "A.lean"),
        ("tp.path-int", ("third_party", 0, "path"), 1),
        ("tp.spdx-int", ("third_party", 0, "licence_spdx"), 1),
        ("tp.source-int", ("third_party", 0, "source"), 1),
    ]
    with env.open_probe() as p:
        for label, path, val in wrong_vals:
            _check_manifest_obj(p, _set_at(m, path, val), False, label)


def b1_unknown_members(env: Env) -> None:
    m = make_manifest(extra_files=[("A.lean", b"x")], full=True)
    extra_sites: list[tuple[str, tuple[Any, ...], str, Any]] = [
        ("root", (), "extra", 1),
        ("entry", ("entry",), "extra", 1),
        ("entry-has_checker", ("entry",), "has_checker", True),
        ("entry-admitted_ms", ("entry",), "admitted_ms", 0),
        ("entry-bundle", ("entry",), "bundle", {"packed_bytes": 1, "path": "/v1/bundles/" + "0" * 64, "sha256": "0" * 64, "unpacked_bytes": 1}),
        ("subject", ("entry", "subject"), "extra", 1),
        ("target", ("entry", "targets", 0), "extra", 1),
        ("checker", ("entry", "checker"), "extra", 1),
        ("code", ("entry", "code"), "extra", 1),
        ("code-fn", ("entry", "code", "functions", 0), "extra", 1),
        ("file", ("files", 0), "extra", 1),
        ("proof", ("proofs", 0), "extra", 1),
        ("export", ("exports", 0), "extra", 1),
        ("third-party", ("third_party", 0), "extra", 1),
    ]
    with env.open_probe() as p:
        for label, path, key, val in extra_sites:
            _check_manifest_obj(p, _set_at(m, (*path, key), val), False, f"unknown-{label}")


def b1_scalar_bounds(env: Env) -> None:
    m = make_manifest(extra_files=[("A.lean", b"x")], full=True)
    utf8_256 = "\U0001f600" * 64  # 256 UTF-8 bytes
    utf8_257 = utf8_256 + "a"
    cases: list[tuple[str, tuple[Any, ...], Any, bool]] = [
        ("format-v2", ("format",), "fvapi.bundle.v2", False),
        ("format-empty", ("format",), "", False),
        ("profile-63", ("profile",), "sha256:" + "a" * 63, False),
        ("profile-65", ("profile",), "sha256:" + "a" * 65, False),
        ("profile-upper", ("profile",), "sha256:" + "A" * 64, False),
        ("profile-tag", ("profile",), "sha512:" + "a" * 64, False),
        ("id-1", ("entry", "id"), "a", True),
        ("id-1-digit", ("entry", "id"), "0", True),
        ("id-128", ("entry", "id"), "a" + "._-" * 42 + "z", True),
        ("id-0", ("entry", "id"), "", False),
        ("id-129", ("entry", "id"), "a" * 129, False),
        ("id-upper", ("entry", "id"), "A", False),
        ("id-lead-dot", ("entry", "id"), ".a", False),
        ("id-trail-dash", ("entry", "id"), "a-", False),
        ("id-trail-under", ("entry", "id"), "a_", False),
        ("rev-1", ("entry", "revision"), 1, True),
        ("rev-max", ("entry", "revision"), ref.MAX_INT, True),
        ("rev-0", ("entry", "revision"), 0, False),
        ("rev-neg", ("entry", "revision"), -1, False),
        ("title-1", ("entry", "title"), "a", True),
        ("title-256", ("entry", "title"), utf8_256, True),
        ("title-0", ("entry", "title"), "", False),
        ("title-257", ("entry", "title"), utf8_257, False),
        ("kind-other-ident", ("entry", "kind"), "custom.kind", True),
        ("kind-bad", ("entry", "kind"), "BadKind", False),
        ("claim-1", ("entry", "claim"), "a", True),
        ("claim-1024", ("entry", "claim"), "a" * 1024, True),
        ("claim-0", ("entry", "claim"), "", False),
        ("claim-1025", ("entry", "claim"), "a" * 1025, False),
        ("subj-1", ("entry", "subject", "name"), "a", True),
        ("subj-256", ("entry", "subject", "name"), "a" * 256, True),
        ("subj-0", ("entry", "subject", "name"), "", False),
        ("subj-257", ("entry", "subject", "name"), "a" * 257, False),
        ("art-63", ("entry", "subject", "artifact_sha256"), "a" * 63, False),
        ("art-65", ("entry", "subject", "artifact_sha256"), "a" * 65, False),
        ("art-upper", ("entry", "subject", "artifact_sha256"), "A" * 64, False),
        ("art-nonhex", ("entry", "subject", "artifact_sha256"), "g" * 64, False),
        ("digest-tag1", ("entry", "targets", 0, "statement_digest"), "a:" + "0" * 64, True),
        ("digest-tag16", ("entry", "targets", 0, "statement_digest"), "a" * 16 + ":" + "0" * 64, True),
        ("digest-tag0", ("entry", "targets", 0, "statement_digest"), ":" + "0" * 64, False),
        ("digest-tag17", ("entry", "targets", 0, "statement_digest"), "a" * 17 + ":" + "0" * 64, False),
        ("digest-tag-upper", ("entry", "targets", 0, "statement_digest"), "SD1:" + "0" * 64, False),
        ("digest-hash-63", ("entry", "targets", 0, "statement_digest"), "sd1:" + "0" * 63, False),
        ("mod-1", ("entry", "targets", 0, "module"), "a", True),
        ("mod-space-utf8", ("entry", "targets", 0, "module"), "A.b \u00e9~", True),
        ("mod-1024", ("entry", "targets", 0, "module"), "a" * 1024, True),
        ("mod-0", ("entry", "targets", 0, "module"), "", False),
        ("mod-1025", ("entry", "targets", 0, "module"), "a" * 1025, False),
        ("mod-nul", ("entry", "targets", 0, "module"), "a\x00b", False),
        ("mod-0x1f", ("entry", "targets", 0, "module"), "a\x1fb", False),
        ("mod-del", ("entry", "targets", 0, "module"), "a\x7fb", False),
        ("decl-0", ("entry", "targets", 0, "declaration"), "", False),
        ("decl-1025", ("entry", "targets", 0, "declaration"), "a" * 1025, False),
        ("toolchain-1", ("entry", "toolchain"), "!", True),
        ("toolchain-256", ("entry", "toolchain"), "~" * 256, True),
        ("toolchain-0", ("entry", "toolchain"), "", False),
        ("toolchain-257", ("entry", "toolchain"), "a" * 257, False),
        ("toolchain-space", ("entry", "toolchain"), "a b", False),
        ("toolchain-del", ("entry", "toolchain"), "a\x7f", False),
        ("toolchain-utf8", ("entry", "toolchain"), "a\u00e9", False),
        ("spdx-1", ("entry", "licence_spdx"), "A", True),
        ("spdx-256", ("entry", "licence_spdx"), "A" * 256, True),
        ("spdx-0", ("entry", "licence_spdx"), "", False),
        ("spdx-257", ("entry", "licence_spdx"), "A" * 257, False),
        ("spdx-lead-space", ("entry", "licence_spdx"), " MIT", False),
        ("spdx-trail-space", ("entry", "licence_spdx"), "MIT ", False),
        ("spdx-only-space", ("entry", "licence_spdx"), " ", False),
        ("spdx-tab", ("entry", "licence_spdx"), "A\tB", False),
        ("spdx-utf8", ("entry", "licence_spdx"), "MIT-\u00e9", False),
        ("terms-1", ("entry", "terms"), "x", True),
        ("terms-1024", ("entry", "terms"), "x" * 1024, True),
        ("terms-0", ("entry", "terms"), "", False),
        ("terms-1025", ("entry", "terms"), "x" * 1025, False),
        ("cov-partial", ("entry", "checker", "coverage"), "partial", True),
        ("cov-bad", ("entry", "checker", "coverage"), "Full", False),
        ("code-imp-0", ("entry", "code", "imports"), 0, True),
        ("code-imp-max", ("entry", "code", "imports"), ref.MAX_INT, True),
        ("code-imp-neg", ("entry", "code", "imports"), -1, False),
        ("code-seg-1", ("entry", "code", "segments"), "1", True),
        ("code-seg-1024", ("entry", "code", "segments"), "1" * 1024, True),
        ("code-seg-0", ("entry", "code", "segments"), "", False),
        ("code-seg-1025", ("entry", "code", "segments"), "1" * 1025, False),
        ("code-start-neg", ("entry", "code", "start"), -1, False),
        ("code-fn-name-1", ("entry", "code", "functions", 0, "name"), "f", True),
        ("code-fn-name-256", ("entry", "code", "functions", 0, "name"), "f" * 256, True),
        ("code-fn-name-0", ("entry", "code", "functions", 0, "name"), "", False),
        ("code-fn-name-257", ("entry", "code", "functions", 0, "name"), "f" * 257, False),
        ("code-fn-things-2", ("entry", "code", "functions", 0, "things"), "f0", True),
        ("code-fn-things-3072", ("entry", "code", "functions", 0, "things"), "a" * 3072, True),
        ("code-fn-things-1", ("entry", "code", "functions", 0, "things"), "f", False),
        ("code-fn-things-3073", ("entry", "code", "functions", 0, "things"), "a" * 3073, False),
        ("file-bytes-0", ("files", 0, "bytes"), 0, True),
        ("file-bytes-max", ("files", 0, "bytes"), ref.MAX_INT, True),
        ("file-bytes-neg", ("files", 0, "bytes"), -1, False),
        ("file-sha-bad", ("files", 0, "sha256"), "A" * 64, False),
        ("tp-spdx-bad", ("third_party", 0, "licence_spdx"), " MIT", False),
        ("tp-src-1", ("third_party", 0, "source"), "x", True),
        ("tp-src-1024", ("third_party", 0, "source"), "x" * 1024, True),
        ("tp-src-0", ("third_party", 0, "source"), "", False),
        ("tp-src-1025", ("third_party", 0, "source"), "x" * 1025, False),
    ]
    with env.open_probe() as p:
        for label, path, val, ok in cases:
            _check_manifest_obj(p, _set_at(m, path, val), ok, label)


def b1_array_bounds(env: Env) -> None:
    with env.open_probe() as p:
        # targets + proofs + exports: 0 (bad), 256 (ok), 257 (bad), mismatch count (bad)
        m0 = make_manifest()
        m0["entry"]["targets"] = []
        m0["proofs"] = []
        _check_manifest_obj(p, m0, False, "targets-0")

        m256 = make_manifest()
        m256["entry"]["targets"] = [make_target(spec_id=f"s{i:03d}") for i in range(256)]
        m256["proofs"] = [{"axioms": [], "export": i} for i in range(256)]
        m256["exports"] = [{"axioms": [], "bytes": 1, "pieces": [h(f"p{i}")], "sha256": h(f"e{i}")} for i in range(256)]
        _check_manifest_obj(p, m256, True, "targets-proofs-exports-256")

        m257 = copy.deepcopy(m256)
        m257["entry"]["targets"].append(make_target(spec_id="s256"))
        m257["proofs"].append({"axioms": [], "export": 0})
        _check_manifest_obj(p, m257, False, "targets-proofs-257")

        m257e = copy.deepcopy(m256)
        m257e["exports"].append({"axioms": [], "bytes": 1, "pieces": [h("p256")], "sha256": h("e256")})
        _check_manifest_obj(p, m257e, False, "exports-257")

        m_mis = make_manifest()
        m_mis["entry"]["targets"] = [make_target(spec_id="s0"), make_target(spec_id="s1")]
        _check_manifest_obj(p, m_mis, False, "proofs-fewer-than-targets")
        m_mis2 = make_manifest()
        m_mis2["proofs"] = [{"axioms": [], "export": 0}, {"axioms": [], "export": 0}]
        _check_manifest_obj(p, m_mis2, False, "proofs-more-than-targets")

        m_e0 = make_manifest()
        m_e0["exports"] = []
        _check_manifest_obj(p, m_e0, False, "exports-0")

        # axioms: 256 ok, 257 bad (both proof and export)
        ax256 = [f"A{i:03d}" for i in range(256)]
        ax257 = [f"A{i:03d}" for i in range(257)]
        m_ax = make_manifest()
        m_ax["proofs"][0]["axioms"] = ax256
        m_ax["exports"][0]["axioms"] = ax256
        _check_manifest_obj(p, m_ax, True, "axioms-256")
        m_ax_p = copy.deepcopy(m_ax)
        m_ax_p["proofs"][0]["axioms"] = ax257
        _check_manifest_obj(p, m_ax_p, False, "proof-axioms-257")
        m_ax_e = copy.deepcopy(m_ax)
        m_ax_e["exports"][0]["axioms"] = ax257
        _check_manifest_obj(p, m_ax_e, False, "export-axioms-257")

        # code.functions: 0 bad, 32 ok, 33 bad
        m_c = make_manifest(full=True)
        m_c["entry"]["code"]["functions"] = []
        _check_manifest_obj(p, m_c, False, "code-fns-0")
        fn_item = {"fingerprint": f"cf1:{h('f')}", "things": "f0"}
        m_c["entry"]["code"]["functions"] = [fn_item] * 32
        _check_manifest_obj(p, m_c, True, "code-fns-32")
        m_c["entry"]["code"]["functions"] = [fn_item] * 33
        _check_manifest_obj(p, m_c, False, "code-fns-33")

        # files + third_party: 4095 ok, 4096 bad; third_party empty bad
        m_tp0 = make_manifest()
        m_tp0["third_party"] = []
        _check_manifest_obj(p, m_tp0, False, "third-party-0")

        fs4095 = [{"bytes": 0, "path": f"f{i:04d}", "sha256": ref.sha256_hex(b"")} for i in range(4095)]
        tp4095 = [{"licence_spdx": "MIT", "path": f"f{i:04d}", "source": "s"} for i in range(4095)]
        m_f = make_manifest()
        m_f["files"] = fs4095
        m_f["third_party"] = tp4095
        _check_manifest_obj(p, m_f, True, "files-and-tp-4095")
        m_f2 = copy.deepcopy(m_f)
        m_f2["files"].append({"bytes": 0, "path": "f4095", "sha256": ref.sha256_hex(b"")})
        _check_manifest_obj(p, m_f2, False, "files-4096")
        m_tp2 = copy.deepcopy(m_f)
        m_tp2["third_party"].append({"licence_spdx": "MIT", "path": "f4095", "source": "s"})
        _check_manifest_obj(p, m_tp2, False, "tp-4096")

        # pieces: 0 bad, 10000 ok, 10001 bad
        m_p0 = make_manifest()
        m_p0["exports"][0]["pieces"] = []
        _check_manifest_obj(p, m_p0, False, "pieces-0")
        m_p10k = make_manifest()
        m_p10k["exports"][0]["bytes"] = 10_000 * ref.PIECE_SIZE
        m_p10k["exports"][0]["pieces"] = [h("chunk")] * 10_000
        _check_manifest_obj(p, m_p10k, True, "pieces-10000")
        m_p10k1 = make_manifest()
        m_p10k1["exports"][0]["bytes"] = 10_000 * ref.PIECE_SIZE + 1
        m_p10k1["exports"][0]["pieces"] = [h("chunk")] * 10_001
        _check_manifest_obj(p, m_p10k1, False, "pieces-10001")


def b1_piece_counts_and_lookup(env: Env) -> None:
    p0, p1, p2 = h("p0"), h("p1"), h("p2")
    ps_table = [
        (0, [p0], False),
        (1, [p0], True),
        (1, [p0, p1], False),
        (ref.PIECE_SIZE, [p0], True),
        (ref.PIECE_SIZE, [p0, p1], False),
        (ref.PIECE_SIZE + 1, [p0], False),
        (ref.PIECE_SIZE + 1, [p0, p1], True),
        (ref.PIECE_SIZE + 1, [p0, p1, p2], False),
        (2 * ref.PIECE_SIZE, [p0], False),
        (2 * ref.PIECE_SIZE, [p0, p1], True),
        (2 * ref.PIECE_SIZE, [p0, p1, p2], False),
        (2 * ref.PIECE_SIZE + 1, [p0, p1], False),
        (2 * ref.PIECE_SIZE + 1, [p0, p1, p2], True),
    ]
    with env.open_probe() as p:
        for size, plist, ok in ps_table:
            m = make_manifest()
            m["exports"][0]["bytes"] = size
            m["exports"][0]["pieces"] = plist
            raw = ref.canonical_json(m)
            _check_manifest(p, raw, ok, f"bytes={size}-pieces={len(plist)}")
            if ok:
                for i, digest in enumerate(plist):
                    want = ref.piece_size(size, i, len(plist))
                    same(p.piece(raw, digest), want, f"piece lookup bytes={size} idx={i}")
                same(p.piece(raw, h("absent")), None, f"piece lookup absent bytes={size}")


def b1_ordering_rules(env: Env) -> None:
    with env.open_probe() as p:
        # Targets: valid tie-breaks at each of the 4 tuple fields
        ts_ok = [
            make_target("a", "d0", "M0", "D0"),
            make_target("a", "d0", "M0", "D1"),
            make_target("a", "d0", "M1", "D0"),
            make_target("a", "d1", "M0", "D0"),
            make_target("b", "d0", "M0", "D0"),
        ]
        # Ensure d0's hash < d1's hash for the tie-break test
        h_a, h_b = sorted([h("x0"), h("x1")])
        ts_ok[2]["statement_digest"] = "sd1:" + h_a
        ts_ok[0]["statement_digest"] = "sd1:" + h_a
        ts_ok[1]["statement_digest"] = "sd1:" + h_a
        ts_ok[3]["statement_digest"] = "sd1:" + h_b
        ts_ok[4]["statement_digest"] = "sd1:" + h_a
        m_t = make_manifest()
        m_t["entry"]["targets"] = ts_ok
        m_t["proofs"] = [{"axioms": [], "export": 0} for _ in ts_ok]
        _check_manifest_obj(p, m_t, True, "targets-tiebreaks")

        # Targets: out of order at each of the 4 fields + duplicate + byte-vs-locale
        bad_target_pairs = [
            ("spec-order", [make_target("b"), make_target("a")]),
            ("digest-order", [
                {**make_target("a"), "statement_digest": "sd1:" + h_b},
                {**make_target("a"), "statement_digest": "sd1:" + h_a},
            ]),
            ("module-order", [make_target("a", "d", "M2", "D"), make_target("a", "d", "M1", "D")]),
            ("module-locale", [make_target("a", "d", "a", "D"), make_target("a", "d", "B", "D")]),
            ("decl-order", [make_target("a", "d", "M", "D2"), make_target("a", "d", "M", "D1")]),
            ("dup-target", [make_target("a", "d", "M", "D"), make_target("a", "d", "M", "D")]),
        ]
        for label, pair in bad_target_pairs:
            mt = make_manifest()
            mt["entry"]["targets"] = pair
            mt["proofs"] = [{"axioms": [], "export": 0}, {"axioms": [], "export": 0}]
            _check_manifest_obj(p, mt, False, f"targets-{label}")

        # Axioms: byte order vs locale, out of order, duplicate (both proof and export)
        for where in ("proofs", "exports"):
            m_ok = make_manifest()
            m_ok[where][0]["axioms"] = ["B", "_", "a", "\u00e9"]
            _check_manifest_obj(p, m_ok, True, f"{where}-axioms-byte-order")
            for label, axs in [
                ("locale", ["a", "B"]),
                ("under", ["a", "_"]),
                ("reverse", ["b", "a"]),
                ("dup", ["a", "a"]),
            ]:
                mb = make_manifest()
                mb[where][0]["axioms"] = axs
                _check_manifest_obj(p, mb, False, f"{where}-axioms-{label}")

        # Exports: first-use order, reuse, skip, unused, out of range, duplicate sha256
        exps = [
            {"axioms": [], "bytes": 1, "pieces": [h(f"ep{i}")], "sha256": h(f"ex{i}")}
            for i in range(3)
        ]
        def with_proofs(ks: list[int], ex: list[J]) -> J:
            mx = make_manifest()
            mx["entry"]["targets"] = [make_target(spec_id=f"s{i}") for i in range(len(ks))]
            mx["proofs"] = [{"axioms": [], "export": k} for k in ks]
            mx["exports"] = copy.deepcopy(ex)
            return mx

        _check_manifest_obj(p, with_proofs([0, 1, 0, 2, 1], exps), True, "exports-first-use-reuse")
        _check_manifest_obj(p, with_proofs([1, 0], exps[:2]), False, "exports-start-at-1")
        _check_manifest_obj(p, with_proofs([0, 2, 1], exps), False, "exports-skip-place")
        _check_manifest_obj(p, with_proofs([0], exps[:2]), False, "exports-unused")
        _check_manifest_obj(p, with_proofs([0, 1], exps[:1]), False, "exports-oob")
        _check_manifest_obj(p, with_proofs([-1], exps[:1]), False, "exports-neg")
        dup_exps = copy.deepcopy(exps[:2])
        dup_exps[1]["sha256"] = dup_exps[0]["sha256"]
        _check_manifest_obj(p, with_proofs([0, 1], dup_exps), False, "exports-dup-sha")

        # Pieces: unsorted hashes allowed; repeated piece hash (same size) allowed
        m_pu = make_manifest()
        m_pu["exports"][0]["bytes"] = 2 * ref.PIECE_SIZE
        m_pu["exports"][0]["pieces"] = ["f" * 64, "0" * 64]
        _check_manifest_obj(p, m_pu, True, "pieces-unsorted")
        m_pr = make_manifest()
        m_pr["exports"][0]["bytes"] = 2 * ref.PIECE_SIZE
        m_pr["exports"][0]["pieces"] = ["a" * 64, "a" * 64]
        raw_pr = ref.canonical_json(m_pr)
        _check_manifest(p, raw_pr, True, "pieces-repeated-same-export")
        same(p.piece(raw_pr, "a" * 64), ref.PIECE_SIZE, "piece size repeated")

        # third_party: subset in order (ok), out of order, twice, absent path, manifest.json
        extra = [("a", b"1"), ("b", b"2"), ("c", b"3")]
        m_tp = make_manifest(extra_files=extra)
        m_tp["third_party"] = [
            {"licence_spdx": "MIT", "path": "a", "source": "s1"},
            {"licence_spdx": "MIT", "path": "c", "source": "s3"},
        ]
        _check_manifest_obj(p, m_tp, True, "tp-subset-order")
        for label, paths in [
            ("out-of-order", ["c", "a"]),
            ("twice", ["a", "a"]),
            ("absent", ["d"]),
            ("manifest", ["manifest.json"]),
        ]:
            mb = make_manifest(extra_files=extra)
            mb["third_party"] = [{"licence_spdx": "MIT", "path": x, "source": "s"} for x in paths]
            _check_manifest_obj(p, mb, False, f"tp-{label}")
        mb_empty = make_manifest(extra_files=[])
        mb_empty["third_party"] = [{"licence_spdx": "MIT", "path": "a", "source": "s"}]
        _check_manifest_obj(p, mb_empty, False, "tp-with-no-files")


def b1_max_manifest_size(env: Env) -> None:
    """Construct exact 4,194,304-byte valid manifest and exact 4,194,305-byte over-cap manifest."""
    piece_h = h("big-piece")
    # 7 exports: 6 of 10,000 pieces (~4,020,000 B) + 1 sized to land within 500 B of 4,194,304
    m = make_manifest()
    m["entry"]["targets"] = [make_target(spec_id=f"s{i}") for i in range(7)]
    m["proofs"] = [{"axioms": [], "export": i} for i in range(7)]
    m["exports"] = [
        {"axioms": [], "bytes": 10_000 * ref.PIECE_SIZE, "pieces": [piece_h] * 10_000, "sha256": h(f"big-e{i}")}
        for i in range(6)
    ]
    m["exports"].append({"axioms": [], "bytes": ref.PIECE_SIZE, "pieces": [piece_h], "sha256": h("big-e6")})
    m["entry"]["claim"] = "c"
    base_len = len(ref.canonical_json(m))
    # Each added piece adds 67 bytes (',"64hex"')
    need = ref.MAX_MANIFEST - base_len
    extra_pieces = (need - 200) // 67
    total_p6 = 1 + extra_pieces
    m["exports"][6]["bytes"] = total_p6 * ref.PIECE_SIZE
    m["exports"][6]["pieces"] = [piece_h] * total_p6
    cur_len = len(ref.canonical_json(m))
    pad = ref.MAX_MANIFEST - cur_len
    assert 1 <= pad <= 1020, f"unexpected claim pad {pad}"
    m["entry"]["claim"] = "c" * (1 + pad)
    raw_ok = ref.canonical_json(m)
    same(len(raw_ok), ref.MAX_MANIFEST, "exact max manifest size")

    m_over = copy.deepcopy(m)
    m_over["entry"]["claim"] = "c" * (2 + pad)
    raw_over = ref.canonical_json(m_over)
    same(len(raw_over), ref.MAX_MANIFEST + 1, "exact max+1 manifest size")

    with env.open_probe() as p:
        _check_manifest(p, raw_ok, True, "manifest-4194304")
        _check_manifest(p, raw_over, False, "manifest-4194305")


def b2_bundle_checks(env: Env) -> None:
    with env.open_probe() as p:
        # Valid manifest-only bundle
        arch0, man0, cont0 = make_bundle([])
        b0 = ref.read_bundle(arch0)
        assert b0 is not None
        same(
            p.bundle(arch0),
            {"files": [], "pieces": b0.pieces, "unpacked_bytes": len(cont0[0][1])},
            "b2 manifest-only",
        )

        # Valid multi-file bundle (0-byte file, binary file, nested file)
        extra = [("A.lean", b""), ("bin/data.bin", b"\x00\xff\x0a\x7f"), ("z.txt", b"hello")]
        arch1, man1, cont1 = make_bundle(extra, full=True)
        b1 = ref.read_bundle(arch1)
        assert b1 is not None
        same(b1.unpacked_bytes, len(cont1[0][1]) + 0 + 4 + 5, "b2 unpacked includes manifest")
        same(
            p.bundle(arch1),
            {"files": b1.files, "pieces": b1.pieces, "unpacked_bytes": b1.unpacked_bytes},
            "b2 multi-file",
        )

        # File MORE in archive than manifest says
        m_less = make_manifest(extra_files=[("A.lean", b"1")])
        arch_more = ref.write_archive([("manifest.json", ref.canonical_json(m_less)), ("A.lean", b"1"), ("B.lean", b"2")])
        assert_refused(p.bundle(arch_more), "b2 extra file in archive")

        # File LESS in archive than manifest says
        m_more = make_manifest(extra_files=[("A.lean", b"1"), ("B.lean", b"2")])
        arch_less = ref.write_archive([("manifest.json", ref.canonical_json(m_more)), ("A.lean", b"1")])
        assert_refused(p.bundle(arch_less), "b2 missing file in archive")

        # Manifest lists manifest.json in files
        m_self = make_manifest(extra_files=[("manifest.json", b"{}")])
        arch_self = ref.write_archive([("manifest.json", ref.canonical_json(m_self))])
        assert_refused(p.bundle(arch_self), "b2 manifest lists itself")

        # Other bytes (same size, different sha256)
        m_ob = make_manifest(extra_files=[("A.lean", b"1234")])
        arch_ob = ref.write_archive([("manifest.json", ref.canonical_json(m_ob)), ("A.lean", b"1235")])
        assert_refused(p.bundle(arch_ob), "b2 wrong bytes")

        # Other size (bytes field off by +1 and -1)
        for delta in (-1, 1):
            m_os = make_manifest(extra_files=[("A.lean", b"1234")])
            m_os["files"][0]["bytes"] = 4 + delta
            arch_os = ref.write_archive([("manifest.json", ref.canonical_json(m_os)), ("A.lean", b"1234")])
            assert_refused(p.bundle(arch_os), f"b2 wrong size delta={delta}")

        # Other path name
        m_op = make_manifest(extra_files=[("A.lean", b"1")])
        arch_op = ref.write_archive([("manifest.json", ref.canonical_json(m_op)), ("B.lean", b"1")])
        assert_refused(p.bundle(arch_op), "b2 wrong path")

        # Other order in manifest.files than archive order
        m_oo = make_manifest(extra_files=[("B.lean", b"2"), ("A.lean", b"1")])
        arch_oo = ref.write_archive([("manifest.json", ref.canonical_json(m_oo)), ("A.lean", b"1"), ("B.lean", b"2")])
        assert_refused(p.bundle(arch_oo), "b2 wrong order")

        # Bad manifest inside valid archive
        bad_m_arch = ref.write_archive([("manifest.json", b" " + ref.canonical_json(make_manifest()))])
        assert_refused(p.bundle(bad_m_arch), "b2 noncanonical manifest in valid archive")

        # Good manifest inside bad archive (nonzero padding)
        bad_pad = bytearray(arch1)
        bad_pad[-1025] = 1
        assert_refused(p.bundle(bytes(bad_pad)), "b2 bad archive with valid manifest")


def cases() -> Iterator[Case]:
    yield Case("b1.baseline", "B1", "minimal and full valid manifests", b1_baseline)
    yield Case("b1.noncanonical-ws-order", "B1/J4", "whitespace, BOM, invalid UTF-8, key order at every depth", b1_noncanonical_ws_and_order)
    yield Case("b1.escapes-and-ints", "B1/J2/J4", "non-canonical escapes, DEL, surrogates, integer spellings", b1_escapes_and_ints)
    yield Case("b1.duplicate-keys", "B1/J3", "duplicate keys (literal and escaped alias) at every depth", b1_duplicate_keys)
    yield Case("b1.missing-members", "B1", "every required member missing at every depth", b1_missing_members)
    yield Case("b1.wrong-types-nulls", "B1", "wrong type for every member and null for every optional", b1_wrong_types_and_nulls)
    yield Case("b1.unknown-members", "B1", "unknown member at every depth plus EntryRevision-only fields", b1_unknown_members)
    yield Case("b1.scalar-bounds", "B1", "both sides of every scalar grammar and length bound", b1_scalar_bounds)
    yield Case("b1.array-bounds", "B1", "both sides of every array cardinality bound", b1_array_bounds)
    yield Case("b1.piece-counts-lookup", "B1", "piece counts at 1, 4MiB, 4MiB+1, 8MiB, 8MiB+1 and piece lookup", b1_piece_counts_and_lookup)
    yield Case("b1.ordering-rules", "B1", "targets, axioms, exports, pieces, third_party order/dup/unused/skip", b1_ordering_rules)
    yield Case("b1.max-manifest-size", "B1", "exact 4,194,304-byte manifest accepted, 4,194,305 refused", b1_max_manifest_size)
    yield Case("b2.bundle-checks", "B2", "more/less/wrong bytes/size/path/order and packed/unpacked bytes", b2_bundle_checks)
