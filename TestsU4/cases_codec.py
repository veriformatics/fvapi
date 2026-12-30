"""P00–P25/J/S black-box cases; expectations from oracle.py only."""

from __future__ import annotations

import copy
import json
import random
from typing import Any

from TestsU4.image import Image
from TestsU4.oracle import (
    BOUNDS,
    CODE_FREE_ENTRY_BOUND,
    CURRENT,
    GENERIC,
    HISTORY_MAX_LEVEL,
    HISTORY_WIDTH,
    INDEXES,
    KINDS,
    MAX,
    P,
    RAW,
    SCHEMAS,
    SHA_ZERO,
    Array,
    Record,
    Scalar,
    blob,
    canonical,
    codec_current,
    codec_record,
    current,
    envelope,
    genesis,
    local_valid,
    nested_paths,
    record_bound,
    record_ref,
    reference,
    replaced,
    sample_payloads,
    schema_bound,
    sha,
    typed,
)
from TestsU4.transport import Case, Harness, check, equal


def code_free_bound(kind: str) -> int:
    return CODE_FREE_ENTRY_BOUND if kind == "entry-revision" else BOUNDS[kind]


def scalar_values(schema: Scalar) -> list[tuple[str, Any]]:
    if schema.name == "number":
        return [("low", schema.lo), ("high", schema.hi), ("below", schema.lo - 1),
                ("above", schema.hi + 1), ("bool", True), ("string", "1")]
    if schema.name == "bool":
        return [("false", False), ("true", True), ("integer", 0), ("null", None)]
    if schema.name == "enum":
        return [(f"literal-{i}", item) for i, item in enumerate(schema.values)] + [("unknown", "future-value"), ("null", None)]
    values: list[tuple[str, Any]] = [("empty", ""), ("nonstring", 1), ("null", None)]
    if schema.name in ("sha256", "id128", "profile_id", "digest"):
        good = {"sha256": "a" * 64, "id128": "a" * 32, "profile_id": "sha256:" + "a" * 64,
                "digest": "abcdefghijklmnop:" + "a" * 64}[schema.name]
        values += [("valid", good), ("uppercase", good.upper()), ("short", good[:-1]), ("long", good + "0"),
                   ("slash", good[:-1] + "/"), ("nul", good[:-1] + "\0")]
    else:
        char = "x"
        values += [("low", char * schema.lo), ("high", char * schema.hi), ("above", char * (schema.hi + 1)),
                   ("nul", "x\0x"), ("control", "x\x7fx"), ("space", " "), ("unicode", "é"),
                   ("nonbmp", "\U00010000")]
        if schema.name == "ident":
            values += [("one-digit", "9"), ("punct-start", ".x"), ("punct-end", "x-"),
                       ("interior", "x._-x"), ("uppercase", "X")]
        if schema.name == "token":
            values += [("punctuation", "A._~-9"), ("plus", "a+b"), ("slash", "a/b")]
        if schema.name == "label":
            values += [("visible-boundary", "!~"), ("space-interior", "a b")]
        if schema.name == "spdx":
            values += [("space-interior", "a b"), ("space-first", " a"), ("space-last", "a ")]
        if schema.name == "source":
            values += [("whitespace-only", " \t\r\n"), ("unicode-space", "\u00a0"),
                       ("multibyte-high", "é" * 32768), ("multibyte-above", "é" * 32768 + "x")]
    return values


def payload_case(ident: str, kind: str, payload: dict[str, Any], source: str = "P00/P06–P24") -> Case:
    data = canonical(envelope(kind, payload))
    expected = codec_record(data, kind)

    def run(harness: Harness) -> None:
        equal(harness.codec(["record", kind], data), expected, ident)

    return Case(ident, "T1", source, run)


def node_summary(sample: dict[str, Any], level: int, blocks: int) -> dict[str, Any]:
    """One-item segments. V00 checks this node alone, not the referenced objects."""
    capacity = HISTORY_WIDTH ** level
    kind = "history-node" if level else "segment"
    children = []
    for offset in range(0, blocks, capacity):
        count = min(capacity, blocks - offset)
        children.append({"first": offset + 1, "last": offset + count, "count": count, "blocks": count,
                         "object": record_ref(kind, str(offset).encode())})
    return {**sample, "level": level, "last": blocks, "count": blocks, "blocks": blocks, "children": children}


def second_height(h: Harness) -> None:
    # Actual addressed directories, without a 16,385-generation writer run.
    image = Image()
    stream = {"name": "authority"}
    edges = node_summary(sample_payloads()["history-node"], 0, 16385)["children"]
    before = image.directory(stream, edges[:-1])
    after = image.directory(stream, edges)
    for head, blocks, level in ((before, 16384, 1), (after, 16385, 2)):
        equal((head["count"], head["blocks"], head["level"]), (blocks, blocks, level), "minimal directory height")
        ref = head["root"]
        root = image.record(ref)
        equal(h.codec(["record", "history-node", "--ref", ref["sha256"], str(ref["bytes"])], image.read(ref)), {"ok": root})
    left, right = image.record(after["root"])["children"]
    equal(left["object"], before["root"], "old full level1 root retained as the left child")
    for level in (1, 0):
        node = image.record(right["object"])
        equal((node["level"], node["first"], node["last"], node["blocks"]), (level, 16385, 16385, 1), "new unary spine")
        equal(h.codec(["record", "history-node"], image.read(right["object"])), {"ok": node})
        right, = node["children"]
    equal(right, edges[-1], "new right spine ends at the appended descriptor")


def history_cases(samples: dict[str, dict[str, Any]]) -> list[Case]:
    source = "E-A83/P19/P20b/P24/V00"
    out = [Case("P-E-A83-history-16384-to-16385", "T1", source, second_height)]

    def add(ident: str, kind: str, p: dict[str, Any], *, valid: bool) -> None:
        expected = {"ok": p} if valid else {"error": {"tag": "corrupt", "stage": "payload"}}
        equal(codec_record(canonical(envelope(kind, p)), kind), expected, ident)
        out.append(payload_case("P-E-A83-" + ident, kind, p, source))

    old = genesis()
    old["compatibility"]["history"] = "append1024-v1"
    add("generation-old-history", "generation", old, valid=False)
    for width in (129, 1024, 1025):
        # Summaries, ordering and references valid: width is the only defect.
        add(f"leaf-{width}", "history-node", node_summary(samples["history-node"], 0, width), valid=False)
    for level in (7, 8):
        add(f"unary-level-{level}", "history-node", node_summary(samples["history-node"], level, 1), valid=level == 7)
    for level in range(HISTORY_MAX_LEVEL + 1):
        # Both ends of each minimal-height interval; the final one stops at P00b MAX.
        for blocks in (1 if not level else HISTORY_WIDTH ** level + 1, min(MAX, HISTORY_WIDTH ** (level + 1))):
            node = node_summary(samples["history-node"], level, blocks)
            add(f"node-{blocks}", "history-node", node, valid=True)
            head = {"root": reference("history-node", node), "count": blocks, "blocks": blocks, "level": level}
            checkpoint = {**samples["index-checkpoint"], "source": {"operation": blocks, "authority": head}}
            add(f"head-{blocks}", "index-checkpoint", checkpoint, valid=True)
            if blocks == MAX:
                add("head-level-8", "index-checkpoint", replaced(checkpoint, ("source", "authority", "level"), 8), valid=False)
    return out


def _variants(samples: dict[str, dict[str, Any]]) -> list[tuple[str, str, dict[str, Any]]]:
    result: list[tuple[str, str, dict[str, Any]]] = []
    for state in ("queued", "being_proved", "added", "declined"):
        p = copy.deepcopy(samples["row-revision"])
        p["state"] = state
        if state == "added":
            p["entry"] = {"id": "synthetic", "revision": 1}
        if state == "declined":
            p["reason"] = "done"
        result.append((f"row-state-{state}", "row-revision", p))
    for state in ("active", "released", "expired", "closed"):
        p = copy.deepcopy(samples["row-attempt"])
        p["state"] = state
        if state != "active":
            p["ended_ms"] = 1
        result.append((f"attempt-state-{state}", "row-attempt", p))
    p = copy.deepcopy(samples["row-origin"])
    p.update(origin="miss", keys={"artifact_sha256": sha(RAW)})
    del p["statement"]
    result.append(("origin-miss", "row-origin", p))
    p = copy.deepcopy(samples["row-origin"])
    p.update(note="", idempotency_key="A._~-9", keys={"artifact_sha256": sha(RAW)})
    result.append(("origin-request-optionals", "row-origin", p))
    p = copy.deepcopy(samples["entry-revision"])
    p["checker"] = {"spec_id": "spec", "declaration": "Synthetic.check", "coverage": "partial"}
    result.append(("entry-checker", "entry-revision", p))
    for status in ("kernel_certificate", "compiled_evaluation", "failed"):
        p = copy.deepcopy(samples["answer"])
        verification: dict[str, Any] = {"status": status}
        if status == "kernel_certificate":
            verification["certificate"] = blob(RAW)
        p["result"] = {"operation": "check", "entry": {"id": "synthetic", "revision": 1}, "spec_id": "spec",
                       "input": blob(RAW), "output": typed("fvapi.check-output.v1"), "verdict": "reject",
                       "coverage": "partial", "verification": verification}
        result.append((f"check-{status}", "answer", p))
    for status in ("accept", "reject", "decline", "crash", "timeout"):
        p = copy.deepcopy(samples["evidence"])
        p["kernels"][0]["status"] = status
        if status == "decline":
            p["kernels"][0]["feature"] = blob(b"")
        result.append((f"kernel-{status}", "evidence", p))
    for route, mode in (("check", "bytes"), ("catalog", "none")):
        p = copy.deepcopy(samples["request-content"])
        p.update(route=route, body_mode=mode)
        if mode == "none":
            p["body"] = blob(b"")
        result.append((f"content-{mode}", "request-content", p))
    p = copy.deepcopy(samples["request-record"])
    p["retention"] = "content_free"
    del p["content"]
    result.append(("audit-content-free-seam", "request-record", p))
    for kind, member in (("title", "entry-revision"), ("claim", "entry-revision"), ("statement", "row-origin")):
        p = copy.deepcopy(samples[member])
        p[kind] = 'raw / " \\ \b\f\n\r\t\x00\x1f\x7f\u2028\u2029\ufeff\U0001f9ea'
        if kind == "statement":
            p[kind] = p[kind].replace("\0", "")
        result.append((f"canonical-escapes-{kind}", member, p))
    for index in INDEXES:
        p = copy.deepcopy(samples["index-checkpoint"])
        p["index"] = index
        result.append((f"checkpoint-{index}", "index-checkpoint", p))
    p = copy.deepcopy(samples["answer"])
    p["result"].update(outcome="hit", entry={"id": "synthetic", "revision": 1})
    result.append(("lookup-hit-entry", "answer", p))
    p = copy.deepcopy(samples["row-revision"])
    p["resolved"] = {"statement": "challenge", "request": record_ref("request-record")}
    result.append(("row-resolved", "row-revision", p))
    p = copy.deepcopy(samples["delivery-receipt"])
    p["answer"] = record_ref("answer")
    p["offered"].append(blob(b"certificate"))
    result.append(("delivery-archive-certificate", "delivery-receipt", p))
    p = copy.deepcopy(samples["entry-revision"])
    from TestsU4.oracle import target
    p["targets"] = [target(f"spec{i:03d}", i + 1) for i in range(256)]
    result.append(("entry-256-targets", "entry-revision", p))
    p = copy.deepcopy(samples["admission-receipt"])
    p["binding"]["targets"] = [target(f"spec{i:03d}", i + 1) for i in range(256)]
    p["evidence"]["count"] = 256
    result.append(("receipt-256-targets", "admission-receipt", p))
    p = copy.deepcopy(samples["segment"])
    p.update(last=1024, count=1024, items=[{**p["items"][0], "operation": i} for i in range(1, 1025)])
    result.append(("segment-1024-items", "segment", p))
    for width, level in ((128, 0), (1024, 1)):
        p = node_summary(samples["history-node"], level, width)
        result.append((f"history-{width}-descriptors", "history-node", p))
    p = copy.deepcopy(samples["index-chunk"])
    p.update(items=[{"entry": {"id": f"e{i:04d}", "revision": 1}, "record": record_ref("entry-revision")} for i in range(1024)])
    result.append(("index-1024-items", "index-chunk", p))
    return result


def checkpoint_hosts(samples: dict[str, dict[str, Any]], count: int) -> tuple[dict[str, Any], dict[str, Any]]:
    edge = {"first": 1, "last": count, "count": count, "blocks": 1, "object": record_ref("index-chunk")}
    leaf = {**samples["history-node"], "stream": {"name": "checkpoint", "index": "entries"},
            "first": 1, "last": count, "count": count, "blocks": 1, "children": [edge]}
    checkpoint = {**samples["index-checkpoint"],
                  "chunks": {"count": count, "blocks": 1, "level": 0, "root": reference("history-node", leaf)}}
    return leaf, checkpoint


def _relocated_chunk_cases(samples: dict[str, dict[str, Any]]) -> list[Case]:
    out: list[Case] = []
    for variant, count in ((False, 1), (True, 1024)):
        leaf, checkpoint = checkpoint_hosts(samples, count)
        prefix = "P-variant-index-1024-items" if variant else "P-index-chunk"
        for kind, p in (("history-node", leaf), ("index-checkpoint", checkpoint)):
            equal(codec_record(canonical(envelope(kind, p)), kind), {"ok": p}, "valid remap counterpart")
            out.append(payload_case(f"P-E-A56-host-{kind}-{count}-valid", kind, p, "E-A56/P19/P23/V00"))

        def add(suffix: str, kind: str, p: dict[str, Any], *, prefix: str = prefix) -> None:
            ident = f"{prefix}-{suffix}"
            stage = "generic_envelope" if suffix.endswith("-above") else "payload"
            equal(codec_record(canonical(envelope(kind, p)), kind), {"error": {"tag": "corrupt", "stage": stage}}, ident)
            out.append(payload_case(ident, kind, p))

        for field in ("first", "last"):
            path = ("children", 0, field)
            if variant:
                add(f"{field}-null", "history-node", replaced(leaf, path, None))
                continue
            missing = copy.deepcopy(leaf)
            del missing["children"][0][field]
            add(f"root-missing-{field}", "history-node", missing)
            for name, value in scalar_values(P):
                if value != leaf["children"][0][field]:
                    add(f"{field}-{name}", "history-node", replaced(leaf, path, value))
        if not variant:
            add("root-missing-source", "index-checkpoint", {key: v for key, v in checkpoint.items() if key != "source"})
        for path, schema, value in nested_paths(SCHEMAS["index-checkpoint"], checkpoint):
            if path[:1] != ("source",):
                continue
            slug = "-".join(path)
            if variant or isinstance(schema, Record):
                add(f"{slug}-null", "index-checkpoint", replaced(checkpoint, path, None))
            if isinstance(schema, Record):
                candidates: list[tuple[str, Any]] = [("extra", {**value, "unexpected": 0})]
                if not variant:
                    candidates += [(f"missing-{key}", {k: v for k, v in value.items() if k != key}) for key in schema.required]
                    candidates += [(f"optional-null-{key}", {**value, key: None}) for key in schema.optional]
            elif not variant and isinstance(schema, Scalar):
                candidates = [(name, v) for name, v in scalar_values(schema) if v != value]
            else:
                candidates = []
            for name, candidate in candidates:
                add(f"{slug}-{name}", "index-checkpoint", replaced(checkpoint, path, candidate))
    return out


def wide_entry() -> dict[str, Any]:
    p = copy.deepcopy(sample_payloads()["entry-revision"])
    p["title"] = chr(0) * 256
    p["claim"] = chr(0) * 1024
    p["subject"]["name"] = chr(0) * 256
    p["targets"] = [{"spec_id": f"a{i:03d}" + "x" * 124, "statement_digest": "sd1:" + sha(str(i).encode()),
                     "module": chr(34) * 1024, "declaration": chr(92) * 1024} for i in range(256)]
    return p


def cases() -> list[Case]:
    samples = sample_payloads()
    out: list[Case] = [payload_case("P-entry-revision-wide-over-1mib", "entry-revision", wide_entry(), "P00f/P06/P25")]

    for kind in KINDS:
        p = samples[kind]
        out.append(payload_case(f"P-{kind}-valid", kind, p))
        for path, schema, value in nested_paths(SCHEMAS[kind], p):
            slug = "-".join(map(str, path)) or "root"
            if isinstance(schema, Record):
                extra = copy.deepcopy(value)
                extra["unexpected"] = 0
                out.append(payload_case(f"P-{kind}-{slug}-extra", kind, replaced(p, path, extra)))
                for key in schema.required:
                    missing = copy.deepcopy(value)
                    del missing[key]
                    out.append(payload_case(f"P-{kind}-{slug}-missing-{key}", kind, replaced(p, path, missing)))
                for key in schema.optional:
                    with_null = {**copy.deepcopy(value), key: None}
                    out.append(payload_case(f"P-{kind}-{slug}-optional-null-{key}", kind, replaced(p, path, with_null)))
                out.append(payload_case(f"P-{kind}-{slug}-null", kind, replaced(p, path, None)))
            elif isinstance(schema, Scalar):
                for name, candidate in scalar_values(schema):
                    if candidate != value:
                        out.append(payload_case(f"P-{kind}-{slug}-{name}", kind, replaced(p, path, candidate)))
            elif isinstance(schema, Array):
                candidates = [("empty", []), ("null", None)]
                if value:
                    candidates.append(("too-many", [value[0]] * (schema.hi + 1)))
                for name, candidate in candidates:
                    if candidate != value:
                        out.append(payload_case(f"P-{kind}-{slug}-{name}", kind, replaced(p, path, candidate)))
    for label, kind, p in _variants(samples):
        out.append(payload_case(f"P-variant-{label}", kind, p))
        for path, schema, value in nested_paths(SCHEMAS[kind], p):
            slug = "-".join(map(str, path)) or "root"
            out.append(payload_case(f"P-variant-{label}-{slug}-null", kind, replaced(p, path, None)))
            if isinstance(schema, Record):
                out.append(payload_case(f"P-variant-{label}-{slug}-extra", kind,
                                        replaced(p, path, {**value, "unexpected": 0})))
    out.extend(_relocated_chunk_cases(samples))
    out.extend(history_cases(samples))

    def raw_case(ident: str, data: bytes, expected_kind: str = "row-origin", *, ref: dict[str, Any] | None = None) -> None:
        expected = codec_record(data, expected_kind, ref)
        argv = ["record", expected_kind]
        if ref is not None:
            argv += ["--ref", ref["sha256"], str(ref["bytes"])]
        out.append(Case(ident, "T1", "P01/P04/J1–J4", lambda h, a=argv, d=data, e=expected: equal(h.codec(a, d), e, ident)))

    base = envelope("row-origin", samples["row-origin"])
    base_bytes = canonical(base)
    for field in GENERIC.required:
        missing = copy.deepcopy(base)
        del missing[field]
        raw_case(f"R-envelope-missing-{field}", canonical(missing))
        for name, value in (("null", None), ("array", []), ("bool", False), ("number", 0)):
            mixed = {**base, field: value}
            raw_case(f"R-envelope-{field}-{name}", canonical(mixed))
    raw_case("R-envelope-extra", canonical({**base, "extra": 1}))
    for label, data in (
        ("empty", b""), ("binary", RAW), ("trailing-lf", base_bytes + b"\n"),
        ("leading-space", b" " + base_bytes), ("bom", b"\xef\xbb\xbf" + base_bytes),
        ("duplicate-header", base_bytes[:-1] + b',"version":1}'),
        ("reordered-header", b'{"kind":"row-origin","format":"fvapi.store.v1",' + base_bytes.split(b'"payload":', 1)[1].join([b'"payload":', b''])),
        ("negative-zero", base_bytes.replace(b'"created_ms":0', b'"created_ms":-0')),
        ("fraction", base_bytes.replace(b'"created_ms":0', b'"created_ms":0.0')),
        ("exponent", base_bytes.replace(b'"created_ms":0', b'"created_ms":0e0')),
        ("escaped-key", base_bytes.replace(b'"statement"', b'"statem\\u0065nt"')),
        ("slash-escape", base_bytes.replace(b'"True', b'"True')),
        ("invalid-utf8", base_bytes.replace(b"example", b"\xc0\xaf")),
        ("lone-surrogate", base_bytes.replace(b"example", b"\\ud800")),
    ):
        if data != base_bytes:
            raw_case(f"R-bytes-{label}", data)
    declaration_cases = [
        ("format", {"format": "future.store.v1"}), ("kind", {"kind": "future-kind"}),
        ("version", {"version": 2}), ("feature", {"requires": ["a", "z"]}),
        ("format-before-kind-version-feature", {"format": "future", "kind": "future", "version": 2, "requires": ["a"]}),
        ("kind-before-version-feature", {"kind": "future", "version": 2, "requires": ["a"]}),
        ("version-before-feature", {"version": 2, "requires": ["a"]}),
        ("first-feature", {"requires": ["a", "b"]}),
        ("bad-requires-order", {"requires": ["z", "a"]}), ("duplicate-feature", {"requires": ["a", "a"]}),
        ("invalid-feature-ident", {"requires": ["Upper"]}), ("zero-version", {"version": 0}),
        ("unknown-format-bad-payload-type", {"format": "future", "payload": []}),
        ("unknown-feature-bad-known-payload", {"requires": ["a"], "payload": {}}),
        ("wrong-kind-unsupported-version", {"kind": "generation", "version": 2}),
        ("wrong-supported-kind", {"kind": "generation"}),
    ]
    for label, change in declaration_cases:
        raw_case(f"R-precedence-{label}", canonical({**base, **change}))
    exact_ref = {"kind": "row-origin", **blob(base_bytes)}
    raw_case("R-ref-valid", base_bytes, ref=exact_ref)
    raw_case("R-ref-length-before-unsupported", canonical({**base, "format": "future"}), ref=exact_ref)
    bad_digest = {**exact_ref, "sha256": SHA_ZERO}
    raw_case("R-ref-digest-before-content", base_bytes, ref=bad_digest)
    wrong_length = {**exact_ref, "bytes": len(base_bytes) + 1, "sha256": SHA_ZERO}
    raw_case("R-ref-length-before-digest", base_bytes, ref=wrong_length)
    for label, data in (("empty", b""), ("binary", RAW), ("nul", b"\x00"), ("non-json", b"not JSON"),
                        ("invalid-utf8", b"\xff\xfe"), ("json-spaces", b" {\"z\": 1} \n"),
                        ("large", bytes(range(256)) * 257)):
        expected = {"ok": blob(data)}
        out.append(Case(f"B-{label}-raw", "T1", "P04b/P05/S", lambda h, d=data, e=expected: equal(h.codec(["blob", sha(d), str(len(d))], d), e)))
        for defect in ("length", "digest"):
            digest = sha(data) if defect == "length" else SHA_ZERO
            size = len(data) + 1 if defect == "length" else len(data)
            expected_error = {"error": {"tag": "corrupt", "stage": defect}}
            out.append(Case(f"B-{label}-{defect}", "T1", "P04a", lambda h, d=data, a=["blob", digest, str(size)], e=expected_error: equal(h.codec(a, d), e)))

    c = current(record_ref("generation", b"x"), 0)
    current_values: list[tuple[str, Any]] = [("valid-shape", c), ("null", None), ("array", [])]
    for key in CURRENT.required:
        missing = copy.deepcopy(c)
        del missing[key]
        current_values.append((f"missing-{key}", missing))
    current_values += [("extra-store-id", {**c, "store_id": "0" * 32}), ("unknown-format", {**c, "format": "future"}),
                       ("negative-number", {**c, "number": -1}), ("max-number", {**c, "number": MAX}),
                       ("overflow-number", {**c, "number": MAX + 1}), ("wrong-ref-kind", {**c, "generation": record_ref("challenge")})]
    for label, value in current_values:
        data = canonical(value)
        out.append(Case(f"C-current-{label}", "T1", "P02/CurrentExact", lambda h, d=data: equal(h.codec(["current"], d), codec_current(d))))
    for label, data in (("lf", canonical(c) + b"\n"), ("duplicate", canonical(c)[:-1] + b',"number":0}')):
        out.append(Case(f"C-current-{label}", "T1", "P02", lambda h, d=data: equal(h.codec(["current"], d), codec_current(d))))

    def generated(h: Harness) -> None:
        rng = random.Random(0xF4A001)
        alphabet = ["a", "é", "\x00", "\x1f", "\x7f", " ", "\U00010000", "", "/", "\\", '"']
        for _ in range(96):
            kind = rng.choice(KINDS)
            p = copy.deepcopy(samples[kind])
            if kind == "entry-revision":
                p["title"] = "x" + "".join(rng.choices(alphabet, k=rng.randrange(20)))
                p["revision"] = rng.choice([1, 2, MAX])
            elif kind == "row-attempt":
                p["claimed_ms"] = rng.randrange(100)
                p["expires_ms"] = p["claimed_ms"] + rng.randrange(100)
            elif kind == "row-origin":
                p["statement"] = "x" + "".join(rng.choices(alphabet[0:2] + alphabet[4:], k=rng.randrange(20)))
                p["note"] = "".join(rng.choices(alphabet, k=rng.randrange(20)))
            data = canonical(envelope(kind, p))
            check(len(data) <= code_free_bound(kind), f"P25 conservative bound {kind}")
            equal(h.codec(["record", kind, "--ref", sha(data), str(len(data))], data), codec_record(data, kind, {"kind": kind, **blob(data)}))
    out.append(Case("P-generated-canonical-addresses-seed-f4a001-n96", "T1", "P00f/P04/P25/J4/S", generated))

    def golden(h: Harness) -> None:
        generation = genesis()
        data = canonical(envelope("generation", generation))
        equal(len(data), 1124, "genesis byte count")
        equal(sha(data), "df85dfbabba39368359ec48762e64f06f4c1cd8c2159cbc904234fa4616567f7", "genesis address")
        control = canonical(current(reference("generation", generation), 0))
        equal(len(control), 170, "CURRENT byte count")
        equal(sha(control), "9a570bc35535000c958788d4893d00a4b32c338e032c3d6eb23c8414008caf4e", "CURRENT byte digest")
        equal(sha(RAW), "712450d3c4a79eea9509e75dc1dacdeff58034df538536cfae2da882bd8a0c50", "binary control digest")
        equal(h.codec(["record", "generation", "--ref", sha(data), str(len(data))], data), {"ok": generation})
        equal(h.codec(["current"], control), {"ok": current(reference("generation", generation), 0)})
        equal(h.codec(["blob", sha(RAW), "3"], RAW), {"ok": blob(RAW)})
    out.append(Case("G-exact-genesis-current-binary", "T6", "P05/P05a", golden))
    return out


def oracle_controls() -> None:
    samples = sample_payloads()
    equal(set(samples), set(KINDS), "kind coverage")
    equal({kind: record_bound(kind) for kind in KINDS}, BOUNDS, "P00f schema-derived complete-envelope P25 bounds")
    equal(schema_bound(CURRENT), 197, "P02 derived CURRENT bound")
    wide = wide_entry()
    check(local_valid("entry-revision", wide), "complete wide fixture obeys supported local schema")
    wide_bytes = canonical(envelope("entry-revision", wide))
    check(1048576 < len(wide_bytes) <= CODE_FREE_ENTRY_BOUND, "record schema permits over 1MiB without an arbitrary byte cap")
    for kind, p in samples.items():
        check(local_valid(kind, p), f"valid oracle sample {kind}")
        equal(codec_record(canonical(envelope(kind, p)), kind), {"ok": p}, f"oracle codec {kind}")
        check(len(canonical(envelope(kind, p))) <= code_free_bound(kind), f"bound {kind}")
    for _, kind, p in _variants(samples):
        check(local_valid(kind, p), f"variant {kind}")
    equal(canonical({"\U00010000": 1, "": 2}), b'{"\xee\x80\x80":2,"\xf0\x90\x80\x80":1}', "UTF-8 key order")
    equal(canonical("\x00\x7f/ "), b'"\\u0000\\u007f/\xe2\x80\xa8"', "J4 controls")
    equal(codec_record(canonical({**envelope("row-origin", {}), "requires": ["a"]}), "row-origin"),
          {"error": {"tag": "unsupported", "declaration": {"class": "feature", "value": "a"}}}, "unknown feature precedes payload")
    zero_receipt = copy.deepcopy(samples["delivery-receipt"])
    for ref in (*zero_receipt["offered"], zero_receipt["scope"], zero_receipt["policy"]):
        ref["bytes"] = 0
    equal(codec_record(canonical(envelope("delivery-receipt", zero_receipt)), "delivery-receipt"),
          {"ok": zero_receipt}, "A30 standalone BlobRef zero lengths preserve the exact payload; graph joins are separate")
    equal(len(canonical(envelope("generation", genesis()))), 1124, "fixture width")
    for code in list(range(128)) + [0x80, 0x7FF, 0x800, 0xD7FF, 0xE000, 0xFFFF, 0x10000, 0x10FFFF, 0x2028, 0x2029, 0xFDD0]:
        value = chr(code)
        expected = json.dumps(value, ensure_ascii=False).replace(chr(127), "\\u007f").encode("utf-8")
        equal(canonical(value), expected, "ASCII fast path + scalar/control canonical oracle")
