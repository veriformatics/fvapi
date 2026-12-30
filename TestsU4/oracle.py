"""Independent U4 tables-v1 oracle; stdlib only, no implementation imports."""

from __future__ import annotations

import copy
import hashlib
import json
import re
from dataclasses import dataclass, field
from itertools import pairwise
from typing import Any

MAX = 9007199254740991
HISTORY_WIDTH = 128
HISTORY_MAX_LEVEL = 7
HISTORY_FORMAT = "append128-v1"
KINDS = (
    "entry-revision", "row-origin", "row-revision", "row-attempt",
    "request-content", "request-record", "answer", "verification-profile",
    "challenge", "evidence", "admission-receipt", "delivery-receipt", "segment",
    "history-node", "index-chunk", "index-checkpoint", "generation",
)
INDEXES = ("entries", "entry-heads", "spec", "digest", "subject", "rows", "open-miss", "idempotency")
KERNELS = ("leanchecker", "leanchecker-paranoid", "lean4lean", "nanoda", "con-leche", "con-ron")
ROUTES = (
    "health", "me", "catalog", "entry", "lookup", "matches", "bundle", "check",
    "request", "rows", "changes", "row", "claim", "release", "decline", "resolve", "answers", "admit",
)
OUTCOMES = (
    "queued", "replay", "hit", "miss", "accept", "reject", "verification_failed",
    "row_updated", "admitted", "reference_issued", "unknown_entry", "no_checker",
    "unknown_row", "bad_transition", "idempotency_mismatch",
)
STATES = ("queued", "being_proved", "added", "declined")
BOUNDS = dict(zip(KINDS, (
    4201182, 816689, 447206, 28060, 28207, 29900, 31862, 36617, 29799,
    51241, 3514633, 37274, 1467521, 59033, 2426072, 28337, 31334,
), strict=True))
# E-A86 extends P06; keep the original ceiling on the code-free corpus.
CODE_FREE_ENTRY_BOUND = 3538982
STORE_ID = "0" * 32
FOUNDER = "founder"
RAW = b"\x00\xff\x0a"
SHA_ZERO = "0" * 64
TERMS = "provisional: internal evaluation only"


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def canonical(value: Any) -> bytes:
    """J4, including DEL, raw non-BMP scalars and UTF-8 key order."""
    if value is None:
        return b"null"
    if type(value) is bool:
        return b"true" if value else b"false"
    if type(value) is int:
        return str(value).encode("ascii")
    if isinstance(value, str):
        if value.isascii() and value.isprintable() and chr(34) not in value and chr(92) not in value:
            return b'"' + value.encode("ascii") + b'"'
        escapes = {8: b"\\b", 9: b"\\t", 10: b"\\n", 12: b"\\f", 13: b"\\r", 34: b'\\"', 92: b"\\\\"}
        parts = [b'"']
        for char in value:
            code = ord(char)
            if code in escapes:
                parts.append(escapes[code])
            elif code < 32 or code == 127:
                parts.append(f"\\u{code:04x}".encode("ascii"))
            else:
                parts.append(char.encode("utf-8"))
        return b"".join(parts) + b'"'
    if isinstance(value, list):
        return b"[" + b",".join(canonical(item) for item in value) + b"]"
    if isinstance(value, dict):
        keys = sorted(value, key=lambda key: key.encode("utf-8"))
        return b"{" + b",".join(canonical(key) + b":" + canonical(value[key]) for key in keys) + b"}"
    raise TypeError(type(value).__name__)


def valid_json(value: Any, depth: int = 0) -> bool:
    if value is None or type(value) is bool:
        return True
    if type(value) is int:
        return abs(value) <= MAX
    if isinstance(value, str):
        try:
            return len(value.encode("utf-8")) <= 65536
        except UnicodeEncodeError:
            return False
    if isinstance(value, (list, dict)):
        if depth >= 32:
            return False
        if isinstance(value, dict):
            return all(isinstance(key, str) and valid_json(key) and valid_json(item, depth + 1)
                       for key, item in value.items())
        return all(valid_json(item, depth + 1) for item in value)
    return False


def decode_json(data: bytes) -> Any:
    def pairs(items: list[tuple[str, Any]]) -> dict[str, Any]:
        result: dict[str, Any] = {}
        for key, value in items:
            if key in result:
                raise ValueError("duplicate key")
            result[key] = value
        return result

    def reject(_: str) -> Any:
        raise ValueError("noninteger")

    def integer(raw: str) -> int:
        if raw == "-0":
            raise ValueError("negative zero")
        value = int(raw)
        if abs(value) > MAX:
            raise ValueError("integer range")
        return value

    value = json.loads(data.decode("utf-8"), object_pairs_hook=pairs,
                       parse_int=integer, parse_float=reject, parse_constant=reject)
    if not valid_json(value):
        raise ValueError("outside J1")
    return value


def decode_canonical(data: bytes) -> Any:
    value = decode_json(data)
    if canonical(value) != data:
        raise ValueError("noncanonical")
    return value


@dataclass(frozen=True)
class Scalar:
    name: str
    lo: int = 0
    hi: int = 0
    values: tuple[Any, ...] = ()
    pattern: str = ""

    def accepts(self, value: Any) -> bool:
        if self.name == "number":
            return type(value) is int and self.lo <= value <= self.hi
        if self.name == "bool":
            return type(value) is bool
        if self.name == "enum":
            return type(value) is type(self.values[0]) and value in self.values
        if not isinstance(value, str):
            return False
        try:
            data = value.encode("utf-8")
        except UnicodeEncodeError:
            return False
        if not self.lo <= len(data) <= self.hi:
            return False
        if self.pattern and re.fullmatch(self.pattern, value, re.ASCII) is None:
            return False
        if self.name == "source":
            return "\0" not in value and any(char not in " \t\r\n" for char in value)
        if self.name == "lean_name":
            return all(ord(char) >= 32 and ord(char) != 127 for char in value)
        if self.name == "spdx":
            return not value.startswith(" ") and not value.endswith(" ")
        return True


@dataclass(frozen=True)
class Array:
    item: Any
    lo: int = 0
    hi: int = 1024


@dataclass(frozen=True)
class Record:
    required: dict[str, Any]
    optional: dict[str, Any] = field(default_factory=dict)


@dataclass(frozen=True)
class Union:
    choices: tuple[Any, ...]


N = Scalar("number", 0, MAX)
P = Scalar("number", 1, MAX)
BOOL = Scalar("bool")
IDENT = Scalar("ident", 1, 128, pattern=r"[a-z0-9](?:[a-z0-9._-]*[a-z0-9])?")
TOKEN = Scalar("token", 1, 128, pattern=r"[A-Za-z0-9._~-]+")
LABEL = Scalar("label", 1, 256, pattern=r"[\x21-\x7e]+")
SPDX = Scalar("spdx", 1, 256, pattern=r"[\x20-\x7e]+")
SOURCE = Scalar("source", 1, 65536)
LEAN_NAME = Scalar("lean_name", 1, 1024)
SHA = Scalar("sha256", 64, 64, pattern=r"[0-9a-f]{64}")
ID = Scalar("id128", 32, 32, pattern=r"[0-9a-f]{32}")
PROFILE_ID = Scalar("profile_id", 71, 71, pattern=r"sha256:[0-9a-f]{64}")
DIGEST = Scalar("digest", 66, 81, pattern=r"[a-z0-9]{1,16}:[0-9a-f]{64}")


def text(lo: int, hi: int) -> Scalar:
    return Scalar("text", lo, hi)


def enum(*values: Any) -> Scalar:
    return Scalar("enum", values=values)


def literal(value: Any) -> Scalar:
    return enum(value)


def rec(kind: str) -> Record:
    return Record({"kind": literal(kind), "sha256": SHA, "bytes": P})


BLOB = Record({"sha256": SHA, "bytes": N})
ENTRY = Record({"id": IDENT, "revision": P})
KEYS = Record({}, {"spec_id": IDENT, "artifact_sha256": SHA, "statement_digest": DIGEST})
SUBJECT = Record({"name": text(1, 256)}, {"artifact_sha256": SHA})
TARGET = Record({"spec_id": IDENT, "statement_digest": DIGEST, "module": LEAN_NAME, "declaration": LEAN_NAME})
CHECKER = Record({"spec_id": IDENT, "declaration": LEAN_NAME, "coverage": enum("full", "partial")})
CODE_FUNCTION = Record({"fingerprint": DIGEST, "things": text(2, 3072)}, {"name": text(1, 256)})
CODE = Record({"imports": N, "data_bytes": N, "functions": Array(CODE_FUNCTION, 1, 32)},
              {"segments": text(1, 1024), "start": N, "call_ctors": N, "apply_data_relocs": N, "initialize": N})
TYPED = Record({"format": LABEL, "version": P, "blob": BLOB})
ACTOR = Record({"caller_id": TOKEN, "principal": TOKEN, "credential_id": TOKEN, "scope": BLOB, "policy": BLOB})
HEAD = Record({"count": N, "blocks": N}, {"root": rec("history-node"), "level": N})
BASIS = Record({"store_id": ID, "generation": N, "operation": N, "decision_operation": N, "catalog_revision": N})
PREFIX = Record({"operation": N, "authority": HEAD})
VIEW = Record({"covered_operation": N, "tail_count": N, "tail_bytes": N}, {"checkpoint": rec("index-checkpoint")})
STREAM = Union((
    Record({"name": enum("authority", "requests", "answers", "changes")}),
    Record({"name": literal("attempts"), "caller_id": TOKEN, "row": ID}),
    Record({"name": literal("evidence"), "entry": ENTRY}),
    Record({"name": literal("checkpoint"), "index": enum(*INDEXES)}),
))
VERIFICATION = Union((
    Record({"status": literal("kernel_certificate"), "certificate": BLOB}),
    Record({"status": enum("compiled_evaluation", "failed")}),
))
LOOKUP_RESULT = Record({"operation": literal("lookup"), "keys": KEYS, "outcome": enum("hit", "miss")}, {"entry": ENTRY})
CHECK_RESULT = Record({"operation": literal("check"), "entry": ENTRY, "spec_id": IDENT, "input": BLOB,
                       "output": TYPED, "verdict": enum("accept", "reject"), "coverage": enum("full", "partial"),
                       "verification": VERIFICATION})
KERNEL_RESULT = Record({"name": enum(*KERNELS), "status": enum("accept", "reject", "decline", "crash", "timeout"),
                        "wall_ms": N, "rc": Scalar("number", -(2**31), 2**31 - 1)}, {"feature": BLOB})
COMPARATOR_TARGETS = Record({"format": literal("fvapi.comparator-targets.v1"), "version": literal(1),
                             "targets": Array(text(1, 65536), 1, MAX)})
EXECUTION_IDENTITY = Record({"format": literal("fvapi.execution-identity.v1"), "version": literal(1), "profile_id": PROFILE_ID,
                             "build": Record({"label": LABEL, "binary": BLOB}), "runtime": BLOB,
                             "comparator": Record({"label": LABEL, "executable": BLOB, "source": BLOB,
                                                   "targets": Array(text(1, 65536), 1, MAX)})})
BINDING = Record({"subject": SUBJECT, "targets": Array(TARGET, 1, 256), "archive": BLOB, "unpacked_bytes": P})
COMPAT = Record({
    "format": literal("fvapi.store.write.v1"), "version": literal(1), "requires": Array(IDENT, 0, 0),
    "namespace": literal("sha256-v1"), "authority": literal("effects-v1"), "history": literal(HISTORY_FORMAT),
    "lock": literal("flock-v1"), "commit": literal("root-last-v1"),
})
INDEX_ITEMS = {
    "entries": Record({"entry": ENTRY, "record": rec("entry-revision")}),
    "entry-heads": Record({"entry": ENTRY, "record": rec("entry-revision")}),
    "spec": Record({"spec_id": IDENT, "entry": ENTRY}),
    "digest": Record({"statement_digest": DIGEST, "entry": ENTRY}),
    "subject": Record({"artifact_sha256": SHA, "entry": ENTRY}),
    "rows": Record({"caller_id": TOKEN, "id": ID, "record": rec("row-revision")}),
    "open-miss": Record({"caller_id": TOKEN, "keys": KEYS, "id": ID, "record": rec("row-revision")}),
    "idempotency": Record({"caller_id": TOKEN, "key": TOKEN, "origin": rec("row-origin"), "row": ID}),
}
EFFECT_FIELDS = {
    "request-created": ("request", "origin", "row"), "request-replay": ("request",),
    "lookup-hit": ("request", "answer", "receipt"), "lookup-miss-new": ("request", "answer", "origin", "row"),
    "lookup-miss-coalesce": ("request", "answer", "row"), "check-answer": ("request", "answer", "receipt"),
    "row-update": ("request", "row"), "admit": ("request", "entry", "receipt"),
    "issue-reference": ("receipt",), "semantic-failure": ("request",), "provision": ("descriptor",),
}
_EFFECT_REFS = {
    "request": rec("request-record"), "origin": rec("row-origin"), "row": rec("row-revision"),
    "answer": rec("answer"), "entry": rec("entry-revision"),
    "receipt": Union((rec("admission-receipt"), rec("delivery-receipt"))),
    "descriptor": Union((rec("challenge"), rec("verification-profile"))),
}
EFFECT = Union(tuple(Record({"operation": P, "generation": P, "command": literal(tag), "caller_id": TOKEN,
                            **{name: _EFFECT_REFS[name] for name in names}},
                           {"row": rec("row-revision")} if tag == "admit" else {})
                     for tag, names in EFFECT_FIELDS.items()))
EDGE = Record({"first": P, "last": P, "count": P, "blocks": P,
               "object": Union((rec("segment"), rec("index-chunk"), rec("history-node")))})


def attributed(required: dict[str, Any], optional: dict[str, Any] | None = None) -> Record:
    return Record({"caller_id": TOKEN, **required}, optional or {})


SCHEMAS = {
    "entry-revision": attributed({
        "id": IDENT, "revision": P, "title": text(1, 256), "entry_kind": IDENT, "claim": text(1, 1024),
        "subject": SUBJECT, "targets": Array(TARGET, 1, 256), "toolchain": LABEL, "licence_spdx": SPDX,
        "terms": text(1, 1024), "archive": BLOB, "unpacked_bytes": P, "admission": rec("admission-receipt"), "admitted_ms": N,
    }, {"checker": CHECKER, "code": CODE}),
    "row-origin": attributed({"id": ID, "origin": enum("request", "miss"), "keys": KEYS, "created_ms": N,
                               "request": rec("request-record")},
                              {"statement": SOURCE, "note": text(0, 65536), "idempotency_key": TOKEN}),
    "row-revision": attributed({"id": ID, "revision": P, "origin": rec("row-origin"), "state": enum(*STATES),
                                 "count": P, "attempts": HEAD, "attempt_count": N, "attempt_events": N, "seq": P, "updated_ms": N},
                                {"resolved": Record({"statement": SOURCE, "request": rec("request-record")}),
                                 "entry": ENTRY, "reason": text(1, 4096)}),
    "row-attempt": attributed({"row": ID, "number": P, "version": P, "event": P,
                                "state": enum("active", "released", "expired", "closed"), "claimed_ms": N, "expires_ms": N},
                               {"ended_ms": N}),
    "request-content": attributed({"route": enum(*ROUTES), "body_mode": enum("none", "json", "bytes"),
                                    "captures": BLOB, "query": BLOB, "body": BLOB}),
    "request-record": attributed({"principal": TOKEN, "credential_id": TOKEN, "scope": BLOB, "policy": BLOB,
                                   "route": enum(*ROUTES), "received_ms": N, "status": N, "outcome": enum(*OUTCOMES),
                                   "retention": enum("retained", "content_free")}, {"content": rec("request-content")}),
    "answer": attributed({"id": ID, "at_ms": N, "request": rec("request-record"), "basis": BASIS,
                           "result": Union((LOOKUP_RESULT, CHECK_RESULT))}),
    "verification-profile": attributed({
        "profile_id": PROFILE_ID, "profile": TYPED, "execution": TYPED,
        "build": Record({"label": LABEL, "binary": BLOB, "runtime": BLOB}),
        "comparator": Record({"label": LABEL, "executable": BLOB, "source": BLOB, "targets": TYPED}), "recorded_ms": N,
    }),
    "challenge": attributed({"format": LABEL, "version": P, "challenge": BLOB, "expected_source": BLOB,
                               "snapshot_sha256": SHA, "provenance": literal("founder_provisioned"), "provisioned_ms": N}),
    "evidence": attributed({"entry": ENTRY, "target": TARGET, "profile": rec("verification-profile"),
                             "challenge": rec("challenge"), "challenge_export": BLOB, "solution_export": BLOB,
                             "config": TYPED, "allowlist": TYPED, "report": TYPED,
                             "kernels": Array(KERNEL_RESULT, 1, 16), "at_ms": N}),
    "admission-receipt": attributed({"entry": ENTRY, "binding": BINDING, "challenge": rec("challenge"),
                                      "profile": rec("verification-profile"), "evidence": HEAD, "at_ms": N}),
    "delivery-receipt": attributed({"event": literal("reference_issued"), "request": rec("request-record"),
                                     "entry": ENTRY, "offered": Array(BLOB, 1, 2), "terms": text(1, 1024),
                                     "profile": rec("verification-profile"), "principal": TOKEN, "credential_id": TOKEN,
                                     "scope": BLOB, "policy": BLOB, "at_ms": N}, {"answer": rec("answer")}),
    "segment": attributed({"stream": STREAM, "generation": P, "first": P, "last": P, "count": P,
                            "items": Array(Union((EFFECT, *(rec(kind) for kind in KINDS))), 1, 1024)}),
    "history-node": attributed({"stream": STREAM, "level": N, "first": P, "last": P, "count": P,
                                 "blocks": P, "children": Array(EDGE, 1, HISTORY_WIDTH)}),
    "index-chunk": attributed({"index": enum(*INDEXES), "items": Array(Union(tuple(INDEX_ITEMS.values())), 1, 1024)}),
    "index-checkpoint": attributed({"index": enum(*INDEXES), "source": PREFIX, "chunks": HEAD}),
    "generation": attributed({"store_id": ID, "number": N, "compatibility": COMPAT,
                               "last_operation": N, "last_request": N, "last_answer": N, "last_change_seq": N,
                               "catalog_revision": N, "authority": HEAD, "requests": HEAD, "answers": HEAD, "changes": HEAD,
                               "views": Record(dict.fromkeys(INDEXES, VIEW)), "created_ms": N}, {"previous": rec("generation")}),
}
CURRENT = Record({"format": literal("fvapi.store.current.v1"), "generation": rec("generation"), "number": N})
GENERIC = Record({"format": LABEL, "kind": IDENT, "version": P, "requires": Array(IDENT, 0, 32), "payload": "object"})


def accepts(schema: Any, value: Any) -> bool:
    if isinstance(schema, Scalar):
        return schema.accepts(value)
    if isinstance(schema, Array):
        return isinstance(value, list) and schema.lo <= len(value) <= schema.hi and all(accepts(schema.item, item) for item in value)
    if isinstance(schema, Record):
        return (isinstance(value, dict) and schema.required.keys() <= value.keys()
                and value.keys() <= schema.required.keys() | schema.optional.keys()
                and all(accepts({**schema.required, **schema.optional}[key], item) for key, item in value.items()))
    if isinstance(schema, Union):
        return any(accepts(choice, value) for choice in schema.choices)
    if schema == "object":
        return isinstance(value, dict)
    raise TypeError(schema)


def schema_bound(schema: Any) -> int:
    if isinstance(schema, Scalar):
        if schema.name == "number":
            return max(len(str(schema.lo)), len(str(schema.hi)))
        if schema.name == "bool":
            return 5
        if schema.name == "enum":
            return max(len(canonical(value)) for value in schema.values)
        if schema.name in ("id128", "sha256", "profile_id"):
            return schema.hi + 2
        return 6 * schema.hi + 2
    if isinstance(schema, Array):
        return 2 + schema.hi * schema_bound(schema.item) + max(schema.hi - 1, 0)
    if isinstance(schema, Record):
        fields = {**schema.required, **schema.optional}
        return 2 + sum(len(canonical(key)) + 1 + schema_bound(value) for key, value in fields.items()) + max(len(fields) - 1, 0)
    if isinstance(schema, Union):
        return max(schema_bound(value) for value in schema.choices)
    raise TypeError("an unbounded generic object has no standalone finite bound")


def record_bound(kind: str) -> int:
    if kind == "index-chunk":
        # P21 couples each index literal with its own item shape.
        schema = SCHEMAS[kind]
        return max(schema_bound(Record({**GENERIC.required, "payload": Record({
            **schema.required, "index": literal(index), "items": Array(INDEX_ITEMS[index], 1, 1024),
        })})) for index in INDEXES)
    return schema_bound(Record({**GENERIC.required, "payload": SCHEMAS[kind]}))


def ordered(items: list[Any]) -> bool:
    return all(left < right for left, right in pairwise(items))


def target_key(target: dict[str, Any]) -> tuple[bytes, ...]:
    return tuple(target[key].encode("utf-8") for key in ("spec_id", "statement_digest", "module", "declaration"))


def keys_key(keys: dict[str, str]) -> tuple[tuple[int, bytes], ...]:
    return tuple((1, keys[key].encode("utf-8")) if key in keys else (0, b"")
                 for key in ("spec_id", "artifact_sha256", "statement_digest"))


def index_key(kind: str, item: dict[str, Any]) -> Any:
    if kind in ("entries", "entry-heads", "spec", "digest", "subject"):
        entry = item["entry"]
        suffix = (entry["id"].encode(), entry["revision"])
        if kind == "entry-heads":
            return suffix[:1]
        prefix = {"spec": "spec_id", "digest": "statement_digest", "subject": "artifact_sha256"}.get(kind)
        return ((item[prefix].encode(),) + suffix) if prefix else suffix
    if kind == "rows":
        return item["caller_id"].encode(), item["id"].encode()
    if kind == "open-miss":
        return item["caller_id"].encode(), keys_key(item["keys"])
    return item["caller_id"].encode(), item["key"].encode()


def head_valid(head: dict[str, Any]) -> bool:
    if head["count"] == 0 or head["blocks"] == 0:
        return head == {"count": 0, "blocks": 0}
    return ("root" in head and "level" in head and head["level"] <= HISTORY_MAX_LEVEL
            and head["blocks"] <= HISTORY_WIDTH ** (head["level"] + 1)
            and (head["level"] == 0 or head["blocks"] > HISTORY_WIDTH ** head["level"]))


def local_valid(kind: str, p: dict[str, Any]) -> bool:
    if not accepts(SCHEMAS[kind], p):
        return False
    if kind == "entry-revision":
        return p["archive"]["bytes"] > 0 and p["terms"] == TERMS and ordered([target_key(t) for t in p["targets"]])
    if kind == "row-origin":
        if p["origin"] == "request":
            return "statement" in p and set(p["keys"]) <= {"artifact_sha256"}
        return bool(p["keys"]) and not ({"statement", "note", "idempotency_key"} & p.keys())
    if kind == "row-revision":
        return (head_valid(p["attempts"]) and p["attempts"]["count"] == p["attempt_events"]
                and p["attempt_count"] <= p["attempt_events"]
                and (("entry" in p) == (p["state"] == "added"))
                and (("reason" in p) == (p["state"] == "declined")))
    if kind == "row-attempt":
        return (("ended_ms" in p) == (p["state"] != "active") and p["expires_ms"] >= p["claimed_ms"]
                and p.get("ended_ms", p["claimed_ms"]) >= p["claimed_ms"])
    if kind == "request-content":
        expected = "bytes" if p["route"] == "check" else "json" if p["route"] in {
            "lookup", "request", "claim", "release", "decline", "resolve", "admit"} else "none"
        return (p["body_mode"] == expected and (expected != "none" or p["body"]["bytes"] == 0)
                and (p["route"] != "check" or p["body"]["bytes"] <= 65536))
    if kind == "request-record":
        return (100 <= p["status"] <= 599 and (("content" in p) == (p["retention"] == "retained"))
                and audit_allowed(p["route"], p["status"], p["outcome"]))
    if kind == "answer":
        result = p["result"]
        if result["operation"] == "lookup":
            return bool(result["keys"]) and (("entry" in result) == (result["outcome"] == "hit"))
        return result["output"]["format"] == "fvapi.check-output.v1" and result["output"]["version"] == 1
    if kind == "verification-profile":
        return all(p[key]["format"] == fmt and p[key]["version"] == 1 for key, fmt in (
            ("profile", "fvapi.verification-profile"), ("execution", "fvapi.execution-identity.v1"))) and (
            p["comparator"]["targets"]["format"] == "fvapi.comparator-targets.v1"
            and p["comparator"]["targets"]["version"] == 1)
    if kind == "challenge":
        return p["snapshot_sha256"] == p["expected_source"]["sha256"]
    if kind == "evidence":
        return (len({k["name"] for k in p["kernels"]}) == len(p["kernels"])
                and all((("feature" in k) == (k["status"] == "decline")) for k in p["kernels"])
                and all(p[key]["format"] == fmt and p[key]["version"] == 1 for key, fmt in (
                    ("config", "fvapi.comparator-config.v1"), ("allowlist", "fvapi.axiom-allowlist.v1"),
                    ("report", "fvapi.replay-report.v1"))))
    if kind == "admission-receipt":
        return (p["binding"]["archive"]["bytes"] > 0 and ordered([target_key(t) for t in p["binding"]["targets"]])
                and head_valid(p["evidence"]) and p["evidence"]["count"] == len(p["binding"]["targets"]))
    if kind == "delivery-receipt":
        # E-A87 (steward consultant-123): a receipt record alone is locally valid with 1 or 2 offers,
        # with or without answer; event/C07 offer rules live in Image.validate and SerialOracle.
        return True
    if kind == "segment":
        if p["count"] != len(p["items"]) or p["last"] != p["first"] + p["count"] - 1:
            return False
        stream = p["stream"]["name"]
        if stream == "authority":
            return all(accepts(EFFECT, effect) and effect["generation"] == p["generation"]
                       and effect["operation"] == p["first"] + i for i, effect in enumerate(p["items"]))
        expected_kind = {"requests": "request-record", "answers": "answer", "changes": "row-revision",
                         "attempts": "row-attempt", "evidence": "evidence"}.get(stream)
        return expected_kind is not None and all(accepts(rec(expected_kind), item) for item in p["items"])
    if kind == "history-node":
        if p["level"] > HISTORY_MAX_LEVEL or p["blocks"] > HISTORY_WIDTH ** (p["level"] + 1):
            return False
        children = p["children"]
        child_kind = "history-node" if p["level"] > 0 else (
            "index-chunk" if p["stream"]["name"] == "checkpoint" else "segment")
        return (p["first"] == children[0]["first"] and p["last"] == children[-1]["last"]
                and sum(c["count"] for c in children) == p["count"]
                and sum(c["blocks"] for c in children) == p["blocks"]
                and all(c["object"]["kind"] == child_kind and c["last"] + 1 == c["first"] + c["count"] for c in children)
                and all(a["last"] + 1 == b["first"] for a, b in pairwise(children))
                and all(c["blocks"] == (1 if p["level"] == 0 else HISTORY_WIDTH ** p["level"]) for c in children[:-1])
                and (p["level"] != 0 or all(c["blocks"] == 1 for c in children))
                and p["last"] + 1 == p["first"] + p["count"])
    if kind == "index-chunk":
        return (all(accepts(INDEX_ITEMS[p["index"]], item) for item in p["items"])
                and ordered([index_key(p["index"], item) for item in p["items"]]))
    if kind == "index-checkpoint":
        return (head_valid(p["chunks"]) and head_valid(p["source"]["authority"])
                and p["source"]["operation"] == p["source"]["authority"]["count"])
    if kind == "generation":
        if any(not head_valid(p[name]) or p[name]["count"] != p[counter] for name, counter in (
            ("authority", "last_operation"), ("requests", "last_request"), ("answers", "last_answer"), ("changes", "last_change_seq"))):
            return False
        for view in p["views"].values():
            if view["covered_operation"] > p["last_operation"] or view["tail_count"] != p["last_operation"] - view["covered_operation"]:
                return False
            if "checkpoint" not in view and view["covered_operation"] != 0:
                return False
        if p["number"] == 0:
            return ("previous" not in p and all(p[key] == 0 for key in (
                "last_operation", "last_request", "last_answer", "last_change_seq", "catalog_revision"))
                and all(view == empty_view() for view in p["views"].values()))
        return "previous" in p and p["last_operation"] > 0
    return True


def audit_allowed(route: str, status: int, outcome: str) -> bool:
    allowed = {
        "request": {(202, "queued"), (202, "replay")}, "lookup": {(200, "hit"), (404, "miss")},
        "check": {(200, "accept"), (200, "reject"), (200, "verification_failed"),
                  (404, "unknown_entry"), (409, "no_checker"), (409, "unknown_entry")},
        "admit": {(200, "admitted")},
        **{route: {(200, "row_updated"), (404, "unknown_row"), (409, "bad_transition")}
           for route in ("claim", "release", "decline", "resolve")},
    }
    return (status, outcome) in allowed.get(route, set())


def error(tag: str, **fields: Any) -> dict[str, Any]:
    return {"tag": tag, **fields}


def codec_record(data: bytes, expected: str, reference: dict[str, Any] | None = None) -> dict[str, Any]:
    if reference is not None:
        if not accepts(rec(expected), reference):
            return {"error": error("corrupt", stage="reference")}
        if len(data) != reference["bytes"]:
            return {"error": error("corrupt", stage="length")}
        if sha(data) != reference["sha256"]:
            return {"error": error("corrupt", stage="digest")}
    try:
        env = decode_canonical(data)
    except (ValueError, RecursionError):
        return {"error": error("corrupt", stage="generic_envelope")}
    if not accepts(GENERIC, env) or not ordered([x.encode() for x in env["requires"]]):
        return {"error": error("corrupt", stage="generic_envelope")}
    for cls, value, supported in (("format", env["format"], env["format"] == "fvapi.store.v1"),
                                  ("kind", env["kind"], env["kind"] in KINDS),
                                  ("version", env["version"], env["version"] == 1)):
        if not supported:
            return {"error": error("unsupported", declaration={"class": cls, "value": value})}
    if env["requires"]:
        return {"error": error("unsupported", declaration={"class": "feature", "value": env["requires"][0]})}
    if env["kind"] != expected:
        return {"error": error("corrupt", stage="expected_kind")}
    if not local_valid(expected, env["payload"]):
        return {"error": error("corrupt", stage="payload")}
    return {"ok": env["payload"]}


def codec_current(data: bytes) -> dict[str, Any]:
    try:
        current = decode_canonical(data)
    except (ValueError, RecursionError):
        return {"error": error("corrupt", stage="current")}
    return {"ok": current} if accepts(CURRENT, current) else {"error": error("corrupt", stage="current")}


def envelope(kind: str, payload: dict[str, Any], **overrides: Any) -> dict[str, Any]:
    return {"format": "fvapi.store.v1", "kind": kind, "version": 1, "requires": [], "payload": payload, **overrides}


def blob(data: bytes) -> dict[str, Any]:
    return {"bytes": len(data), "sha256": sha(data)}


def reference(kind: str, value: dict[str, Any]) -> dict[str, Any]:
    return {"kind": kind, **blob(canonical(envelope(kind, value)))}


def record_ref(kind: str, data: bytes = RAW) -> dict[str, Any]:
    return {"kind": kind, **blob(data)}


def typed(fmt: str, data: bytes = RAW) -> dict[str, Any]:
    return {"format": fmt, "version": 1, "blob": blob(data)}


def empty_head() -> dict[str, int]:
    return {"count": 0, "blocks": 0}


def empty_view() -> dict[str, int]:
    return {"covered_operation": 0, "tail_count": 0, "tail_bytes": 0}


def compatibility() -> dict[str, Any]:
    return {"format": "fvapi.store.write.v1", "version": 1, "requires": [], "namespace": "sha256-v1",
            "authority": "effects-v1", "history": HISTORY_FORMAT, "lock": "flock-v1", "commit": "root-last-v1"}


def genesis(store_id: str = STORE_ID, founder: str = FOUNDER, created_ms: int = 0) -> dict[str, Any]:
    return {"caller_id": founder, "store_id": store_id, "number": 0, "compatibility": compatibility(),
            "last_operation": 0, "last_request": 0, "last_answer": 0, "last_change_seq": 0, "catalog_revision": 0,
            "authority": empty_head(), "requests": empty_head(), "answers": empty_head(), "changes": empty_head(),
            "views": {kind: empty_view() for kind in INDEXES}, "created_ms": created_ms}


def current(generation: dict[str, Any], number: int) -> dict[str, Any]:
    return {"format": "fvapi.store.current.v1", "generation": generation, "number": number}


def target(spec: str = "spec", ordinal: int = 1) -> dict[str, Any]:
    return {"spec_id": spec, "statement_digest": "sd1:" + sha(f"statement-{ordinal}".encode()),
            "module": "Synthetic", "declaration": f"Synthetic.claim{ordinal}"}


def sample_payloads() -> dict[str, dict[str, Any]]:
    b = blob(RAW)
    r = record_ref
    one_head = {"count": 1, "blocks": 1, "level": 0, "root": r("history-node")}
    effect = {"operation": 1, "generation": 1, "command": "provision", "caller_id": FOUNDER, "descriptor": r("challenge")}
    entry = {"id": "synthetic", "revision": 1}
    subject = {"name": "Synthetic", "artifact_sha256": sha(RAW)}
    basis = {"store_id": STORE_ID, "generation": 0, "operation": 0, "decision_operation": 0, "catalog_revision": 0}
    values = {
        "entry-revision": {"id": "synthetic", "revision": 1, "title": "Synthetic", "entry_kind": "theorem",
                           "claim": "True", "subject": subject, "targets": [target()], "toolchain": "lean-4.35.0",
                           "licence_spdx": "Apache-2.0", "terms": TERMS, "archive": b, "unpacked_bytes": 3,
                           "admission": r("admission-receipt"), "admitted_ms": 0},
        "row-origin": {"id": "1" * 32, "origin": "request", "keys": {}, "created_ms": 0,
                       "request": r("request-record"), "statement": "example : True := True.intro"},
        "row-revision": {"id": "1" * 32, "revision": 1, "origin": r("row-origin"), "state": "queued", "count": 1,
                         "attempts": empty_head(), "attempt_count": 0, "attempt_events": 0, "seq": 1, "updated_ms": 0},
        "row-attempt": {"row": "1" * 32, "number": 1, "version": 1, "event": 1, "state": "active", "claimed_ms": 0, "expires_ms": 10},
        "request-content": {"route": "request", "body_mode": "json", "captures": b, "query": b, "body": b},
        "request-record": {"principal": "principal", "credential_id": "credential", "scope": b, "policy": b,
                           "route": "request", "received_ms": 0, "status": 202, "outcome": "queued", "retention": "retained",
                           "content": r("request-content")},
        "answer": {"id": "2" * 32, "at_ms": 0, "request": r("request-record"), "basis": basis,
                   "result": {"operation": "lookup", "keys": {"spec_id": "spec"}, "outcome": "miss"}},
        "verification-profile": {"profile_id": "sha256:" + sha(RAW), "profile": typed("fvapi.verification-profile"),
                                 "execution": typed("fvapi.execution-identity.v1"),
                                 "build": {"label": "build", "binary": b, "runtime": b},
                                 "comparator": {"label": "comparator", "executable": b, "source": b,
                                                "targets": typed("fvapi.comparator-targets.v1")}, "recorded_ms": 0},
        "challenge": {"format": "synthetic.challenge.v1", "version": 1, "challenge": b, "expected_source": b,
                      "snapshot_sha256": b["sha256"], "provenance": "founder_provisioned", "provisioned_ms": 0},
        "evidence": {"entry": entry, "target": target(), "profile": r("verification-profile"), "challenge": r("challenge"),
                     "challenge_export": b, "solution_export": b, "config": typed("fvapi.comparator-config.v1"),
                     "allowlist": typed("fvapi.axiom-allowlist.v1"), "report": typed("fvapi.replay-report.v1"),
                     "kernels": [{"name": name, "status": "accept", "wall_ms": 0, "rc": 0} for name in KERNELS], "at_ms": 0},
        "admission-receipt": {"entry": entry, "binding": {"subject": subject, "targets": [target()], "archive": b, "unpacked_bytes": 3},
                              "challenge": r("challenge"), "profile": r("verification-profile"), "evidence": one_head, "at_ms": 0},
        "delivery-receipt": {"event": "reference_issued", "request": r("request-record"), "entry": entry, "offered": [b],
                             "terms": TERMS, "profile": r("verification-profile"), "principal": "principal", "credential_id": "credential",
                             "scope": b, "policy": b, "at_ms": 0},
        "segment": {"stream": {"name": "authority"}, "generation": 1, "first": 1, "last": 1, "count": 1, "items": [effect]},
        "history-node": {"stream": {"name": "authority"}, "level": 0, "first": 1, "last": 1, "count": 1, "blocks": 1,
                         "children": [{"first": 1, "last": 1, "count": 1, "blocks": 1, "object": r("segment")}]},
        "index-chunk": {"index": "entries", "items": [{"entry": entry, "record": r("entry-revision")}]},
        "index-checkpoint": {"index": "entries", "source": {"operation": 0, "authority": empty_head()}, "chunks": empty_head()},
        "generation": genesis(),
    }
    return {kind: {"caller_id": FOUNDER, **copy.deepcopy(value)} for kind, value in values.items()}


def nested_paths(schema: Any, value: Any, path: tuple[Any, ...] = ()) -> list[tuple[tuple[Any, ...], Any, Any]]:
    found = [(path, schema, value)]
    if isinstance(schema, Union):
        chosen = next((s for s in schema.choices if accepts(s, value)), None)
        return nested_paths(chosen, value, path) if chosen is not None else found
    if isinstance(schema, Record):
        for key, item in value.items():
            found.extend(nested_paths({**schema.required, **schema.optional}[key], item, (*path, key)))
    if isinstance(schema, Array):
        for i, item in enumerate(value[:2]):
            found.extend(nested_paths(schema.item, item, (*path, i)))
    return found


def replaced(value: Any, path: tuple[Any, ...], replacement: Any) -> Any:
    if not path:
        return copy.deepcopy(replacement)
    result = copy.deepcopy(value)
    parent = result
    for component in path[:-1]:
        parent = parent[component]
    parent[path[-1]] = copy.deepcopy(replacement)
    return result


def limits(**overrides: int) -> dict[str, int]:
    return {
        "queue_commands": 1024, "queue_retained_bytes": 64 * 1024 * 1024, "queue_reply_bytes": 64 * 1024 * 1024,
        "batch_commands": 1024, "batch_retained_bytes": 64 * 1024 * 1024, "cursor_handles": 1024,
        "cursor_bytes": 64 * 1024 * 1024, "pinned_bytes": 128 * 1024 * 1024, "reply_bytes": 64 * 1024 * 1024,
        "tail_operations": 1024, "tail_bytes": 64 * 1024 * 1024, "cursor_lifetime_ms": 1000, **overrides,
    }


def id128(number: int) -> str:
    return f"{number:032x}"


def dense_events(after_sequence: int, sequence: int, events: list[dict[str, Any]], *, position: int = 0,
                 complete: bool = True) -> bool:
    if not all(N.accepts(value) for value in (after_sequence, sequence, position)) or after_sequence > sequence:
        return False
    available = sequence - after_sequence
    if position > available or len(events) > available - position:
        return False
    if complete and (position != 0 or len(events) != available):
        return False
    # Check actual items only: a bad large S must not allocate a range of size S-A.
    return all(isinstance(event, dict) and P.accepts(event.get("seq"))
               and event["seq"] == after_sequence + position + index + 1 for index, event in enumerate(events))


def configure(*, ids: list[Any] | None = None, cursors: list[Any] | None = None,
              temporaries: list[Any] | None = None, instances: list[Any] | None = None,
              allow: bool = True, clock_ms: int = 0, monotonic_ms: int = 0,
              filesystem: str = "rename-noreplace", **bound_overrides: int) -> dict[str, Any]:
    def tape(values: list[Any] | None, start: int, count: int) -> list[Any]:
        return values if values is not None else [{"bytes": id128(n)} for n in range(start, start + count)]

    return {"op": "configure", "clock_ms": clock_ms, "monotonic_ms": monotonic_ms,
            "entropy": {"ids": tape(ids, 1, 1024), "cursors": tape(cursors, 50001, 1024),
                        "temporaries": tape(temporaries, 100001, 1024), "instances": tape(instances, 200001, 32)},
            "owner_policy": {"kind": "structural-test-v1", "allow": allow}, "limits": limits(**bound_overrides),
            "filesystem": filesystem, "observation_limits": {"events": 65536, "bytes": 16777216, "windows": 65536}}
