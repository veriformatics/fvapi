"""U8 contract reference written directly from docs/contracts/U8-bundles.md, docs/api.md, and U3 J1-J4.

Stdlib only, without tarfile. Obvious over fast, linear-time on 4 MiB manifests and 16 MiB archives.
"""
from __future__ import annotations

import hashlib
import re
from dataclasses import dataclass
from typing import Any

J = dict[str, Any]

MAX_INT = (1 << 53) - 1
MAX_DEPTH = 32
MAX_STR_BYTES = 65536

MAX_FILES = 4096
MAX_PATH = 100
MAX_ARCHIVE = 16_777_216
MAX_MANIFEST = 4_194_304
PIECE_SIZE = 4_194_304
MAX_PIECES = 10_000
MAX_TARGETS = 256
MAX_EXPORTS = 256
MAX_AXIOMS = 256
MAX_FUNCTIONS = 32
MAX_EXTRA_FILES = 4095

DEVICES = frozenset(
    {"con", "prn", "aux", "nul"}
    | {f"com{i}" for i in range(10)}
    | {f"lpt{i}" for i in range(10)}
)

_SEG_RE = re.compile(r"^[A-Za-z0-9._-]+$")
_IDENT_RE = re.compile(r"^[a-z0-9](?:[a-z0-9._-]{0,126}[a-z0-9])?$")
_SHA256_RE = re.compile(r"^[0-9a-f]{64}$")
_PROFILE_RE = re.compile(r"^sha256:[0-9a-f]{64}$")
_DIGEST_RE = re.compile(r"^[a-z0-9]{1,16}:[0-9a-f]{64}$")
_CURSOR_RE = re.compile(r"^[A-Za-z0-9_-]{1,1024}$")

_WS_RE = re.compile(r"[ \t\r\n]*")
_STR_CHUNK_RE = re.compile(r'[^"\\\x00-\x1f]*')
_INT_RE = re.compile(r"-?(?:0|[1-9][0-9]*)")
_HEX4_RE = re.compile(r"[0-9a-fA-F]{4}")


def sha256_hex(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


# ---------------------------------------------------------------------------
# U3 J1-J4 JSON profile (strict RFC 8259 + J3 precedence + J4 canonical print)
# ---------------------------------------------------------------------------

class JsonError(ValueError):
    def __init__(self, code: str):
        super().__init__(code)
        self.code = code


def lexical_depth(data: bytes) -> int:
    in_str = False
    esc = False
    depth = 0
    top = 0
    for b in data:
        if in_str:
            if esc:
                esc = False
            elif b == 0x5C:
                esc = True
            elif b == 0x22:
                in_str = False
        else:
            if b == 0x22:
                in_str = True
            elif b == 0x5B or b == 0x7B:
                depth += 1
                if depth > top:
                    top = depth
            elif b == 0x5D or b == 0x7D:
                if depth > 0:
                    depth -= 1
    return top


def decode_json(data: bytes) -> Any:
    """Decode bytes per U3 J1-J3 with exact J3 error precedence."""
    if lexical_depth(data) > MAX_DEPTH:
        raise JsonError("tooLarge")
    try:
        text = data.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise JsonError("malformed") from exc

    n = len(text)
    pos = 0
    over_cap = False
    dup_key = False

    def skip_ws() -> None:
        nonlocal pos
        m = _WS_RE.match(text, pos)
        if m is not None:
            pos = m.end()

    def parse_string() -> str:
        nonlocal pos, over_cap
        if pos >= n or text[pos] != '"':
            raise JsonError("malformed")
        pos += 1
        parts: list[str] = []
        while pos < n:
            m = _STR_CHUNK_RE.match(text, pos)
            if m is not None and m.end() > pos:
                parts.append(text[pos:m.end()])
                pos = m.end()
            if pos >= n:
                raise JsonError("malformed")
            ch = text[pos]
            if ch == '"':
                pos += 1
                s = "".join(parts)
                if len(s.encode("utf-8")) > MAX_STR_BYTES:
                    over_cap = True
                return s
            if ch == "\\":
                pos += 1
                if pos >= n:
                    raise JsonError("malformed")
                esc = text[pos]
                pos += 1
                if esc == '"':
                    parts.append('"')
                elif esc == "\\":
                    parts.append("\\")
                elif esc == "/":
                    parts.append("/")
                elif esc == "b":
                    parts.append("\b")
                elif esc == "f":
                    parts.append("\f")
                elif esc == "n":
                    parts.append("\n")
                elif esc == "r":
                    parts.append("\r")
                elif esc == "t":
                    parts.append("\t")
                elif esc == "u":
                    hm = _HEX4_RE.match(text, pos)
                    if hm is None:
                        raise JsonError("malformed")
                    code = int(hm.group(0), 16)
                    pos += 4
                    if 0xD800 <= code <= 0xDBFF:
                        if pos + 6 > n or text[pos:pos + 2] != "\\u":
                            raise JsonError("malformed")
                        lm = _HEX4_RE.match(text, pos + 2)
                        if lm is None:
                            raise JsonError("malformed")
                        low = int(lm.group(0), 16)
                        if not (0xDC00 <= low <= 0xDFFF):
                            raise JsonError("malformed")
                        pos += 6
                        scalar = 0x10000 + ((code - 0xD800) << 10) + (low - 0xDC00)
                        parts.append(chr(scalar))
                    elif 0xDC00 <= code <= 0xDFFF:
                        raise JsonError("malformed")
                    else:
                        parts.append(chr(code))
                else:
                    raise JsonError("malformed")
            else:
                # Raw control character (< 0x20)
                raise JsonError("malformed")
        raise JsonError("malformed")

    def parse_value() -> Any:
        nonlocal pos, dup_key
        skip_ws()
        if pos >= n:
            raise JsonError("malformed")
        ch = text[pos]
        if ch == "{":
            pos += 1
            skip_ws()
            items: list[tuple[str, Any]] = []
            if pos < n and text[pos] == "}":
                pos += 1
                return {}
            while True:
                skip_ws()
                k = parse_string()
                skip_ws()
                if pos >= n or text[pos] != ":":
                    raise JsonError("malformed")
                pos += 1
                v = parse_value()
                items.append((k, v))
                skip_ws()
                if pos >= n:
                    raise JsonError("malformed")
                sep = text[pos]
                if sep == ",":
                    pos += 1
                elif sep == "}":
                    pos += 1
                    break
                else:
                    raise JsonError("malformed")
            items.sort(key=lambda kv: kv[0].encode("utf-8"))
            out: dict[str, Any] = {}
            for k, v in items:
                if k in out:
                    dup_key = True
                else:
                    out[k] = v
            return out
        if ch == "[":
            pos += 1
            skip_ws()
            arr: list[Any] = []
            if pos < n and text[pos] == "]":
                pos += 1
                return arr
            while True:
                arr.append(parse_value())
                skip_ws()
                if pos >= n:
                    raise JsonError("malformed")
                sep = text[pos]
                if sep == ",":
                    pos += 1
                elif sep == "]":
                    pos += 1
                    break
                else:
                    raise JsonError("malformed")
            return arr
        if ch == '"':
            return parse_string()
        if ch == "t":
            if text.startswith("true", pos):
                pos += 4
                return True
            raise JsonError("malformed")
        if ch == "f":
            if text.startswith("false", pos):
                pos += 5
                return False
            raise JsonError("malformed")
        if ch == "n":
            if text.startswith("null", pos):
                pos += 4
                return None
            raise JsonError("malformed")
        if ch == "-" or ("0" <= ch <= "9"):
            im = _INT_RE.match(text, pos)
            if im is None:
                raise JsonError("malformed")
            raw_num = im.group(0)
            pos = im.end()
            # Reject fractions, exponents, and -0
            if raw_num == "-0":
                raise JsonError("malformed")
            if pos < n and text[pos] in ".eE":
                raise JsonError("malformed")
            # Leading zero followed by digit (e.g. 01) fails via trailing check or next char check
            if len(raw_num) > 17:
                raise JsonError("malformed")
            val = int(raw_num)
            if abs(val) > MAX_INT:
                raise JsonError("malformed")
            return val
        raise JsonError("malformed")

    val = parse_value()
    skip_ws()
    if pos != n:
        raise JsonError("malformed")
    if over_cap:
        raise JsonError("tooLarge")
    if dup_key:
        raise JsonError("duplicateKey")
    return val


_J4_ESCAPES = {
    0x08: "\\b",
    0x09: "\\t",
    0x0A: "\\n",
    0x0C: "\\f",
    0x0D: "\\r",
    0x22: '\\"',
    0x5C: "\\\\",
}


def _escape_j4_str(s: str) -> bytes:
    if s.isascii() and s.isprintable() and '"' not in s and "\\" not in s:
        return b'"' + s.encode("ascii") + b'"'
    out = ['"']
    for ch in s:
        code = ord(ch)
        esc = _J4_ESCAPES.get(code)
        if esc is not None:
            out.append(esc)
        elif code < 0x20 or code == 0x7F:
            out.append(f"\\u{code:04x}")
        else:
            out.append(ch)
    out.append('"')
    return "".join(out).encode("utf-8")


def canonical_json(value: Any) -> bytes:
    """U3 J4 canonical print (UTF-8 key order, no spaces, DEL escaped, raw UTF-8)."""
    if value is None:
        return b"null"
    if type(value) is bool:
        return b"true" if value else b"false"
    if type(value) is int:
        return str(value).encode("ascii")
    if isinstance(value, str):
        return _escape_j4_str(value)
    if isinstance(value, list):
        return b"[" + b",".join(canonical_json(x) for x in value) + b"]"
    if isinstance(value, dict):
        keys = sorted(value.keys(), key=lambda k: k.encode("utf-8"))
        return b"{" + b",".join(_escape_j4_str(k) + b":" + canonical_json(value[k]) for k in keys) + b"}"
    raise TypeError(f"unsupported JSON value: {type(value).__name__}")


def decode_canonical(raw: bytes) -> Any:
    """Decode J1-J3 and assert raw bytes equal the J4 canonical print."""
    val = decode_json(raw)
    if canonical_json(val) != raw:
        raise JsonError("noncanonical")
    return val


# ---------------------------------------------------------------------------
# A1-A3: Archive content rules, ustar byte writer, strict reader
# ---------------------------------------------------------------------------

def valid_segment(seg: str) -> bool:
    if not seg:
        return False
    if _SEG_RE.fullmatch(seg) is None:
        return False
    if seg[0] in (".", "-"):
        return False
    if seg[-1] == ".":
        return False
    stem = seg.split(".", 1)[0].lower()
    if stem in DEVICES:
        return False
    return True


def valid_path(path: str) -> bool:
    if not isinstance(path, str):
        return False
    try:
        raw = path.encode("ascii")
    except UnicodeEncodeError:
        return False
    if not (1 <= len(raw) <= MAX_PATH):
        return False
    segs = path.split("/")
    return all(valid_segment(s) for s in segs)


def pair_compatible(p: list[str], q: list[str]) -> bool:
    """A1 pairwise rule: identical letter-for-letter up to a shared segment differing case-insensitively."""
    for a, b in zip(p, q, strict=False):
        if a.lower() != b.lower():
            return True
        if a != b:
            return False
    return False


@dataclass
class _TrieNode:
    exact: str
    is_file: bool
    children: dict[str, _TrieNode]


def paths_compatible(paths: list[str]) -> bool:
    """Exact trie equivalent of checking pair_compatible(p, q) for every distinct pair."""
    root: dict[str, _TrieNode] = {}
    for path in paths:
        segs = path.split("/")
        cur = root
        for i, seg in enumerate(segs):
            last = i == len(segs) - 1
            key = seg.lower()
            node = cur.get(key)
            if node is None:
                node = _TrieNode(seg, last, {})
                cur[key] = node
            else:
                # Must agree letter-for-letter on every shared segment, and file/dir must not collide
                if node.exact != seg:
                    return False
                if node.is_file or last:
                    return False
            cur = node.children
    return True


def padded_size(n: int) -> int:
    return ((n + 511) // 512) * 512


def archive_size(content: list[tuple[str, bytes]]) -> int:
    return sum(512 + padded_size(len(data)) for _, data in content) + 1024


def proper_content(content: list[tuple[str, bytes]]) -> bool:
    if not (1 <= len(content) <= MAX_FILES):
        return False
    if content[0][0] != "manifest.json":
        return False
    paths = [p for p, _ in content]
    if not all(valid_path(p) for p in paths):
        return False
    # Others strictly ascending by their bytes
    other_bytes = [p.encode("ascii") for p in paths[1:]]
    for i in range(len(other_bytes) - 1):
        if not (other_bytes[i] < other_bytes[i + 1]):
            return False
    if not paths_compatible(paths):
        return False
    if archive_size(content) > MAX_ARCHIVE:
        return False
    return True


def header_bytes(name: bytes, size: int) -> bytes:
    """A2 exact 512-byte ustar header."""
    if len(name) > 100 or size < 0 or size >= (1 << 33):
        raise ValueError("header argument out of ustar range")
    prefix = (
        name.ljust(100, b"\x00")
        + b"0000644\x00"
        + b"0000000\x00"
        + b"0000000\x00"
        + f"{size:011o}".encode("ascii") + b"\x00"
        + b"00000000000\x00"
    )
    suffix = (
        b"0"
        + b"\x00" * 100
        + b"ustar\x0000"
        + b"\x00" * 247
    )
    blank = prefix + b"        " + suffix
    assert len(blank) == 512
    chk = sum(blank)
    chk_field = f"{chk:06o}".encode("ascii") + b"\x00 "
    hdr = prefix + chk_field + suffix
    assert len(hdr) == 512
    return hdr


def pack_raw(content: list[tuple[str, bytes]]) -> bytes:
    """Write A2 ustar bytes without checking A1 rules (for constructing negative fixtures)."""
    parts: list[bytes] = []
    for path, data in content:
        parts.append(header_bytes(path.encode("utf-8"), len(data)))
        parts.append(data)
        rem = len(data) % 512
        if rem:
            parts.append(b"\x00" * (512 - rem))
    parts.append(b"\x00" * 1024)
    return b"".join(parts)


def write_archive(content: list[tuple[str, bytes]]) -> bytes:
    """A2 writer for proper content."""
    if not proper_content(content):
        raise ValueError("content is not proper by A1")
    return pack_raw(content)


def read_archive(raw: bytes) -> list[tuple[str, bytes]] | None:
    """A3 strict reader: accepts iff raw == write_archive(content) for some proper content."""
    total = len(raw)
    if total < 1536 or total > MAX_ARCHIVE or total % 512 != 0:
        return None
    pos = 0
    content: list[tuple[str, bytes]] = []
    while pos + 1024 < total:
        if len(content) >= MAX_FILES:
            return None
        hdr = raw[pos:pos + 512]
        name_field = hdr[0:100]
        nul = name_field.find(0)
        name_bytes = name_field if nul < 0 else name_field[:nul]
        try:
            name = name_bytes.decode("ascii")
        except UnicodeDecodeError:
            return None
        size_field = hdr[124:136]
        if size_field[11] != 0 or any(b < 0x30 or b > 0x37 for b in size_field[:11]):
            return None
        size = int(size_field[:11].decode("ascii"), 8)
        pad_total = padded_size(size)
        if pos + 512 + pad_total + 1024 > total:
            return None
        data = raw[pos + 512:pos + 512 + size]
        content.append((name, data))
        pos += 512 + pad_total
    if pos + 1024 != total:
        return None
    if not proper_content(content):
        return None
    if pack_raw(content) != raw:
        return None
    return content


# ---------------------------------------------------------------------------
# Scalar + wire-record validators (docs/api.md + U8 B1)
# ---------------------------------------------------------------------------

def is_nat(v: Any) -> bool:
    return type(v) is int and 0 <= v <= MAX_INT


def is_pos(v: Any) -> bool:
    return type(v) is int and 1 <= v <= MAX_INT


def is_ident(v: Any) -> bool:
    return isinstance(v, str) and _IDENT_RE.fullmatch(v) is not None


def is_sha256(v: Any) -> bool:
    return isinstance(v, str) and _SHA256_RE.fullmatch(v) is not None


def is_profile_id(v: Any) -> bool:
    return isinstance(v, str) and _PROFILE_RE.fullmatch(v) is not None


def is_digest(v: Any) -> bool:
    return isinstance(v, str) and _DIGEST_RE.fullmatch(v) is not None


def is_cursor(v: Any) -> bool:
    return isinstance(v, str) and _CURSOR_RE.fullmatch(v) is not None


def is_label(v: Any) -> bool:
    if not isinstance(v, str):
        return False
    try:
        b = v.encode("ascii")
    except UnicodeEncodeError:
        return False
    return 1 <= len(b) <= 256 and all(0x21 <= x <= 0x7E for x in b)


def is_spdx(v: Any) -> bool:
    if not isinstance(v, str):
        return False
    try:
        b = v.encode("ascii")
    except UnicodeEncodeError:
        return False
    return 1 <= len(b) <= 256 and all(0x20 <= x <= 0x7E for x in b) and b[0] != 0x20 and b[-1] != 0x20


def is_text(v: Any, lo: int, hi: int) -> bool:
    return isinstance(v, str) and lo <= len(v.encode("utf-8")) <= hi


def is_lean_name(v: Any) -> bool:
    if not isinstance(v, str):
        return False
    if not (1 <= len(v.encode("utf-8")) <= 1024):
        return False
    return all(ord(c) >= 0x20 and ord(c) != 0x7F for c in v)


def _strict_keys(obj: Any, required: set[str], optional: set[str] | None = None) -> bool:
    if not isinstance(obj, dict):
        return False
    ks = set(obj.keys())
    allowed = required if optional is None else (required | optional)
    return required <= ks <= allowed


def _strictly_ascending_bytes(strs: list[str]) -> bool:
    prev: bytes | None = None
    for s in strs:
        b = s.encode("utf-8")
        if prev is not None and not (prev < b):
            return False
        prev = b
    return True


def _target_tuple(t: J) -> tuple[bytes, bytes, bytes, bytes]:
    return (
        t["spec_id"].encode("utf-8"),
        t["statement_digest"].encode("utf-8"),
        t["module"].encode("utf-8"),
        t["declaration"].encode("utf-8"),
    )


def _check_subject(obj: Any, *, strict: bool) -> J | None:
    if not isinstance(obj, dict):
        return None
    if strict and not _strict_keys(obj, {"name"}, {"artifact_sha256"}):
        return None
    if "name" not in obj or not is_text(obj["name"], 1, 256):
        return None
    out: J = {"name": obj["name"]}
    if "artifact_sha256" in obj:
        if not is_sha256(obj["artifact_sha256"]):
            return None
        out["artifact_sha256"] = obj["artifact_sha256"]
    return out


def _check_target(obj: Any, *, strict: bool) -> J | None:
    if not isinstance(obj, dict):
        return None
    req = {"spec_id", "statement_digest", "module", "declaration"}
    if strict and not _strict_keys(obj, req):
        return None
    if not req <= set(obj.keys()):
        return None
    if not (
        is_ident(obj["spec_id"])
        and is_digest(obj["statement_digest"])
        and is_lean_name(obj["module"])
        and is_lean_name(obj["declaration"])
    ):
        return None
    return {k: obj[k] for k in ("declaration", "module", "spec_id", "statement_digest")}


def _check_checker(obj: Any, *, strict: bool) -> J | None:
    if not isinstance(obj, dict):
        return None
    req = {"spec_id", "declaration", "coverage"}
    if strict and not _strict_keys(obj, req):
        return None
    if not req <= set(obj.keys()):
        return None
    if not (
        is_ident(obj["spec_id"])
        and is_lean_name(obj["declaration"])
        and obj["coverage"] in ("full", "partial")
    ):
        return None
    return {k: obj[k] for k in ("coverage", "declaration", "spec_id")}


def _check_code_fn(obj: Any, *, strict: bool) -> J | None:
    if not isinstance(obj, dict):
        return None
    req = {"fingerprint", "things"}
    if strict and not _strict_keys(obj, req, {"name"}):
        return None
    if not req <= set(obj.keys()):
        return None
    if not (is_digest(obj["fingerprint"]) and is_text(obj["things"], 2, 3072)):
        return None
    out: J = {"fingerprint": obj["fingerprint"], "things": obj["things"]}
    if "name" in obj:
        if not is_text(obj["name"], 1, 256):
            return None
        out["name"] = obj["name"]
    return out


def _check_code(obj: Any, *, strict: bool) -> J | None:
    if not isinstance(obj, dict):
        return None
    req = {"imports", "data_bytes", "functions"}
    opt = {"segments", "start", "call_ctors", "apply_data_relocs", "initialize"}
    if strict and not _strict_keys(obj, req, opt):
        return None
    if not req <= set(obj.keys()):
        return None
    if not (is_nat(obj["imports"]) and is_nat(obj["data_bytes"])):
        return None
    fns_raw = obj["functions"]
    if not isinstance(fns_raw, list) or not (1 <= len(fns_raw) <= MAX_FUNCTIONS):
        return None
    fns: list[J] = []
    for f in fns_raw:
        cf = _check_code_fn(f, strict=strict)
        if cf is None:
            return None
        fns.append(cf)
    out: J = {"data_bytes": obj["data_bytes"], "functions": fns, "imports": obj["imports"]}
    if "segments" in obj:
        if not is_text(obj["segments"], 1, 1024):
            return None
        out["segments"] = obj["segments"]
    for k in ("start", "call_ctors", "apply_data_relocs", "initialize"):
        if k in obj:
            if not is_nat(obj[k]):
                return None
            out[k] = obj[k]
    return out


def _check_entry_common(obj: Any, *, strict: bool, require_terms: bool) -> J | None:
    if not isinstance(obj, dict):
        return None
    req = {"id", "revision", "title", "kind", "claim", "subject", "targets", "toolchain", "licence_spdx"}
    opt = {"checker", "code"}
    if require_terms:
        req.add("terms")
    else:
        opt.add("terms")
    if strict and not _strict_keys(obj, req, opt):
        return None
    if not req <= set(obj.keys()):
        return None
    if not (
        is_ident(obj["id"])
        and is_pos(obj["revision"])
        and is_text(obj["title"], 1, 256)
        and is_ident(obj["kind"])
        and is_text(obj["claim"], 1, 1024)
        and is_label(obj["toolchain"])
        and is_spdx(obj["licence_spdx"])
    ):
        return None
    subj = _check_subject(obj["subject"], strict=strict)
    if subj is None:
        return None
    raw_targets = obj["targets"]
    if not isinstance(raw_targets, list) or not (1 <= len(raw_targets) <= MAX_TARGETS):
        return None
    targets: list[J] = []
    for t in raw_targets:
        ct = _check_target(t, strict=strict)
        if ct is None:
            return None
        targets.append(ct)
    out: J = {
        "claim": obj["claim"],
        "id": obj["id"],
        "kind": obj["kind"],
        "licence_spdx": obj["licence_spdx"],
        "revision": obj["revision"],
        "subject": subj,
        "targets": targets,
        "title": obj["title"],
        "toolchain": obj["toolchain"],
    }
    if "terms" in obj:
        if not is_text(obj["terms"], 1, 1024):
            return None
        out["terms"] = obj["terms"]
    if "checker" in obj:
        chk = _check_checker(obj["checker"], strict=strict)
        if chk is None:
            return None
        out["checker"] = chk
    if "code" in obj:
        cd = _check_code(obj["code"], strict=strict)
        if cd is None:
            return None
        out["code"] = cd
    return out


# ---------------------------------------------------------------------------
# B1-B2: Manifest & Bundle
# ---------------------------------------------------------------------------

def piece_count(total_bytes: int) -> int:
    return (total_bytes + PIECE_SIZE - 1) // PIECE_SIZE


def piece_size(total_bytes: int, index: int, count: int) -> int:
    assert 0 <= index < count
    if index + 1 < count:
        return PIECE_SIZE
    return total_bytes - (count - 1) * PIECE_SIZE


def export_pieces(manifest: J) -> list[list[list[Any]]]:
    """Per-export list of [sha256, size] pairs."""
    out: list[list[list[Any]]] = []
    for exp in manifest["exports"]:
        total = exp["bytes"]
        ps = exp["pieces"]
        n = len(ps)
        out.append([[h, piece_size(total, i, n)] for i, h in enumerate(ps)])
    return out


def lookup_piece_size(manifest: J, digest: str) -> int | None:
    """Size of a place where manifest names digest, or None."""
    for exp in manifest["exports"]:
        total = exp["bytes"]
        ps = exp["pieces"]
        n = len(ps)
        for i, h in enumerate(ps):
            if h == digest:
                return piece_size(total, i, n)
    return None


def read_manifest(raw: bytes) -> J | None:
    """B1 strict manifest reader."""
    if len(raw) > MAX_MANIFEST:
        return None
    try:
        m = decode_canonical(raw)
    except JsonError:
        return None
    req = {"format", "entry", "files", "profile", "proofs", "exports"}
    if not _strict_keys(m, req, {"third_party"}):
        return None
    if m["format"] != "fvapi.bundle.v1":
        return None
    if not is_profile_id(m["profile"]):
        return None

    # E: EntryRevision without has_checker, bundle, admitted_ms; terms always there; targets strictly ascending
    entry = _check_entry_common(m["entry"], strict=True, require_terms=True)
    if entry is None:
        return None
    targets = entry["targets"]
    for i in range(len(targets) - 1):
        if not (_target_tuple(targets[i]) < _target_tuple(targets[i + 1])):
            return None

    # files: [F]0..4095 (A1 path rules not checked here per B1)
    files = m["files"]
    if not isinstance(files, list) or len(files) > MAX_EXTRA_FILES:
        return None
    f_paths: list[str] = []
    for f in files:
        if not _strict_keys(f, {"path", "bytes", "sha256"}):
            return None
        if not (isinstance(f["path"], str) and is_nat(f["bytes"]) and is_sha256(f["sha256"])):
            return None
        f_paths.append(f["path"])

    # exports: [X]1..256
    exports = m["exports"]
    if not isinstance(exports, list) or not (1 <= len(exports) <= MAX_EXPORTS):
        return None
    seen_export_sha: set[str] = set()
    for x in exports:
        if not _strict_keys(x, {"axioms", "bytes", "pieces", "sha256"}):
            return None
        if not (is_pos(x["bytes"]) and is_sha256(x["sha256"])):
            return None
        if x["sha256"] in seen_export_sha:
            return None
        seen_export_sha.add(x["sha256"])
        x_axioms = x["axioms"]
        if not isinstance(x_axioms, list) or len(x_axioms) > MAX_AXIOMS:
            return None
        if not all(is_lean_name(a) for a in x_axioms) or not _strictly_ascending_bytes(x_axioms):
            return None
        ps = x["pieces"]
        if not isinstance(ps, list) or not (1 <= len(ps) <= MAX_PIECES):
            return None
        if len(ps) != piece_count(x["bytes"]):
            return None
        if not all(is_sha256(p) for p in ps):
            return None

    # proofs: [P]1..256, one per target in E's order; exports in first-use order, none unused
    proofs = m["proofs"]
    if not isinstance(proofs, list) or len(proofs) != len(targets):
        return None
    next_export = 0
    for p in proofs:
        if not _strict_keys(p, {"axioms", "export"}):
            return None
        p_axioms = p["axioms"]
        if not isinstance(p_axioms, list) or len(p_axioms) > MAX_AXIOMS:
            return None
        if not all(is_lean_name(a) for a in p_axioms) or not _strictly_ascending_bytes(p_axioms):
            return None
        k = p["export"]
        if type(k) is not int or k < 0 or k >= len(exports):
            return None
        if k > next_export:
            return None
        if k == next_export:
            next_export += 1
    if next_export != len(exports):
        return None

    # third_party?: [T]1..4095, each file once, in F's order
    if "third_party" in m:
        tp = m["third_party"]
        if not isinstance(tp, list) or not (1 <= len(tp) <= MAX_EXTRA_FILES):
            return None
        fi = 0
        seen_tp: set[str] = set()
        for t in tp:
            if not _strict_keys(t, {"path", "licence_spdx", "source"}):
                return None
            if not (isinstance(t["path"], str) and is_spdx(t["licence_spdx"]) and is_text(t["source"], 1, 1024)):
                return None
            tp_path = t["path"]
            if tp_path in seen_tp:
                return None
            while fi < len(f_paths) and f_paths[fi] != tp_path:
                fi += 1
            if fi >= len(f_paths):
                return None
            seen_tp.add(tp_path)
            fi += 1

    return m


@dataclass(frozen=True)
class Bundle:
    manifest: J
    content: list[tuple[str, bytes]]
    files: list[list[Any]]
    pieces: list[list[list[Any]]]
    packed_bytes: int
    unpacked_bytes: int


def read_bundle(raw: bytes) -> Bundle | None:
    """B2 strict bundle reader."""
    content = read_archive(raw)
    if content is None:
        return None
    manifest_bytes = content[0][1]
    manifest = read_manifest(manifest_bytes)
    if manifest is None:
        return None
    others = content[1:]
    listed = manifest["files"]
    if len(others) != len(listed):
        return None
    files_out: list[list[Any]] = []
    unpacked = len(manifest_bytes)
    for (path, data), rec in zip(others, listed, strict=True):
        digest = sha256_hex(data)
        if rec["path"] != path or rec["bytes"] != len(data) or rec["sha256"] != digest:
            return None
        files_out.append([path, len(data), digest])
        unpacked += len(data)
    return Bundle(
        manifest=manifest,
        content=content,
        files=files_out,
        pieces=export_pieces(manifest),
        packed_bytes=len(raw),
        unpacked_bytes=unpacked,
    )


# ---------------------------------------------------------------------------
# D1-D3: Client verification & extraction plan
# ---------------------------------------------------------------------------

def check_object(kind: str, expected_bytes: int, expected_sha256: str, data: bytes) -> bool:
    """D1 test of one archive or piece object."""
    if kind == "archive":
        cap = MAX_ARCHIVE
    elif kind == "piece":
        cap = PIECE_SIZE
    else:
        return False
    if type(expected_bytes) is not int or not (1 <= expected_bytes <= cap):
        return False
    if not is_sha256(expected_sha256):
        return False
    return len(data) == expected_bytes and sha256_hex(data) == expected_sha256


def check_export(manifest: J, place: int, piece_datas: list[bytes]) -> bool:
    """D1 test of a whole export: each piece matches its place (size + sha256) and concat matches export."""
    if type(place) is not int or not (0 <= place < len(manifest["exports"])):
        return False
    exp = manifest["exports"][place]
    ps = exp["pieces"]
    n = len(ps)
    if len(piece_datas) != n:
        return False
    for i, (want_sha, data) in enumerate(zip(ps, piece_datas, strict=True)):
        if not check_object("piece", piece_size(exp["bytes"], i, n), want_sha, data):
            return False
    whole = b"".join(piece_datas)
    return len(whole) == exp["bytes"] and sha256_hex(whole) == exp["sha256"]


@dataclass(frozen=True)
class DiskPlan:
    dirs: list[str]
    files: dict[str, bytes]


def plan_result(content: list[tuple[str, bytes]]) -> DiskPlan:
    """D2 / E Plans: exact directories (parent before child) and files produced on an empty disk."""
    if not proper_content(content):
        raise ValueError("content is not proper by A1")
    dirs: list[str] = []
    seen_dirs: set[str] = set()
    # Case-insensitive disk simulation per E Plans
    disk_entries: dict[str, set[str]] = {"": set()}
    for path, _ in content:
        segs = path.split("/")
        cur = ""
        for seg in segs[:-1]:
            nxt = seg if not cur else f"{cur}/{seg}"
            if nxt not in seen_dirs:
                low = seg.lower()
                assert low not in disk_entries[cur], f"case collision creating dir {nxt}"
                disk_entries[cur].add(low)
                disk_entries[nxt] = set()
                seen_dirs.add(nxt)
                dirs.append(nxt)
            cur = nxt
    files: dict[str, bytes] = {}
    for path, data in content:
        parent, _, name = path.rpartition("/")
        low = name.lower()
        assert low not in disk_entries[parent], f"case collision creating file {path}"
        disk_entries[parent].add(low)
        files[path] = data
    return DiskPlan(dirs=dirs, files=files)


def _check_required_features(obj: J) -> bool:
    if "required_features" not in obj:
        return True
    rf = obj["required_features"]
    if not isinstance(rf, list) or len(rf) > 32:
        return False
    if not all(is_ident(x) for x in rf) or len(set(rf)) != len(rf):
        return False
    # v1 clients know no required features -> non-empty is unsupported (not accepted)
    return len(rf) == 0


def _check_bundle_ref(obj: Any) -> J | None:
    if not isinstance(obj, dict):
        return None
    if not {"sha256", "path", "packed_bytes", "unpacked_bytes"} <= set(obj.keys()):
        return None
    if not (
        is_sha256(obj["sha256"])
        and isinstance(obj["path"], str)
        and obj["path"] == "/v1/bundles/" + obj["sha256"]
        and is_pos(obj["packed_bytes"])
        and is_pos(obj["unpacked_bytes"])
    ):
        return None
    return {k: obj[k] for k in ("packed_bytes", "path", "sha256", "unpacked_bytes")}


def _check_entry_ref(obj: Any) -> bool:
    return isinstance(obj, dict) and is_ident(obj.get("id")) and is_pos(obj.get("revision"))


def _check_matches(obj: Any, *, first_page: bool) -> bool:
    if not isinstance(obj, dict):
        return False
    if not {"count", "items"} <= set(obj.keys()):
        return False
    count = obj["count"]
    items = obj["items"]
    if not is_nat(count) or not isinstance(items, list) or len(items) > 1000:
        return False
    if not all(_check_entry_ref(it) for it in items):
        return False
    if len(items) > count:
        return False
    has_next = "next_cursor" in obj
    if has_next:
        if not is_cursor(obj["next_cursor"]):
            return False
        if not (len(items) > 0 and len(items) < count):
            return False
    if first_page and has_next != (len(items) < count):
        return False
    return True


def check_hit(archive_bytes: bytes, answer_bytes: bytes) -> bool:
    """D3 lookup-hit agreement: id, revision, packed_bytes, unpacked_bytes."""
    bundle = read_bundle(archive_bytes)
    if bundle is None:
        return False
    try:
        resp = decode_json(answer_bytes)
    except JsonError:
        return False
    if not isinstance(resp, dict) or not _check_required_features(resp):
        return False
    if resp.get("outcome") != "hit":
        return False
    if not (is_ident(resp.get("entry")) and is_pos(resp.get("revision"))):
        return False
    bref = _check_bundle_ref(resp.get("bundle"))
    if bref is None or not _check_matches(resp.get("other_matches"), first_page=True):
        return False
    entry = bundle.manifest["entry"]
    return (
        resp["entry"] == entry["id"]
        and resp["revision"] == entry["revision"]
        and bref["sha256"] == sha256_hex(archive_bytes)
        and bref["packed_bytes"] == bundle.packed_bytes
        and bref["unpacked_bytes"] == bundle.unpacked_bytes
    )


def check_entry(archive_bytes: bytes, revision_bytes: bytes) -> bool:
    """D3 entry-revision agreement: all 12 members of E + BundleRef sizes."""
    bundle = read_bundle(archive_bytes)
    if bundle is None:
        return False
    try:
        resp = decode_json(revision_bytes)
    except JsonError:
        return False
    if not isinstance(resp, dict) or not _check_required_features(resp):
        return False
    if type(resp.get("has_checker")) is not bool:
        return False
    if resp["has_checker"] != ("checker" in resp):
        return False
    if not is_nat(resp.get("admitted_ms")):
        return False
    bref = _check_bundle_ref(resp.get("bundle"))
    if bref is None:
        return False
    proj = _check_entry_common(resp, strict=False, require_terms=False)
    if proj is None:
        return False
    return (
        proj == bundle.manifest["entry"]
        and bref["sha256"] == sha256_hex(archive_bytes)
        and bref["packed_bytes"] == bundle.packed_bytes
        and bref["unpacked_bytes"] == bundle.unpacked_bytes
    )
