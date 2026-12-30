#!/usr/bin/env -S python3 -I -B
"""Reference fvapi client (lookup, fetch, verify) derived straight from docs/contracts/U9-client.md (v2.2).

Self-contained (Python 3 stdlib alone) so it can be staged in any directory in FVAPI's place.
"""
from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor, as_completed
from dataclasses import dataclass, field
import errno
import fcntl
import hashlib
import os
from pathlib import Path
import re
import secrets
import shutil
import stat
import subprocess
import sys
import time
from typing import Any

J = dict[str, Any]

VERSION = "0.1.0"
MAX_INT = (1 << 53) - 1
MAX_DEPTH = 32
MAX_STR_BYTES = 65536

MAX_FILES = 4096
MAX_PATH = 100
MAX_ARCHIVE = 16_777_216
MAX_MANIFEST = 4_194_304
PIECE_SIZE = 4_194_304
MAX_OTHER_BODY = 8_388_608
MAX_HELPER_LINE = 1_048_576
MAX_PIECES = 10_000
MAX_TARGETS = 256
MAX_EXPORTS = 256
MAX_AXIOMS = 256
MAX_FUNCTIONS = 32
MAX_EXTRA_FILES = 4095

DEFAULT_AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
_RUN_DIR_RE = re.compile(r"[0-9a-f]{32}")

LINEAGES: dict[str, str] = {
    "leanchecker": "lean",
    "leanchecker-paranoid": "lean",
    "lean4lean": "lean",
    "nanoda": "nanoda",
    "con-leche": "con",
    "con-ron": "con",
}

DEVICES = frozenset(
    {"con", "prn", "aux", "nul"}
    | {f"com{i}" for i in range(10)}
    | {f"lpt{i}" for i in range(10)}
)

_SEG_RE = re.compile(r"^[A-Za-z0-9._-]+$")
_IDENT_RE = re.compile(r"^[a-z0-9](?:[a-z0-9._-]{0,126}[a-z0-9])?$")
_SHA256_RE = re.compile(r"^[0-9a-f]{64}$")
_HEX40_RE = re.compile(r"^[0-9a-f]{40}$")
_PROFILE_RE = re.compile(r"^sha256:[0-9a-f]{64}$")
_DIGEST_RE = re.compile(r"^[a-z0-9]{1,16}:[0-9a-f]{64}$")
_TOKEN_RE = re.compile(r"^[A-Za-z0-9._~-]{1,128}$")
_CURSOR_RE = re.compile(r"^[A-Za-z0-9_-]{1,1024}$")
_KEY_RE = re.compile(r"^fvapi_[0-9a-f]{12}_[0-9a-f]{64}$")
_HOST_DNS_RE = re.compile(r"^[A-Za-z0-9.-]{1,253}$")
_HOST_V6_RE = re.compile(r"^\[[0-9a-fA-F:.]{2,45}\]$")
_URL_SPLIT_RE = re.compile(r"^(https|http)://(\[[^\]]+\]|[^/:]+)(?::([0-9]+))?(/?)$")
_LEAN_VER_RE = re.compile(r"version\s+([0-9A-Za-z._-]+)")

_WS_RE = re.compile(r"[ \t\r\n]*")
_STR_CHUNK_RE = re.compile(r'[^"\\\x00-\x1f]*')
_INT_RE = re.compile(r"-?(?:0|[1-9][0-9]*)")
_HEX4_RE = re.compile(r"[0-9a-fA-F]{4}")

# U9 D6: 37-line Lean 4.35.0 NDJSON export of `False` proved by `True.intro`
KERNEL_CANARY_EXPORT = (
    '{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"eb6cafb7290e8bd5f2937522d8d804f58f02bafc","version":"4.35.0"}}}\n'
    '{"in":1,"str":{"pre":0,"str":"False"}}\n'
    '{"ie":0,"sort":0}\n'
    '{"in":2,"str":{"pre":1,"str":"rec"}}\n'
    '{"in":3,"str":{"pre":0,"str":"u"}}\n'
    '{"il":1,"param":3}\n'
    '{"in":4,"str":{"pre":0,"str":"motive"}}\n'
    '{"in":5,"str":{"pre":0,"str":"t"}}\n'
    '{"const":{"name":1,"us":[]},"ie":1}\n'
    '{"ie":2,"sort":1}\n'
    '{"forallE":{"binderInfo":"default","body":2,"name":5,"type":1},"ie":3}\n'
    '{"bvar":1,"ie":4}\n'
    '{"bvar":0,"ie":5}\n'
    '{"app":{"arg":5,"fn":4},"ie":6}\n'
    '{"forallE":{"binderInfo":"default","body":6,"name":5,"type":1},"ie":7}\n'
    '{"forallE":{"binderInfo":"default","body":7,"name":4,"type":3},"ie":8}\n'
    '{"inductive":{"ctors":[],"recs":[{"all":[1],"isUnsafe":false,"k":false,"levelParams":[3],"name":2,"numIndices":0,"numMinors":0,"numMotives":1,"numParams":0,"rules":[],"type":8}],"types":[{"all":[1],"ctors":[],"isRec":false,"isReflexive":false,"isUnsafe":false,"levelParams":[],"name":1,"numIndices":0,"numNested":0,"numParams":0,"type":0}]}}\n'
    '{"in":6,"str":{"pre":0,"str":"True"}}\n'
    '{"in":7,"str":{"pre":6,"str":"intro"}}\n'
    '{"const":{"name":6,"us":[]},"ie":9}\n'
    '{"in":8,"str":{"pre":6,"str":"rec"}}\n'
    '{"forallE":{"binderInfo":"default","body":2,"name":5,"type":9},"ie":10}\n'
    '{"in":9,"str":{"pre":0,"str":"intro"}}\n'
    '{"const":{"name":7,"us":[]},"ie":11}\n'
    '{"app":{"arg":11,"fn":5},"ie":12}\n'
    '{"bvar":2,"ie":13}\n'
    '{"app":{"arg":5,"fn":13},"ie":14}\n'
    '{"forallE":{"binderInfo":"default","body":14,"name":5,"type":9},"ie":15}\n'
    '{"forallE":{"binderInfo":"default","body":15,"name":9,"type":12},"ie":16}\n'
    '{"forallE":{"binderInfo":"implicit","body":16,"name":4,"type":10},"ie":17}\n'
    '{"ie":18,"lam":{"binderInfo":"default","body":5,"name":9,"type":12}}\n'
    '{"ie":19,"lam":{"binderInfo":"default","body":18,"name":4,"type":10}}\n'
    '{"inductive":{"ctors":[{"cidx":0,"induct":6,"isUnsafe":false,"levelParams":[],"name":7,"numFields":0,"numParams":0,"type":9}],"recs":[{"all":[6],"isUnsafe":false,"k":true,"levelParams":[3],"name":8,"numIndices":0,"numMinors":1,"numMotives":1,"numParams":0,"rules":[{"ctor":7,"nfields":0,"rhs":19}],"type":17}],"types":[{"all":[6],"ctors":[7],"isRec":false,"isReflexive":false,"isUnsafe":false,"levelParams":[],"name":6,"numIndices":0,"numNested":0,"numParams":0,"type":0}]}}\n'
    '{"in":10,"str":{"pre":0,"str":"fvapi"}}\n'
    '{"in":11,"str":{"pre":10,"str":"bad"}}\n'
    '{"thm":{"all":[11],"levelParams":[],"name":11,"type":1,"value":11}}\n'
).encode("utf-8")

RETRY_GET_CURL_RCS = frozenset({6, 7, 18, 28, 35, 52, 55, 56})
RETRY_LOOKUP_CURL_RCS = frozenset({6, 7})
RETRY_DELAYS = (1.0, 2.0)

D2_CAUSE_EXIT: dict[str, tuple[str, int]] = {
    "usage": ("usage", 2),
    "unreadable_file": ("malformed", 2),
    "wrong_toolchain": ("unsupported", 6),
    "elaboration_failed": ("malformed", 2),
    "missing_declaration": ("malformed", 2),
    "ambiguous_declaration": ("malformed", 2),
    "unsupported_declaration": ("unsupported", 6),
    "incomplete_statement": ("malformed", 2),
    "too_large": ("too_large", 2),
    "internal": ("internal", 5),
    "module_file": ("malformed", 2),
    "incomplete_environment": ("malformed", 2),
}


def sha256_hex(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sanitize_detail(text: str, secret_key: str | None = None, *, prefer_curl_line: bool = False) -> str:
    """One line without control characters, <= 4096 bytes; empty if the chosen line contains secret_key (B3 v2.10)."""
    lines = [ln for ln in text.replace("\r\n", "\n").replace("\r", "\n").splitlines() if ln.strip()]
    if prefer_curl_line:
        # CTRL:curl-detail-last-line
        curl_lines = [ln for ln in lines if ln.startswith("curl: (")]
        chosen = curl_lines[-1] if curl_lines else (lines[-1] if lines else "")
    else:
        chosen = lines[-1] if lines else ""
    # CTRL:curl-detail-scrubs-whole-stderr
    if secret_key and secret_key in chosen:
        return ""
    cleaned = "".join(ch if (ord(ch) >= 0x20 and ord(ch) != 0x7F) else " " for ch in chosen).strip()
    raw = cleaned.encode("utf-8")
    if len(raw) > 4096:
        raw = raw[:4096]
        while raw:
            try:
                return raw.decode("utf-8")
            except UnicodeDecodeError:
                raw = raw[:-1]
    return cleaned


def _curl_error_detail(err_text: str, secret_key: str | None, rc: int) -> str:
    lines = [ln for ln in err_text.replace("\r\n", "\n").replace("\r", "\n").splitlines() if ln.strip()]
    if not lines:
        return f"curl exited {rc}"
    det = sanitize_detail(err_text, secret_key, prefer_curl_line=True)
    # If stderr was non-empty and sanitize_detail cleared it because the chosen line held secret_key, keep it empty (B3 v2.10).
    if det == "" and secret_key and secret_key in err_text:
        return ""
    return det or f"curl exited {rc}"


# Unicode 15.1 / 16.0 Default_Ignorable_Code_Point + U+2028, U+2029, U+FFF9..U+FFFB (U9 F2 v2.10)
_PLAIN_IGNORABLE_RANGES: tuple[tuple[int, int], ...] = (
    (0x00AD, 0x00AD),
    (0x034F, 0x034F),
    (0x061C, 0x061C),
    (0x115F, 0x1160),
    (0x17B4, 0x17B5),
    (0x180B, 0x180F),
    (0x200B, 0x200F),
    (0x2028, 0x202E),  # U+2028, U+2029 + 202A..202E
    (0x2060, 0x206F),
    (0x3164, 0x3164),
    (0xFE00, 0xFE0F),
    (0xFEFF, 0xFEFF),
    (0xFFA0, 0xFFA0),
    (0xFFF0, 0xFFF8),
    # CTRL:plain-miss-interlinear
    (0xFFF9, 0xFFFB),
    (0x1BCA0, 0x1BCA3),
    (0x1D173, 0x1D17A),
    (0xE0000, 0xE0FFF),
)


def _is_plain_hidden_or_ctrl(ch: str) -> bool:
    cp = ord(ch)
    if cp < 0x20 or cp == 0x7F or 0x80 <= cp <= 0x9F:
        return True
    for lo, hi in _PLAIN_IGNORABLE_RANGES:
        if lo <= cp <= hi:
            return True
    return False


def _plain_safe(text: str) -> str:
    """U9 F2 v2.10: no untrusted text breaks a line, moves cursor, or hides Default_Ignorable / 2028 / 2029 / FFF9-FFFB."""
    # CTRL:plain-no-sanitize
    out: list[str] = []
    for ch in text:
        if _is_plain_hidden_or_ctrl(ch):
            # CTRL:plain-strip-invisible
            # CTRL:plain-wrong-spelling
            out.append(f"<U+{ord(ch):04X}>")
        else:
            out.append(ch)
    return "".join(out)


def scrub_key(text: str, secret_key: str | None) -> str:
    if secret_key and secret_key in text:
        return text.replace(secret_key, "<redacted>")
    return text


# ---------------------------------------------------------------------------
# U3 J1-J4 JSON profile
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
                        parts.append(chr(0x10000 + ((code - 0xD800) << 10) + (low - 0xDC00)))
                    elif 0xDC00 <= code <= 0xDFFF:
                        raise JsonError("malformed")
                    else:
                        parts.append(chr(code))
                else:
                    raise JsonError("malformed")
            else:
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
            if raw_num == "-0" or (pos < n and text[pos] in ".eE") or len(raw_num) > 17:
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
    val = decode_json(raw)
    if canonical_json(val) != raw:
        raise JsonError("noncanonical")
    return val


# ---------------------------------------------------------------------------
# U8 A1-A3 Archive + B1-B2 Manifest/Bundle + D1-D3 Take/Unpack
# ---------------------------------------------------------------------------

def valid_segment(seg: str) -> bool:
    if not seg or _SEG_RE.fullmatch(seg) is None:
        return False
    if seg[0] in (".", "-") or seg[-1] == ".":
        return False
    return seg.split(".", 1)[0].lower() not in DEVICES


def valid_path(path: str) -> bool:
    if not isinstance(path, str):
        return False
    try:
        raw = path.encode("ascii")
    except UnicodeEncodeError:
        return False
    if not (1 <= len(raw) <= MAX_PATH):
        return False
    return all(valid_segment(s) for s in path.split("/"))


@dataclass
class _TrieNode:
    exact: str
    is_file: bool
    children: dict[str, _TrieNode]


def paths_compatible(paths: list[str]) -> bool:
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
                if node.exact != seg or node.is_file or last:
                    return False
            cur = node.children
    return True


def padded_size(n: int) -> int:
    return ((n + 511) // 512) * 512


def archive_size(content: list[tuple[str, bytes]]) -> int:
    return sum(512 + padded_size(len(data)) for _, data in content) + 1024


def proper_paths(paths: list[str]) -> bool:
    if not (1 <= len(paths) <= MAX_FILES) or paths[0] != "manifest.json":
        return False
    if not all(valid_path(p) for p in paths):
        return False
    others = [p.encode("ascii") for p in paths[1:]]
    for i in range(len(others) - 1):
        if not (others[i] < others[i + 1]):
            return False
    return paths_compatible(paths)


def proper_content(content: list[tuple[str, bytes]]) -> bool:
    return proper_paths([p for p, _ in content]) and archive_size(content) <= MAX_ARCHIVE


def header_bytes(name: bytes, size: int) -> bytes:
    prefix = (
        name.ljust(100, b"\x00")
        + b"0000644\x00"
        + b"0000000\x00"
        + b"0000000\x00"
        + f"{size:011o}".encode("ascii") + b"\x00"
        + b"00000000000\x00"
    )
    suffix = b"0" + b"\x00" * 100 + b"ustar\x0000" + b"\x00" * 247
    chk = sum(prefix + b"        " + suffix)
    return prefix + f"{chk:06o}".encode("ascii") + b"\x00 " + suffix


def pack_raw(content: list[tuple[str, bytes]]) -> bytes:
    parts: list[bytes] = []
    for path, data in content:
        parts.append(header_bytes(path.encode("utf-8"), len(data)))
        parts.append(data)
        rem = len(data) % 512
        if rem:
            parts.append(b"\x00" * (512 - rem))
    parts.append(b"\x00" * 1024)
    return b"".join(parts)


def write_archive(content: list[tuple[str, bytes]]) -> bytes | None:
    if not proper_content(content):
        return None
    return pack_raw(content)


def read_archive(raw: bytes) -> list[tuple[str, bytes]] | None:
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
        content.append((name, raw[pos + 512:pos + 512 + size]))
        pos += 512 + pad_total
    if pos + 1024 != total or not proper_content(content) or pack_raw(content) != raw:
        return None
    return content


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


def is_token(v: Any) -> bool:
    return isinstance(v, str) and _TOKEN_RE.fullmatch(v) is not None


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
    if not isinstance(v, str) or not (1 <= len(v.encode("utf-8")) <= 1024):
        return False
    return all(ord(c) >= 0x20 and ord(c) != 0x7F for c in v)


def _strict_keys(obj: Any, required: set[str], optional: set[str] | None = None) -> bool:
    if not isinstance(obj, dict):
        return False
    ks = set(obj.keys())
    return required <= ks <= (required if optional is None else (required | optional))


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
    if not (is_ident(obj["spec_id"]) and is_lean_name(obj["declaration"]) and obj["coverage"] in ("full", "partial")):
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


def piece_count(total_bytes: int) -> int:
    return (total_bytes + PIECE_SIZE - 1) // PIECE_SIZE


def piece_size(total_bytes: int, index: int, count: int) -> int:
    return PIECE_SIZE if index + 1 < count else total_bytes - (count - 1) * PIECE_SIZE


def read_manifest(raw: bytes) -> J | None:
    if len(raw) > MAX_MANIFEST:
        return None
    try:
        m = decode_canonical(raw)
    except JsonError:
        return None
    req = {"format", "entry", "files", "profile", "proofs", "exports"}
    if not _strict_keys(m, req, {"third_party"}):
        return None
    if m["format"] != "fvapi.bundle.v1" or not is_profile_id(m["profile"]):
        return None
    entry = _check_entry_common(m["entry"], strict=True, require_terms=True)
    if entry is None:
        return None
    targets = entry["targets"]
    for i in range(len(targets) - 1):
        if not (_target_tuple(targets[i]) < _target_tuple(targets[i + 1])):
            return None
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
    exports = m["exports"]
    if not isinstance(exports, list) or not (1 <= len(exports) <= MAX_EXPORTS):
        return None
    seen_sha: set[str] = set()
    for x in exports:
        if not _strict_keys(x, {"axioms", "bytes", "pieces", "sha256"}):
            return None
        if not (is_pos(x["bytes"]) and is_sha256(x["sha256"])) or x["sha256"] in seen_sha:
            return None
        seen_sha.add(x["sha256"])
        ax = x["axioms"]
        if not isinstance(ax, list) or len(ax) > MAX_AXIOMS or not all(is_lean_name(a) for a in ax) or not _strictly_ascending_bytes(ax):
            return None
        ps = x["pieces"]
        if not isinstance(ps, list) or not (1 <= len(ps) <= MAX_PIECES) or len(ps) != piece_count(x["bytes"]):
            return None
        if not all(is_sha256(p) for p in ps):
            return None
    proofs = m["proofs"]
    if not isinstance(proofs, list) or len(proofs) != len(targets):
        return None
    next_export = 0
    for p in proofs:
        if not _strict_keys(p, {"axioms", "export"}):
            return None
        ax = p["axioms"]
        if not isinstance(ax, list) or len(ax) > MAX_AXIOMS or not all(is_lean_name(a) for a in ax) or not _strictly_ascending_bytes(ax):
            return None
        k = p["export"]
        if type(k) is not int or k < 0 or k >= len(exports) or k > next_export:
            return None
        if k == next_export:
            next_export += 1
    if next_export != len(exports):
        return None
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
            if t["path"] in seen_tp:
                return None
            while fi < len(f_paths) and f_paths[fi] != t["path"]:
                fi += 1
            if fi >= len(f_paths):
                return None
            seen_tp.add(t["path"])
            fi += 1
    return m


@dataclass(frozen=True)
class Bundle:
    manifest: J
    content: list[tuple[str, bytes]]
    archive_sha256: str
    packed_bytes: int
    unpacked_bytes: int


def read_bundle(raw: bytes) -> Bundle | None:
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
    unpacked = len(manifest_bytes)
    for (path, data), rec in zip(others, listed, strict=True):
        if rec["path"] != path or rec["bytes"] != len(data) or rec["sha256"] != sha256_hex(data):
            return None
        unpacked += len(data)
    return Bundle(
        manifest=manifest,
        content=content,
        archive_sha256=sha256_hex(raw),
        packed_bytes=len(raw),
        unpacked_bytes=unpacked,
    )


def take_object_counts(kind: str, expected_bytes: int, expected_sha256: str, data: bytes) -> bool:
    cap = MAX_ARCHIVE if kind == "archive" else PIECE_SIZE
    if type(expected_bytes) is not int or not (1 <= expected_bytes <= cap) or not is_sha256(expected_sha256):
        return False
    # CTRL:sum-not-checked
    return len(data) == expected_bytes and sha256_hex(data) == expected_sha256


def take_export_counts(exp_rec: J, piece_datas: list[bytes]) -> bytes | None:
    ps = exp_rec["pieces"]
    n = len(ps)
    if len(piece_datas) != n:
        return None
    for i, (want_sha, data) in enumerate(zip(ps, piece_datas, strict=True)):
        if not take_object_counts("piece", piece_size(exp_rec["bytes"], i, n), want_sha, data):
            return None
    whole = b"".join(piece_datas)
    if len(whole) != exp_rec["bytes"] or sha256_hex(whole) != exp_rec["sha256"]:
        return None
    return whole


def take_hit_agrees(bundle: Bundle, hit: J) -> bool:
    # CTRL:hit-agree-skipped
    entry = bundle.manifest["entry"]
    bref = hit["bundle"]
    return (
        hit["entry"] == entry["id"]
        and hit["revision"] == entry["revision"]
        and bref["sha256"] == bundle.archive_sha256
        and bref["packed_bytes"] == bundle.packed_bytes
        and bref["unpacked_bytes"] == bundle.unpacked_bytes
    )


def take_hit_keys_match(bundle: Bundle, keys_body: J) -> bool:
    # CTRL:hit-keys-not-checked
    entry = bundle.manifest["entry"]
    targets: list[J] = entry["targets"]
    if "spec_id" in keys_body:
        if not any(t["spec_id"] == keys_body["spec_id"] for t in targets):
            return False
    if "statement_digest" in keys_body:
        if not any(t["statement_digest"] == keys_body["statement_digest"] for t in targets):
            return False
    if "artifact_sha256" in keys_body:
        if entry["subject"].get("artifact_sha256") != keys_body["artifact_sha256"]:
            return False
    return True


def take_entry_agrees(bundle: Bundle, entry_resp: J) -> bool:
    # CTRL:entry-agree-skipped
    bref = entry_resp["bundle"]
    proj = _check_entry_common(entry_resp, strict=False, require_terms=False)
    if proj is None:
        return False
    return (
        proj == bundle.manifest["entry"]
        and bref["sha256"] == bundle.archive_sha256
        and bref["packed_bytes"] == bundle.packed_bytes
        and bref["unpacked_bytes"] == bundle.unpacked_bytes
    )


def unpack_bundle(content: list[tuple[str, bytes]], dst: Path) -> None:
    """U8 D2 safe unpack: random sibling 0700, dirfd-relative O_CREAT|O_EXCL 0600, atomic rename."""
    if not proper_content(content):
        raise ValueError("improper archive content")
    parent = dst.parent
    if not parent.is_dir():
        raise OSError(errno.ENOENT, "parent directory does not exist", str(parent))
    if dst.exists() or dst.is_symlink():
        raise FileExistsError(errno.EEXIST, "target path already exists", str(dst))

    stage = parent / f".fvapi-unpack-{secrets.token_hex(8)}"
    os.mkdir(stage, 0o700)
    made_dirs: list[Path] = []
    try:
        dir_fds: dict[str, int] = {}
        root_fd = os.open(stage, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
        dir_fds[""] = root_fd
        try:
            for path, _ in content:
                segs = path.split("/")
                cur = ""
                for seg in segs[:-1]:
                    nxt = seg if not cur else f"{cur}/{seg}"
                    if nxt not in dir_fds:
                        os.mkdir(seg, 0o700, dir_fd=dir_fds[cur])
                        made_dirs.append(stage / nxt)
                        dir_fds[nxt] = os.open(seg, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW, dir_fd=dir_fds[cur])
                    cur = nxt
            for path, data in content:
                parent_rel, _, name = path.rpartition("/")
                fd = os.open(
                    name,
                    os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW,
                    0o600,
                    dir_fd=dir_fds[parent_rel],
                )
                try:
                    view = memoryview(data)
                    written = 0
                    while written < len(view):
                        n = os.write(fd, view[written:])
                        if n <= 0:
                            raise OSError(errno.EIO, "short write")
                        written += n
                finally:
                    os.close(fd)
        finally:
            for fd in dir_fds.values():
                os.close(fd)
        if dst.exists() or dst.is_symlink():
            raise FileExistsError(errno.EEXIST, "target path already exists", str(dst))
        os.rename(stage, dst)
    except Exception:
        shutil.rmtree(stage, ignore_errors=True)
        raise


# ---------------------------------------------------------------------------
# Wire response validation (docs/api.md § Decision order + U3 W)
# ---------------------------------------------------------------------------

def _check_bundle_ref(obj: Any) -> J | None:
    if not isinstance(obj, dict) or not {"sha256", "path", "packed_bytes", "unpacked_bytes"} <= set(obj.keys()):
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


def _check_entry_ref(obj: Any) -> J | None:
    if not isinstance(obj, dict) or not (is_ident(obj.get("id")) and is_pos(obj.get("revision"))):
        return None
    return {"id": obj["id"], "revision": obj["revision"]}


def _check_matches(obj: Any, *, first_page: bool) -> J | None:
    if not isinstance(obj, dict) or not {"count", "items"} <= set(obj.keys()):
        return None
    count = obj["count"]
    items = obj["items"]
    if not is_nat(count) or not isinstance(items, list) or len(items) > 1000:
        return None
    clean_items: list[J] = []
    for it in items:
        er = _check_entry_ref(it)
        if er is None:
            return None
        clean_items.append(er)
    if len(clean_items) > count:
        return None
    has_next = "next_cursor" in obj
    if has_next:
        if not is_cursor(obj["next_cursor"]) or not (0 < len(clean_items) < count):
            return None
    if first_page and has_next != (len(clean_items) < count):
        return None
    out: J = {"count": count, "items": clean_items}
    if has_next:
        out["next_cursor"] = obj["next_cursor"]
    return out


def _check_key_match(obj: Any) -> J | None:
    if not isinstance(obj, dict) or not {"key", "value", "matched", "matched_count"} <= set(obj.keys()):
        return None
    k = obj["key"]
    v = obj["value"]
    if k == "spec_id":
        ok_v = is_ident(v)
    elif k == "artifact_sha256":
        ok_v = is_sha256(v)
    elif k == "statement_digest":
        ok_v = is_digest(v)
    else:
        return None
    if not ok_v:
        return None
    matched = obj["matched"]
    mc = obj["matched_count"]
    if not isinstance(matched, list) or len(matched) > 100 or not is_nat(mc) or len(matched) > mc:
        return None
    clean_m: list[J] = []
    for it in matched:
        er = _check_entry_ref(it)
        if er is None:
            return None
        clean_m.append(er)
    has_next = "next_cursor" in obj
    if has_next and not is_cursor(obj["next_cursor"]):
        return None
    if has_next != (len(clean_m) < mc):
        return None
    out: J = {"key": k, "matched": clean_m, "matched_count": mc, "value": v}
    if has_next:
        out["next_cursor"] = obj["next_cursor"]
    return out


def _check_row_ref(obj: Any) -> J | None:
    if not isinstance(obj, dict):
        return None
    if not (is_token(obj.get("id")) and obj.get("state") in ("queued", "being_proved", "added", "declined")):
        return None
    return {"id": obj["id"], "state": obj["state"]}


@dataclass(frozen=True)
class WireDecision:
    kind: str  # "ok" | "error" | "bad_response" | "unsupported"
    status: int = 0
    value: Any = None
    error: str = ""
    detail: str = ""
    features: list[str] = field(default_factory=list)


COMMON_ERROR_STATUS: dict[int, set[str]] = {
    400: {"malformed", "duplicate_key", "unknown_key"},
    401: {"unauthorized"},
    413: {"too_large"},
    500: {"internal"},
    503: {"busy"},
}


def decide_response(route: str, status: int, body: bytes) -> WireDecision:
    """docs/api.md Client decision order (stages 1-4)."""
    if route == "bundle" and status == 200:
        return WireDecision(kind="ok", status=200, value=body)
    try:
        obj = decode_json(body)
    except JsonError:
        return WireDecision(kind="bad_response", status=status, detail="response body is not valid JSON")
    if not isinstance(obj, dict):
        return WireDecision(kind="bad_response", status=status, detail="response body is not a JSON object")

    # Stage 2: required_features
    if "required_features" in obj:
        rf = obj["required_features"]
        if not isinstance(rf, list) or len(rf) > 32 or not all(is_ident(x) for x in rf) or len(set(rf)) != len(rf):
            return WireDecision(kind="bad_response", status=status, detail="malformed required_features")
        # CTRL:required-features-ignored
        if rf:
            return WireDecision(kind="unsupported", status=status, features=list(rf), detail=f"unsupported features: {', '.join(rf)}")

    # Stage 3 & 4: route + status specific
    if status == 200:
        if route == "lookup":
            if obj.get("outcome") != "hit" or not (is_ident(obj.get("entry")) and is_pos(obj.get("revision"))):
                return WireDecision(kind="bad_response", status=status, detail="malformed lookup hit")
            bref = _check_bundle_ref(obj.get("bundle"))
            om = _check_matches(obj.get("other_matches"), first_page=True)
            if bref is None or om is None:
                return WireDecision(kind="bad_response", status=status, detail="malformed lookup hit members")
            return WireDecision(
                kind="ok",
                status=200,
                value={"bundle": bref, "entry": obj["entry"], "other_matches": om, "outcome": "hit", "revision": obj["revision"]},
            )
        if route == "entry":
            if type(obj.get("has_checker")) is not bool or obj["has_checker"] != ("checker" in obj):
                return WireDecision(kind="bad_response", status=status, detail="malformed entry has_checker")
            if not is_nat(obj.get("admitted_ms")):
                return WireDecision(kind="bad_response", status=status, detail="malformed entry admitted_ms")
            bref = _check_bundle_ref(obj.get("bundle"))
            common = _check_entry_common(obj, strict=False, require_terms=False)
            if bref is None or common is None:
                return WireDecision(kind="bad_response", status=status, detail="malformed entry body")
            common["has_checker"] = obj["has_checker"]
            common["bundle"] = bref
            common["admitted_ms"] = obj["admitted_ms"]
            return WireDecision(kind="ok", status=200, value=common)
        return WireDecision(kind="bad_response", status=status, detail="unexpected 200")

    # Error responses
    allowed_codes: set[str] = set(COMMON_ERROR_STATUS.get(status, set()))
    if route == "lookup":
        if status == 400:
            allowed_codes |= {"empty_query", "unsupported"}
        elif status == 404:
            allowed_codes.add("miss")
    elif route == "entry":
        if status == 404:
            allowed_codes.add("unknown_entry")
    elif route == "bundle":
        if status == 404:
            allowed_codes.add("unknown_bundle")

    err_code = obj.get("error")
    detail = obj.get("detail")
    if not (isinstance(err_code, str) and err_code in allowed_codes and isinstance(detail, str) and is_text(detail, 0, 4096)):
        return WireDecision(kind="bad_response", status=status, detail=f"unexpected status {status} or error code")

    if route == "lookup" and status == 404 and err_code == "miss":
        raw_keys = obj.get("keys")
        row = _check_row_ref(obj.get("row"))
        if not isinstance(raw_keys, list) or not (1 <= len(raw_keys) <= 3) or row is None:
            return WireDecision(kind="bad_response", status=status, detail="malformed miss body")
        clean_keys: list[J] = []
        for km in raw_keys:
            ck = _check_key_match(km)
            if ck is None:
                return WireDecision(kind="bad_response", status=status, detail="malformed miss key match")
            clean_keys.append(ck)
        return WireDecision(
            kind="error",
            status=404,
            error="miss",
            detail=detail,
            value={"detail": detail, "error": "miss", "keys": clean_keys, "row": row},
        )

    return WireDecision(kind="error", status=status, error=err_code, detail=detail, value={"detail": detail, "error": err_code})


# ---------------------------------------------------------------------------
# U5 D1 / D3 Lean name parsing + U9 D3/D4 String.toName round-trip check
# ---------------------------------------------------------------------------

def parse_lean_name_u5(text: str) -> list[tuple[str, Any]] | None:
    """Decode Lean name literal (U5 D1: `A.b`, `A.«b c»`, numeric segments), never anonymous."""
    if not text or any(ord(c) < 0x20 or ord(c) == 0x7F for c in text):
        return None
    parts: list[tuple[str, Any]] = []
    i = 0
    n = len(text)
    while i < n:
        if text[i] == "«":
            end = text.find("»", i + 1)
            if end < 0:
                return None
            seg = text[i + 1:end]
            parts.append(("str", seg))
            i = end + 1
            if i < n:
                if text[i] != ".":
                    return None
                i += 1
                if i == n:
                    return None
        else:
            dot = text.find(".", i)
            seg = text[i:] if dot < 0 else text[i:dot]
            if not seg or "«" in seg or "»" in seg or any(c.isspace() for c in seg):
                return None
            if seg.isdigit() and (len(seg) == 1 or seg[0] != "0"):
                parts.append(("num", int(seg)))
            else:
                parts.append(("str", seg))
            if dot < 0:
                break
            i = dot + 1
            if i == n:
                return None
    if not parts:
        return None
    if len(parts) == 1 and parts[0] == ("str", "[anonymous]"):
        return None
    return parts


def lean_name_to_plain(parts: list[tuple[str, Any]]) -> str:
    """Format name without guillemets (nanoda / D4)."""
    return ".".join(str(v) for _, v in parts)


def lean_name_roundtrips_toname(parts: list[tuple[str, Any]]) -> bool:
    """Check if Lean 4.35 String.toName returns this exact Name from Name.toString."""
    for kind, val in parts:
        if kind == "str":
            if val == "" or "»" in val or (val.startswith("«") and val.endswith("»")):
                return False
    return True


def is_sorry_ax_name(parts: list[tuple[str, Any]]) -> bool:
    # CTRL:sorry-axiom-allowed
    return len(parts) == 1 and parts[0] == ("str", "sorryAx")


def parse_axioms_arg(raw: str | None) -> list[str] | None:
    """D4: parse --axioms string; returns None on usage error."""
    if raw is None:
        return list(DEFAULT_AXIOMS)
    if raw == "":
        return []
    out: list[str] = []
    for item in raw.split(","):
        parts = parse_lean_name_u5(item)
        if parts is None or not lean_name_roundtrips_toname(parts) or is_sorry_ax_name(parts):
            return None
        plain = lean_name_to_plain(parts)
        if plain not in out:
            out.append(plain)
    return out


# ---------------------------------------------------------------------------
# U2 P2 + D131 Profile validation + U2 Regex subset
# ---------------------------------------------------------------------------

def _find_builtin_profile_path() -> Path | None:
    here = Path(__file__).resolve()
    for anc in (here.parent, *here.parents):
        cand = anc / "verify" / "profile.json"
        if cand.is_file():
            return cand
    cwd_cand = Path.cwd() / "verify" / "profile.json"
    if cwd_cand.is_file():
        return cwd_cand
    return None


def load_builtin_profile() -> J | None:
    p = _find_builtin_profile_path()
    if p is None:
        return None
    try:
        v = decode_json(p.read_bytes())
        return v if isinstance(v, dict) else None
    except (OSError, JsonError):
        return None


def _is_valid_pinned_path(p: Any) -> bool:
    if not isinstance(p, str) or not p or "\x00" in p:
        return False
    if p.startswith("{lean_prefix}/"):
        return "{lean_prefix}" not in p[len("{lean_prefix}/"):]
    return p.startswith("/") and "{lean_prefix}" not in p


def _template_has_placeholder(val: Any, needle: str) -> bool:
    if isinstance(val, str):
        return needle in val
    if isinstance(val, list):
        return any(_template_has_placeholder(x, needle) for x in val)
    if isinstance(val, dict):
        return any(_template_has_placeholder(v, needle) for v in val.values())
    return False


def validate_caller_profile(obj: Any) -> tuple[bool, str]:
    """U2 P2 checkProfile .caller + D131 schema 2."""
    if not isinstance(obj, dict):
        return False, "profile must be a JSON object"
    if obj.get("version") != 2:
        return False, "version must be 2"
    pid = obj.get("id")
    if not is_profile_id(pid):
        return False, "invalid id"
    body = {k: v for k, v in obj.items() if k != "id"}
    want_id = "sha256:" + sha256_hex(canonical_json(body))
    if pid != want_id:
        return False, "id digest mismatch"
    if obj.get("export_format") != "fvapi.export.v1":
        return False, "export_format must be fvapi.export.v1"
    if obj.get("policy_version") != 1:
        return False, "policy_version must be 1"
    if not isinstance(obj.get("toolchain"), str) or not obj["toolchain"]:
        return False, "missing toolchain"
    rt = obj.get("runtime")
    if not isinstance(rt, dict) or not is_sha256(rt.get("sha256")) or not is_pos(rt.get("files")):
        return False, "invalid runtime"
    exp = obj.get("exporter")
    if not isinstance(exp, dict) or not _is_valid_pinned_path(exp.get("executable")) or not is_sha256(exp.get("sha256")):
        return False, "invalid exporter"
    cmp_ = obj.get("comparator")
    if (
        not isinstance(cmp_, dict)
        or not _is_valid_pinned_path(cmp_.get("executable"))
        or not is_sha256(cmp_.get("sha256"))
        or not isinstance(cmp_.get("source"), str)
        or not is_sha256(cmp_.get("source_sha256"))
        or not isinstance(cmp_.get("targets"), list)
        or not all(isinstance(t, str) and t for t in cmp_["targets"])
    ):
        return False, "invalid comparator"
    caps = obj.get("caps")
    if not isinstance(caps, dict):
        return False, "missing caps"
    for ck in ("export_ms", "comparator_ms", "memory_bytes", "keep_bytes", "output_bytes", "tmp_bytes"):
        if not is_pos(caps.get(ck)):
            return False, f"invalid caps.{ck}"
    if caps["keep_bytes"] > caps["output_bytes"]:
        return False, "caps.keep_bytes > caps.output_bytes"
    rc = obj.get("recheck")
    if (
        not isinstance(rc, dict)
        or rc.get("package") != "fvaRecheck"
        or not isinstance(rc.get("version"), str)
        or not isinstance(rc.get("tag"), str)
        or not (isinstance(rc.get("commit"), str) and _HEX40_RE.fullmatch(rc["commit"]))
        or not (isinstance(rc.get("tree"), str) and _HEX40_RE.fullmatch(rc["tree"]))
        or not is_sha256(rc.get("source_key"))
        or not is_sha256(rc.get("files_sha256"))
        or rc.get("mode") not in ("full", "off")
    ):
        return False, "invalid recheck"
    kernels = obj.get("kernels")
    if not isinstance(kernels, list) or not kernels:
        return False, "kernels must be nonempty"
    seen_names: set[str] = set()
    has_default = False
    has_indep = False
    for idx, k in enumerate(kernels):
        if not isinstance(k, dict):
            return False, f"kernels[{idx}] invalid"
        kname = k.get("name")
        if not isinstance(kname, str) or kname not in LINEAGES or kname in seen_names:
            return False, f"kernels[{idx}].name invalid or duplicate"
        seen_names.add(kname)
        if kname == "leanchecker":
            has_default = True
        if LINEAGES[kname] != "lean":
            has_indep = True
        if not _is_valid_pinned_path(k.get("executable")) or not is_sha256(k.get("sha256")):
            return False, f"kernels[{idx}].executable/sha256 invalid"
        if not is_pos(k.get("timeout_ms")):
            return False, f"kernels[{idx}].timeout_ms invalid"
        args = k.get("args")
        if not isinstance(args, list) or not all(isinstance(a, str) for a in args):
            return False, f"kernels[{idx}].args invalid"
        has_cfg_ref = any("{config}" in a for a in args)
        has_tpl = "config_template" in k
        if has_cfg_ref != has_tpl:
            return False, f"kernels[{idx}] config_template/reference mismatch"
        reaches_export = any("{export}" in a for a in args) or (has_tpl and _template_has_placeholder(k["config_template"], "{export}"))
        if not reaches_export:
            return False, f"kernels[{idx}].args does not reach export"
        env_map = k.get("env")
        if not isinstance(env_map, dict) or not all(
            isinstance(ek, str) and ek and "=" not in ek and "\x00" not in ek and isinstance(ev, str) and "\x00" not in ev
            for ek, ev in env_map.items()
        ):
            return False, f"kernels[{idx}].env invalid"
        if "libraries" in k:
            libs = k["libraries"]
            if not isinstance(libs, list):
                return False, f"kernels[{idx}].libraries invalid"
            for lib in libs:
                if not isinstance(lib, dict) or not _is_valid_pinned_path(lib.get("path")) or not is_sha256(lib.get("sha256")):
                    return False, f"kernels[{idx}].libraries entry invalid"
        smap = k.get("status_map")
        if not isinstance(smap, dict) or not smap:
            return False, f"kernels[{idx}].status_map invalid"
        for code_s, st in smap.items():
            if not (isinstance(code_s, str) and code_s.isdigit() and 0 <= int(code_s) <= 128 and st in ("accept", "reject", "decline")):
                return False, f"kernels[{idx}].status_map invalid entry"
    if not (has_default and has_indep):
        return False, "kernels must include leanchecker and an independent lineage"
    return True, ""


def _match_line_pattern(pattern: str, text: str) -> tuple[bool, str | None]:
    """Match pattern line-by-line (U2 P2/G1)."""
    try:
        rx = re.compile(pattern)
    except re.error:
        return False, None
    for line in text.split("\n"):
        if line.endswith("\r"):
            line = line[:-1]
        m = rx.search(line)
        if m is not None:
            cap = m.group(1) if m.lastindex and m.lastindex >= 1 else None
            return True, cap
    return False, None


# ---------------------------------------------------------------------------
# Section A: Settings
# ---------------------------------------------------------------------------

class UsageError(Exception):
    def __init__(self, detail: str, cause: str | None = None, code: str = "usage", exit_code: int = 2):
        super().__init__(detail)
        self.detail = detail
        self.cause = cause
        self.code = code
        self.exit_code = exit_code


@dataclass
class Settings:
    url: str | None
    scheme: str | None
    key: str | None
    ca_path: Path | None
    profile: J
    profile_source: str
    cache_dir: Path
    lean_sysroot: Path | None
    jobs: int


def _config_dir() -> Path | None:
    xdg = os.environ.get("XDG_CONFIG_HOME", "")
    if xdg.startswith("/"):
        return Path(xdg) / "fvapi"
    home = os.environ.get("HOME", "")
    if home:
        return Path(home) / ".config" / "fvapi"
    return None


def _validate_url(raw: str, source: str) -> tuple[str, str]:
    if not raw or any(ord(c) < 0x20 or ord(c) >= 0x7F for c in raw):
        raise UsageError(f"invalid URL in {source}")
    m = _URL_SPLIT_RE.fullmatch(raw)
    if m is None:
        raise UsageError(f"invalid URL syntax in {source}")
    scheme, host, port_s, _slash = m.groups()
    if scheme == "http":
        # CTRL:http-non-loopback
        if host not in ("127.0.0.1", "[::1]"):
            raise UsageError(f"http:// is only allowed for 127.0.0.1 and [::1] ({source})")
    else:
        if not (_HOST_DNS_RE.fullmatch(host) or _HOST_V6_RE.fullmatch(host)):
            raise UsageError(f"invalid host in {source}")
    if port_s is not None:
        if len(port_s) > 5 or port_s.startswith("0") or not (1 <= int(port_s) <= 65535):
            raise UsageError(f"invalid port in {source}")
    origin = f"{scheme}://{host}" + (f":{port_s}" if port_s is not None else "")
    return origin, scheme


def _read_key_file(path: Path, source: str) -> str:
    try:
        raw = path.read_bytes()
    except OSError:
        raise UsageError(f"cannot read key file ({source}: {path})") from None
    if len(raw) > 84:
        raise UsageError(f"invalid key format ({source}: {path})")
    if raw.endswith(b"\n"):
        raw = raw[:-1]
    try:
        txt = raw.decode("ascii")
    except UnicodeDecodeError:
        raise UsageError(f"invalid key format ({source}: {path})") from None
    if _KEY_RE.fullmatch(txt) is None:
        raise UsageError(f"invalid key format ({source}: {path})")
    return txt


def _has_pem_cert(raw: bytes) -> bool:
    start = raw.find(b"-----BEGIN CERTIFICATE-----")
    if start < 0:
        return False
    end = raw.find(b"-----END CERTIFICATE-----", start + len(b"-----BEGIN CERTIFICATE-----"))
    if end < 0:
        return False
    body = raw[start + len(b"-----BEGIN CERTIFICATE-----"):end].strip()
    return len(body) > 0


def load_settings(*, profile_flag: str | None = None, need_network: bool = False, need_profile: bool = False) -> Settings:
    cfg_dir = _config_dir()

    # URL: FVAPI_URL | config/url
    url_val: str | None = None
    scheme_val: str | None = None
    env_url = os.environ.get("FVAPI_URL", "")
    url_file = (cfg_dir / "url") if cfg_dir is not None else None
    if env_url:
        url_val, scheme_val = _validate_url(env_url, f"FVAPI_URL (file {url_file})")
    elif url_file is not None and (url_file.exists() or url_file.is_symlink()):
        try:
            raw_u = url_file.read_bytes()
        except OSError:
            raise UsageError(f"cannot read FVAPI_URL file {url_file}") from None
        if raw_u.endswith(b"\n"):
            raw_u = raw_u[:-1]
        try:
            u_txt = raw_u.decode("ascii")
        except UnicodeDecodeError:
            raise UsageError(f"invalid FVAPI_URL file {url_file}") from None
        url_val, scheme_val = _validate_url(u_txt, f"FVAPI_URL ({url_file})")

    # Key: FVAPI_KEY_FILE | config/key
    key_val: str | None = None
    env_key = os.environ.get("FVAPI_KEY_FILE", "")
    key_file = (cfg_dir / "key") if cfg_dir is not None else None
    if env_key:
        key_val = _read_key_file(Path(env_key), "FVAPI_KEY_FILE")
    elif key_file is not None and (key_file.exists() or key_file.is_symlink()):
        key_val = _read_key_file(key_file, f"FVAPI_KEY_FILE ({key_file})")

    if need_network:
        if url_val is None:
            raise UsageError(f"missing FVAPI_URL (or {url_file})")
        if key_val is None:
            raise UsageError(f"missing FVAPI_KEY_FILE (or {key_file})")

    # CA: FVAPI_CA | config/ca.pem (A1 v2.3: must contain a certificate)
    ca_path: Path | None = None
    env_ca = os.environ.get("FVAPI_CA", "")
    cfg_ca = (cfg_dir / "ca.pem") if cfg_dir is not None else None
    if env_ca:
        p = Path(env_ca)
        try:
            if not p.is_file():
                raise UsageError(f"FVAPI_CA is not a readable file: {p}")
            raw_ca = p.read_bytes()
        except OSError:
            raise UsageError(f"cannot read FVAPI_CA: {p}") from None
        if not _has_pem_cert(raw_ca):
            raise UsageError(f"FVAPI_CA file contains no certificate: {p}")
        ca_path = p
    elif cfg_ca is not None and (cfg_ca.exists() or cfg_ca.is_symlink()):
        try:
            if not cfg_ca.is_file():
                raise UsageError(f"FVAPI_CA config file is not a regular file: {cfg_ca}")
            raw_ca = cfg_ca.read_bytes()
        except OSError:
            raise UsageError(f"cannot read FVAPI_CA config file: {cfg_ca}") from None
        if not _has_pem_cert(raw_ca):
            raise UsageError(f"FVAPI_CA config file contains no certificate: {cfg_ca}")
        ca_path = cfg_ca

    # Profile: --profile | FVAPI_PROFILE | config/profile.json | built-in
    profile_obj: J = {}
    profile_src = "built-in"
    env_prof = os.environ.get("FVAPI_PROFILE", "")
    cfg_prof = (cfg_dir / "profile.json") if cfg_dir is not None else None
    chosen_prof: tuple[Path, str] | None = None
    if profile_flag is not None:
        chosen_prof = (Path(profile_flag), "--profile")
    elif env_prof:
        chosen_prof = (Path(env_prof), "FVAPI_PROFILE")
    elif cfg_prof is not None and (cfg_prof.exists() or cfg_prof.is_symlink()):
        chosen_prof = (cfg_prof, f"FVAPI_PROFILE ({cfg_prof})")

    if chosen_prof is not None:
        ppath, psrc = chosen_prof
        try:
            raw_p = ppath.read_bytes()
        except OSError:
            raise UsageError(f"cannot read profile ({psrc}: {ppath})") from None
        try:
            parsed = decode_json(raw_p)
        except JsonError:
            raise UsageError(f"invalid profile JSON ({psrc}: {ppath})") from None
        ok, why = validate_caller_profile(parsed)
        if not ok or not isinstance(parsed, dict):
            raise UsageError(f"invalid profile ({psrc}: {ppath}): {why}")
        profile_obj = parsed
        profile_src = str(ppath)
    else:
        loaded_prof = load_builtin_profile()
        if loaded_prof is None and need_profile:
            raise UsageError("built-in verification profile not available; set FVAPI_PROFILE or --profile")
        if loaded_prof is not None:
            profile_obj = loaded_prof

    # Lean sysroot: FVAPI_LEAN_SYSROOT | default
    sysroot: Path | None = None
    env_sr = os.environ.get("FVAPI_LEAN_SYSROOT", "")
    if env_sr:
        sr = Path(env_sr)
        if not sr.is_dir():
            raise UsageError(f"FVAPI_LEAN_SYSROOT is not a directory: {sr}")
        sysroot = sr

    # Jobs: FVAPI_JOBS 1..16
    env_jobs = os.environ.get("FVAPI_JOBS", "")
    if env_jobs:
        if not re.fullmatch(r"[1-9][0-9]?", env_jobs) or not (1 <= int(env_jobs) <= 16):
            raise UsageError(f"FVAPI_JOBS must be 1..16, got {env_jobs!r}")
        jobs = int(env_jobs)
    else:
        jobs = max(1, min(3, (os.cpu_count() or 2) // 2))

    # Cache: FVAPI_CACHE | $XDG_CACHE_HOME/fvapi (absolute only) | $HOME/.cache/fvapi (A1 v2.9)
    env_cache = os.environ.get("FVAPI_CACHE", "")
    if env_cache:
        cache_dir = Path(env_cache)
    else:
        xdg_c = os.environ.get("XDG_CACHE_HOME", "")
        if xdg_c.startswith("/"):
            cache_dir = Path(xdg_c) / "fvapi"
        else:
            home = os.environ.get("HOME", "")
            if not home:
                raise UsageError("missing FVAPI_CACHE (and XDG_CACHE_HOME / HOME)")
            cache_dir = Path(home) / ".cache" / "fvapi"

    my_uid = os.getuid()
    if cache_dir.exists() or cache_dir.is_symlink():
        try:
            # A1 v2.9: cache_dir itself may lie behind a symlink; follow with stat()
            # CTRL:cache-link-rejected
            st_cache = cache_dir.stat()
        except OSError as exc:
            raise UsageError(f"FVAPI_CACHE cannot be accessed ({cache_dir}): {exc}") from None
        if not stat.S_ISDIR(st_cache.st_mode):
            raise UsageError(f"FVAPI_CACHE is not a directory: {cache_dir}")
        if st_cache.st_uid != my_uid:
            raise UsageError(f"FVAPI_CACHE belongs to another user: {cache_dir}")
        try:
            existing_entries = list(cache_dir.iterdir())
        except OSError as exc:
            raise UsageError(f"FVAPI_CACHE cannot be read ({cache_dir}): {exc}") from None
        # CTRL:cache-extra-entries-allowed
        for ent in existing_entries:
            try:
                # A1 v2.9: objects or run as a symlink = wrong (lstat does not follow)
                # CTRL:cache-sub-link-allowed
                est = ent.lstat()
            except OSError as exc:
                raise UsageError(f"FVAPI_CACHE entry cannot be accessed ({ent}): {exc}") from None
            if ent.name not in ("objects", "run") or not stat.S_ISDIR(est.st_mode) or est.st_uid != my_uid:
                raise UsageError(f"FVAPI_CACHE holds unexpected entry {ent.name!r}: {cache_dir}")
    else:
        try:
            cache_dir.mkdir(parents=True, mode=0o700, exist_ok=True)
            os.chmod(cache_dir, 0o700)
        except OSError as exc:
            raise UsageError(f"FVAPI_CACHE cannot be created ({cache_dir}): {exc}") from None

    return Settings(
        url=url_val,
        scheme=scheme_val,
        key=key_val,
        ca_path=ca_path,
        profile=profile_obj,
        profile_source=profile_src,
        cache_dir=cache_dir,
        lean_sysroot=sysroot,
        jobs=jobs,
    )


def resolve_sysroot(settings: Settings) -> Path | None:
    if settings.lean_sysroot is not None:
        return settings.lean_sysroot
    # A1 v2.4: first ask sibling `fvapi-digest --release`, if present and prints an existing dir
    helper_exe = Path(sys.argv[0]).parent / "fvapi-digest"
    if helper_exe.is_file():
        try:
            res = subprocess.run([str(helper_exe), "--release"], capture_output=True, text=True, timeout=10, check=False)
            if res.returncode == 0:
                rel_out = res.stdout[:-1] if res.stdout.endswith("\n") else res.stdout
                if rel_out and "\n" not in rel_out:
                    rp = Path(rel_out)
                    if rp.is_dir():
                        return rp
        except OSError:
            pass
    lean_bin = shutil.which("lean")
    if lean_bin:
        try:
            res = subprocess.run([lean_bin, "--print-prefix"], capture_output=True, text=True, timeout=10, check=False)
            if res.returncode == 0 and res.stdout.strip():
                p = Path(res.stdout.strip())
                if p.is_dir():
                    return p
        except OSError:
            pass
    return None


# ---------------------------------------------------------------------------
# Section C: Cache + Run Directory (with flock + stale sweep + permissions)
# ---------------------------------------------------------------------------

def _ensure_dir_0700(path: Path) -> None:
    if not path.exists():
        path.mkdir(parents=True, mode=0o700, exist_ok=True)
    # CTRL:cache-dir-no-chmod
    os.chmod(path, 0o700)


def _force_rmtree(path: Path) -> None:
    def _onexc(func: Any, p: str, _exc: BaseException) -> None:
        try:
            os.chmod(Path(p).parent, 0o700)
            os.chmod(p, 0o700)
            func(p)
        except OSError:
            pass
    shutil.rmtree(path, onexc=_onexc)


class RunContext:
    def __init__(self, cache_dir: Path):
        self.cache_dir = cache_dir
        self.objects_dir = cache_dir / "objects"
        self.runs_dir = cache_dir / "run"
        # CTRL:run-name-not-32hex
        self.run_dir: Path = self.runs_dir / secrets.token_hex(16)
        self._lock_fd: int | None = None

    def __enter__(self) -> RunContext:
        try:
            _ensure_dir_0700(self.cache_dir)
            _ensure_dir_0700(self.objects_dir)
            _ensure_dir_0700(self.runs_dir)
            # CTRL:cache-walks-shards
        except OSError as exc:
            raise UsageError(f"FVAPI_CACHE directories cannot be set to 0700 ({self.cache_dir}): {exc}") from None
        self._sweep_stale()
        os.mkdir(self.run_dir, 0o700)
        os.chmod(self.run_dir, 0o700)
        lock_path = self.run_dir / "lock"
        fd = os.open(lock_path, os.O_CREAT | os.O_RDWR | os.O_NOFOLLOW, 0o600)
        os.chmod(lock_path, 0o600)
        fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
        self._lock_fd = fd
        return self

    def _sweep_stale(self) -> None:
        now = time.time()
        try:
            entries = list(self.runs_dir.iterdir())
        except OSError:
            return
        for entry in entries:
            # CTRL:run-sweep-nonhex
            if not _RUN_DIR_RE.fullmatch(entry.name):
                continue
            if entry.is_symlink() or not entry.is_dir():
                continue
            lock_p = entry / "lock"
            if lock_p.exists() and not lock_p.is_symlink():
                fd: int | None = None
                try:
                    fd = os.open(lock_p, os.O_RDWR | os.O_NOFOLLOW)
                    fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
                except BlockingIOError:
                    continue
                except OSError:
                    continue
                finally:
                    if fd is not None:
                        os.close(fd)
                _force_rmtree(entry)
            else:
                try:
                    age = now - entry.stat().st_mtime
                except OSError:
                    continue
                if age > 3600.0:
                    _force_rmtree(entry)

    def __exit__(self, *exc: Any) -> None:
        if self._lock_fd is not None:
            try:
                os.close(self._lock_fd)
            except OSError:
                pass
            self._lock_fd = None
        if self.run_dir.exists():
            _force_rmtree(self.run_dir)

    def object_path(self, digest: str) -> Path:
        return self.objects_dir / digest[:2] / digest[2:]

    def read_cached(self, kind: str, digest: str, expected_bytes: int | None) -> bytes | None:
        path = self.object_path(digest)
        if not path.exists() and not path.is_symlink():
            return None
        try:
            fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW)
            try:
                st = os.fstat(fd)
                if not stat.S_ISREG(st.st_mode):
                    raise OSError(errno.EINVAL, "not regular")
                cap = MAX_ARCHIVE if kind == "archive" else PIECE_SIZE
                if st.st_size < 1 or st.st_size > cap:
                    raise ValueError("bad cached size")
                with os.fdopen(fd, "rb", closefd=False) as fh:
                    data = fh.read(cap + 1)
            finally:
                os.close(fd)
        except (OSError, ValueError):
            try:
                path.unlink()
            except OSError:
                pass
            return None
        want_size = expected_bytes if expected_bytes is not None else len(data)
        if not take_object_counts(kind, want_size, digest, data):
            try:
                path.unlink()
            except OSError:
                pass
            return None
        return data

    def store_cached(self, digest: str, data: bytes) -> Path:
        shard = self.objects_dir / digest[:2]
        _ensure_dir_0700(shard)
        dst = shard / digest[2:]
        tmp = self.run_dir / f"obj-{secrets.token_hex(8)}"
        fd = os.open(tmp, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
        try:
            os.chmod(tmp, 0o600)
            view = memoryview(data)
            off = 0
            while off < len(view):
                n = os.write(fd, view[off:])
                if n <= 0:
                    raise OSError(errno.EIO, "short write")
                off += n
        finally:
            os.close(fd)
        os.replace(tmp, dst)
        return dst


# ---------------------------------------------------------------------------
# Section B: HTTP exchange via curl
# ---------------------------------------------------------------------------

def _safe_curl_value(val: str) -> bool:
    return all(0x20 <= ord(c) <= 0x7E and c not in ('"', "\\") for c in val)


def build_curl_config(
    *,
    url: str,
    scheme: str,
    key: str,
    has_ca: bool,
    has_body: bool,
    body_name: str,
    max_filesize: int,
) -> str:
    """U9 B2 exact curl config grammar."""
    lines: list[str] = [
        f'url = "{url}"',
        f'proto = "={scheme}"',
        "http1.1",
        'noproxy = "*"',
    ]
    if scheme == "https":
        lines.append("tlsv1.2")
        if has_ca:
            lines.append('cacert = "ca.pem"')
            # CTRL:capath-missing
            lines.append('capath = "none"')
    lines.append(f'header = "Authorization: Bearer {key}"')
    if has_body:
        lines.append('header = "Content-Type: application/json"')
        lines.append('header = "Expect:"')
        lines.append(f'data-binary = "@{body_name}"')
    lines.extend([
        f'user-agent = "fvapi/{VERSION}"',
        'connect-timeout = "10"',
        'max-time = "900"',
        'speed-limit = "1024"',
        'speed-time = "30"',
        f'max-filesize = "{max_filesize}"',
        'output = "-"',
        'write-out = "%{http_code}"',
        "silent",
        "show-error",
        "globoff",
    ])
    # CTRL:redirect-followed
    return "\n".join(lines) + "\n"


@dataclass
class HttpResult:
    outcome: str  # "ok" | "error" | "bad_response" | "unsupported" | "unreachable"
    status: int = 0
    value: Any = None
    error: str = ""
    detail: str = ""
    curl_rc: int = 0
    proxy_error: bool = False


def _single_exchange(
    settings: Settings,
    run_ctx: RunContext,
    route: str,
    path_and_query: str,
    *,
    body: bytes | None,
    bound: int,
) -> HttpResult:
    assert settings.url is not None and settings.scheme is not None and settings.key is not None
    full_url = settings.url + path_and_query
    if not _safe_curl_value(full_url) or not _safe_curl_value(settings.key):
        return HttpResult(outcome="bad_response", detail="unsafe curl config value")

    req_dir = run_ctx.run_dir / f"req-{secrets.token_hex(6)}"
    os.mkdir(req_dir, 0o700)
    os.chmod(req_dir, 0o700)

    has_ca = False
    if settings.scheme == "https" and settings.ca_path is not None:
        ca_dst = req_dir / "ca.pem"
        fd = os.open(ca_dst, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
        try:
            os.write(fd, settings.ca_path.read_bytes())
        finally:
            os.close(fd)
        os.chmod(ca_dst, 0o600)
        none_dir = req_dir / "none"
        # CTRL:capath-dir-missing
        os.mkdir(none_dir, 0o700)
        os.chmod(none_dir, 0o700)
        has_ca = True

    body_name = "body"
    if body is not None:
        body_path = req_dir / body_name
        fd = os.open(body_path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
        try:
            os.write(fd, body)
        finally:
            os.close(fd)
        os.chmod(body_path, 0o600)

    cfg = build_curl_config(
        url=full_url,
        scheme=settings.scheme,
        key=settings.key,
        has_ca=has_ca,
        has_body=body is not None,
        body_name=body_name,
        max_filesize=bound,
    )
    # CTRL:key-in-argv
    curl_argv = ["curl", "-q", "--config", "-"]
    # CTRL:env-leaked-to-curl
    curl_env = {"PATH": os.environ.get("PATH", ""), "LC_ALL": "C"}

    try:
        proc = subprocess.Popen(
            curl_argv,
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            cwd=str(req_dir),
            env=curl_env,
        )
    except OSError as exc:
        return HttpResult(outcome="unreachable", detail=sanitize_detail(str(exc), settings.key))

    assert proc.stdin is not None and proc.stdout is not None and proc.stderr is not None
    try:
        proc.stdin.write(cfg.encode("ascii"))
        proc.stdin.close()
    except OSError:
        pass

    # Bounded stdout read: at most bound + 3 bytes; > bound + 3 ends transfer -> bad_response (B3)
    chunks: list[bytes] = []
    total = 0
    limit = bound + 3
    overflow = False
    while True:
        chunk = proc.stdout.read(min(65536, limit - total + 1))
        if not chunk:
            break
        total += len(chunk)
        if total > limit:
            overflow = True
            proc.kill()
            break
        chunks.append(chunk)
    proc.stdout.close()
    stderr_bytes = proc.stderr.read(65536)
    proc.stderr.close()
    rc = proc.wait()

    if overflow or rc == 63:
        return HttpResult(outcome="bad_response", detail="response exceeded size limit", curl_rc=rc)

    buf = b"".join(chunks)
    if rc == 0 and len(buf) >= 3 and buf[-3:].isdigit():
        status = int(buf[-3:].decode("ascii"))
        if 100 <= status <= 599:
            resp_body = buf[:-3]
            dec = decide_response(route, status, resp_body)
            if dec.kind == "ok":
                return HttpResult(outcome="ok", status=status, value=dec.value)
            if dec.kind == "unsupported":
                return HttpResult(outcome="unsupported", status=status, error="unsupported", detail=dec.detail)
            if dec.kind == "error":
                det = "" if (settings.key and settings.key in dec.detail) else dec.detail
                val = dict(dec.value) if isinstance(dec.value, dict) else dec.value
                if isinstance(val, dict) and "detail" in val and settings.key and settings.key in str(val["detail"]):
                    val["detail"] = ""
                return HttpResult(outcome="error", status=status, error=dec.error, detail=det, value=val)
            if status in (502, 503, 504):
                return HttpResult(outcome="unreachable", status=status, detail=f"proxy HTTP {status}", proxy_error=True)
            return HttpResult(outcome="bad_response", status=status, detail=dec.detail)

    err_text = stderr_bytes.decode("utf-8", errors="replace")
    return HttpResult(
        outcome="unreachable",
        detail=_curl_error_detail(err_text, settings.key, rc),
        curl_rc=rc,
    )


def exchange(
    settings: Settings,
    run_ctx: RunContext,
    route: str,
    path_and_query: str,
    *,
    body: bytes | None,
    bound: int,
) -> HttpResult:
    """U9 B5 exchange with exact retry policy."""
    is_lookup = route == "lookup"
    # CTRL:retry-too-many
    max_attempts = 3
    last = HttpResult(outcome="unreachable")
    for attempt in range(max_attempts):
        last = _single_exchange(settings, run_ctx, route, path_and_query, body=body, bound=bound)
        if last.outcome in ("ok", "bad_response", "unsupported"):
            return last
        should_retry = False
        if is_lookup:
            # CTRL:lookup-retry-lost
            if (last.outcome == "error" and last.status == 503 and last.error == "busy") or (
                last.outcome == "unreachable" and not last.proxy_error and last.curl_rc in RETRY_LOOKUP_CURL_RCS
            ):
                should_retry = True
        else:
            if (
                (last.outcome == "error" and last.status == 503 and last.error == "busy")
                or (last.outcome == "unreachable" and last.proxy_error)
                or (last.outcome == "unreachable" and last.curl_rc in RETRY_GET_CURL_RCS)
            ):
                should_retry = True
        if not should_retry or attempt + 1 >= max_attempts:
            return last
        time.sleep(RETRY_DELAYS[min(attempt, len(RETRY_DELAYS) - 1)])
    return last


# ---------------------------------------------------------------------------
# Section D: Host checks, helper protocol, checkers, canaries, verify
# ---------------------------------------------------------------------------

def _expand_prefix(template: str, sysroot: Path) -> Path:
    if template.startswith("{lean_prefix}/"):
        return sysroot / template[len("{lean_prefix}/"):]
    return Path(template)


def _parallel_runtime_digest(prefix: Path) -> tuple[str, int]:
    entries: list[tuple[bytes, str, Path]] = []
    for root, _dirs, files in os.walk(prefix):
        for fname in files:
            fpath = Path(root) / fname
            if fpath.is_symlink() or not fpath.is_file():
                continue
            rel = "./" + fpath.relative_to(prefix).as_posix()
            entries.append((rel.encode("utf-8"), rel, fpath))
    entries.sort(key=lambda item: item[0])

    def _hash_one(item: tuple[bytes, str, Path]) -> tuple[str, str]:
        _, rel, fpath = item
        h = hashlib.sha256()
        with fpath.open("rb") as fh:
            while True:
                buf = fh.read(1 << 20)
                if not buf:
                    break
                h.update(buf)
        return h.hexdigest(), rel

    workers = max(1, min(os.cpu_count() or 2, 16))
    if len(entries) <= 32:
        hashed = [_hash_one(it) for it in entries]
    else:
        with ThreadPoolExecutor(max_workers=workers) as pool:
            hashed = list(pool.map(_hash_one, entries))
    outer = hashlib.sha256()
    for digest, rel in hashed:
        outer.update(f"{digest}  {rel}\n".encode("utf-8"))
    return outer.hexdigest(), len(entries)


def _parse_check_lean_targets(text: str) -> set[str]:
    """D7 v2.4 / P2: parse primitiveTargets and Quot* builtinTargets (Quot.sound aside) from Check.lean."""
    targets: set[str] = set()
    in_prim = False
    in_builtin = False
    for raw in text.splitlines():
        s = raw.strip()
        if not in_prim and s.startswith("def primitiveTargets"):
            in_prim = True
            continue
        if in_prim:
            if s.startswith("]"):
                in_prim = False
                continue
            if s.startswith("``"):
                m = re.match(r"``([A-Za-z0-9_.']+)", s)
                if m is not None:
                    targets.add(m.group(1))
        if not in_builtin and s.startswith("def builtinTargets"):
            in_builtin = True
            continue
        if in_builtin:
            if not s:
                in_builtin = False
                continue
            for m in re.finditer(r"``([A-Za-z0-9_.']+)", s):
                name = m.group(1)
                if name.startswith("Quot") and name != "Quot.sound":
                    targets.add(name)
    return targets


def check_host(settings: Settings, sysroot: Path | None) -> tuple[list[str], list[str]]:
    """U9 D7 host checks + P2 pins + Recheck.pinProblems + PATH tools."""
    causes: list[str] = []
    diags: list[str] = []
    profile = settings.profile

    if sysroot is None or not sysroot.is_dir():
        causes.append("profile_mismatch")
        diags.append("Lean sysroot not found")
        return causes, diags

    # Built-in fvaRecheck source_key check (D131 R2)
    builtin = load_builtin_profile()
    if builtin is not None:
        want_sk = builtin.get("recheck", {}).get("source_key")
        got_sk = profile.get("recheck", {}).get("source_key")
        if want_sk and got_sk != want_sk:
            causes.append("profile_mismatch")
            diags.append("recheck.source_key does not match linked fvaRecheck")

    # {lean_prefix}/bin/lean --version
    lean_exe = sysroot / "bin" / "lean"
    if not lean_exe.is_file():
        causes.append("profile_mismatch")
        diags.append(f"missing {lean_exe}")
    else:
        try:
            res = subprocess.run([str(lean_exe), "--version"], capture_output=True, text=True, timeout=15, check=False)
            m = _LEAN_VER_RE.search(res.stdout)
            if res.returncode != 0 or m is None or f"leanprover/lean4:v{m.group(1)}" != profile["toolchain"]:
                causes.append("profile_mismatch")
                diags.append(f"toolchain mismatch: got {res.stdout.strip()!r}, want {profile['toolchain']!r}")
        except OSError as exc:
            causes.append("profile_mismatch")
            diags.append(f"lean --version failed: {exc}")

    # Runtime digest
    try:
        rt_sha, rt_files = _parallel_runtime_digest(sysroot)
        if rt_sha != profile["runtime"]["sha256"] or rt_files != profile["runtime"]["files"]:
            causes.append("profile_mismatch")
            diags.append(f"runtime digest mismatch: got {rt_sha} ({rt_files} files)")
    except OSError as exc:
        causes.append("profile_mismatch")
        diags.append(f"runtime hash failed: {exc}")

    # Exporter + Comparator pins
    exp_exe = _expand_prefix(profile["exporter"]["executable"], sysroot)
    if not exp_exe.is_file() or sha256_hex(exp_exe.read_bytes()) != profile["exporter"]["sha256"]:
        causes.append("profile_mismatch")
        diags.append(f"exporter pin mismatch: {exp_exe}")

    cmp_exe = _expand_prefix(profile["comparator"]["executable"], sysroot)
    if not cmp_exe.is_file() or sha256_hex(cmp_exe.read_bytes()) != profile["comparator"]["sha256"]:
        causes.append("profile_mismatch")
        diags.append(f"comparator pin mismatch: {cmp_exe}")

    cmp_src = sysroot / profile["comparator"]["source"]
    if not cmp_src.is_file():
        causes.append("profile_mismatch")
        diags.append(f"comparator source missing: {cmp_src}")
    else:
        src_bytes = cmp_src.read_bytes()
        if sha256_hex(src_bytes) != profile["comparator"]["source_sha256"]:
            causes.append("profile_mismatch")
            diags.append(f"comparator source pin mismatch: {cmp_src}")
        parsed_targets = _parse_check_lean_targets(src_bytes.decode("utf-8", errors="replace"))
        if parsed_targets != set(profile["comparator"]["targets"]):
            causes.append("profile_mismatch")
            diags.append("comparator source targets differ from profile targets")

    # Kernel executable + library pins (D131 R3)
    for k in profile["kernels"]:
        kexe = _expand_prefix(k["executable"], sysroot)
        if not kexe.is_file():
            causes.append("kernel_missing")
            diags.append(f"missing kernel executable for {k['name']}: {kexe}")
        else:
            try:
                if sha256_hex(kexe.read_bytes()) != k["sha256"]:
                    causes.append("kernel_identity_mismatch")
                    diags.append(f"kernel executable hash mismatch for {k['name']}: {kexe}")
            except OSError:
                causes.append("kernel_missing")
                diags.append(f"unreadable kernel executable for {k['name']}: {kexe}")
        for lib in k.get("libraries", []):
            lpath = _expand_prefix(lib["path"], sysroot)
            if not lpath.is_file():
                causes.append("kernel_missing")
                diags.append(f"missing kernel library for {k['name']}: {lpath}")
            else:
                try:
                    if sha256_hex(lpath.read_bytes()) != lib["sha256"]:
                        causes.append("kernel_identity_mismatch")
                        diags.append(f"kernel library hash mismatch for {k['name']}: {lpath}")
                except OSError:
                    causes.append("kernel_missing")
                    diags.append(f"unreadable kernel library for {k['name']}: {lpath}")

    # Required PATH tools (D7 v2.4: all nine regardless of recheck.mode)
    req_tools = ["bash", "bwrap", "env", "git", "kill", "prlimit", "setsid", "sha256sum", "timeout"]
    for tool in req_tools:
        if shutil.which(tool) is None:
            causes.append("tool_missing")
            diags.append(f"required tool missing on PATH: {tool}")

    # Sandbox probe in mode full (D7)
    if profile["recheck"]["mode"] == "full" and shutil.which("bwrap") is not None:
        try:
            probe = subprocess.run(
                [
                    "bwrap", "--ro-bind", "/", "/", "--unshare-net",
                    "--size", str(profile["caps"]["tmp_bytes"]), "--tmpfs", "/tmp",
                    "--", "/bin/true",
                ],
                capture_output=True,
                text=True,
                timeout=10,
                check=False,
            )
            if probe.returncode != 0:
                causes.append("sandbox_failed")
                diags.append(f"bwrap sandbox probe failed: {sanitize_detail(probe.stderr)}")
        except OSError as exc:
            causes.append("sandbox_failed")
            diags.append(f"bwrap probe error: {exc}")

    return causes, diags


class HelperSession:
    """E3: manages `fvapi-digest --challenge RUN FILE [THEOREM]` across steps 1-3."""

    def __init__(self, run_dir: Path, file_path: str, theorem: str | None, sysroot: Path | None):
        helper_exe = Path(sys.argv[0]).parent / "fvapi-digest"
        self.argv = [str(helper_exe), "--challenge", str(run_dir), file_path]
        if theorem is not None:
            self.argv.append(theorem)
        self.env = dict(os.environ)
        if sysroot is not None:
            self.env["FVAPI_LEAN_SYSROOT"] = str(sysroot)
        self.proc: subprocess.Popen[bytes] | None = None

    def start_step1(self) -> tuple[str, J | None, str, int]:
        """Returns ('ok', step1_dict, '', 0) or ('fail', err_dict, cause, exit_code)."""
        try:
            self.proc = subprocess.Popen(
                self.argv,
                stdin=subprocess.PIPE,
                stdout=subprocess.PIPE,
                stderr=sys.stderr,
                env=self.env,
            )
        except OSError as exc:
            return "fail", {"cause": "internal", "detail": sanitize_detail(f"cannot start helper: {exc}"), "error": "internal"}, "internal", 5

        assert self.proc.stdout is not None
        raw = self.proc.stdout.readline(MAX_HELPER_LINE + 2)
        if not raw or not raw.endswith(b"\n") or len(raw) > MAX_HELPER_LINE + 1:
            self.close()
            return "fail", {"cause": "internal", "detail": "helper gave no valid record", "error": "internal"}, "internal", 5
        line = raw[:-1]
        try:
            rec = decode_canonical(line)
        except JsonError:
            self.close()
            return "fail", {"cause": "internal", "detail": "helper record is not canonical JSON", "error": "internal"}, "internal", 5
        if not isinstance(rec, dict):
            self.close()
            return "fail", {"cause": "internal", "detail": "helper record is not an object", "error": "internal"}, "internal", 5

        # Step 1 success record?
        if set(rec.keys()) == {"declaration", "imports", "statement_digest"}:
            if (
                is_lean_name(rec["declaration"])
                and isinstance(rec["imports"], list)
                and all(is_lean_name(x) for x in rec["imports"])
                and is_digest(rec["statement_digest"])
                and rec["statement_digest"].startswith("sd1:")
            ):
                return "ok", rec, "", 0
            self.close()
            return "fail", {"cause": "internal", "detail": "malformed helper step 1 record", "error": "internal"}, "internal", 5

        # Step 1 failure record?
        if set(rec.keys()) == {"cause", "detail", "error"}:
            cause = rec["cause"]
            err = rec["error"]
            detail = rec["detail"]
            rc = self.close()
            expected = D2_CAUSE_EXIT.get(cause) if isinstance(cause, str) else None
            if (
                expected is not None
                and err == expected[0]
                and rc == expected[1]
                and is_text(detail, 0, 4096)
            ):
                return "fail", {"cause": cause, "detail": detail, "error": err}, cause, rc
            return "fail", {"cause": "internal", "detail": "inconsistent helper failure record", "error": "internal"}, "internal", 5

        self.close()
        return "fail", {"cause": "internal", "detail": "unexpected helper record keys", "error": "internal"}, "internal", 5

    def finish_step2_3(self, step2: J, run_dir: Path) -> tuple[str, J | None, str, str]:
        """Returns ('ok', step3_dict, '', '') or ('fail', None, cause, detail)."""
        assert self.proc is not None and self.proc.stdin is not None and self.proc.stdout is not None
        try:
            self.proc.stdin.write(canonical_json(step2) + b"\n")
            self.proc.stdin.flush()
            self.proc.stdin.close()
        except OSError:
            self.close()
            return "fail", None, "challenge_failed", "helper closed stdin before step 2"

        raw = self.proc.stdout.readline(MAX_HELPER_LINE + 2)
        extra = self.proc.stdout.read(16)
        rc = self.close()
        if extra or not raw or not raw.endswith(b"\n") or len(raw) > MAX_HELPER_LINE + 1:
            return "fail", None, "challenge_failed", "helper gave no valid third record"
        try:
            rec = decode_canonical(raw[:-1])
        except JsonError:
            return "fail", None, "challenge_failed", "helper third record is not canonical JSON"
        if not isinstance(rec, dict):
            return "fail", None, "challenge_failed", "helper third record is not an object"

        if rc == 0 and set(rec.keys()) == {"canary", "package_modules", "permitted_axioms", "theorem"}:
            if not (
                is_lean_name(rec["canary"])
                and is_lean_name(rec["theorem"])
                and isinstance(rec["package_modules"], list)
                and all(is_lean_name(x) for x in rec["package_modules"])
                and isinstance(rec["permitted_axioms"], list)
                and all(is_lean_name(x) for x in rec["permitted_axioms"])
            ):
                return "fail", None, "challenge_failed", "malformed helper step 3 fields"
            for fname in ("challenge", "canary", "challenge.json", "canary.json"):
                fp = run_dir / fname
                if not fp.is_file() or fp.is_symlink():
                    return "fail", None, "challenge_failed", f"helper did not write {fname}"
            return "ok", rec, "", ""

        if rc == 1 and set(rec.keys()) == {"cause", "detail"}:
            cause = rec["cause"]
            detail = rec["detail"]
            if cause in ("name_taken", "challenge_mismatch", "unprintable_name", "challenge_failed", "incomplete_environment") and is_text(detail, 0, 4096):
                return "fail", None, cause, detail

        return "fail", None, "challenge_failed", f"unexpected helper step 3 result (rc={rc})"

    def close(self) -> int:
        if self.proc is None:
            return 0
        if self.proc.stdin and not self.proc.stdin.closed:
            try:
                self.proc.stdin.close()
            except OSError:
                pass
        if self.proc.stdout and not self.proc.stdout.closed:
            try:
                self.proc.stdout.close()
            except OSError:
                pass
        try:
            rc = self.proc.wait(timeout=10.0)
        except subprocess.TimeoutExpired:
            self.proc.kill()
            rc = self.proc.wait()
        self.proc = None
        return rc


def _timeout_sec_str(ms: int) -> str:
    return f"{max(1, ms) / 1000.0:.3f}"


def _run_comparator(
    lake_exe: Path,
    cfg_path: Path,
    challenge_path: Path,
    solution_path: Path,
    work_dir: Path,
    caps: J,
) -> tuple[str, int, str]:
    """Run comparator in empty work_dir with timeout + prlimit. Returns (outcome, rc, diag)."""
    work_dir.mkdir(parents=True, exist_ok=True)
    cmd = [
        "timeout", "-k", "2", _timeout_sec_str(caps["comparator_ms"]),
        "prlimit", f"--as={caps['memory_bytes']}", "--core=0",
        str(lake_exe), "comparator",
        "--config", str(cfg_path),
        "--challenge-from-export", str(challenge_path),
        "--solution-from-export", str(solution_path),
    ]
    try:
        proc = subprocess.Popen(
            cmd,
            cwd=str(work_dir),
            env={"PATH": os.environ.get("PATH", "")},
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            start_new_session=True,
        )
        try:
            out_s, err_s = proc.communicate(timeout=max(5.0, caps["comparator_ms"] / 1000.0 + 5.0))
            rc = proc.returncode
        except subprocess.TimeoutExpired:
            try:
                os.killpg(proc.pid, 9)
            except OSError:
                proc.kill()
            out_s, err_s = proc.communicate()
            rc = 124
        finally:
            try:
                os.killpg(proc.pid, 9)
            except OSError:
                pass
    except OSError as exc:
        return "comparator_error", -1, f"comparator launch failed: {exc}"
    if rc == 124 or rc == 137:
        return "comparator_error", rc, "comparator timed out"
    if rc == 0:
        return "ok", 0, ""
    if rc >= 128 or rc < 0:
        return "comparator_error", rc, f"comparator crashed (rc={rc})"
    err = err_s + "\n" + out_s
    if "Illegal axiom detected:" in err:
        return "forbidden_axiom", rc, sanitize_detail(err_s)
    if (
        "statement do not match" in err
        or "does not match" in err
        or "Const not found" in err
        or "kind" in err.lower()
        or "mismatch" in err.lower()
    ):
        return "challenge_mismatch", rc, sanitize_detail(err_s)
    return "comparator_error", rc, sanitize_detail(err_s) or f"comparator rc={rc}"


def _subst_template(val: Any, export_str: str, axioms: list[str]) -> Any:
    if isinstance(val, str):
        if val == "{axioms}":
            return list(axioms)
        return val.replace("{export}", export_str)
    if isinstance(val, list):
        return [_subst_template(x, export_str, axioms) for x in val]
    if isinstance(val, dict):
        return {k: _subst_template(v, export_str, axioms) for k, v in val.items()}
    return val


def _run_kernel(
    k: J,
    sysroot: Path,
    staged_export: Path,
    stage_dir: Path,
    axioms: list[str],
    caps: J,
    recheck_mode: str,
) -> tuple[J | None, list[str], list[str]]:
    """Run one profile kernel per U2 D131 R3-R4. Returns (KernelStatus | None, causes, diags)."""
    kname: str = k["name"]
    lineage = LINEAGES[kname]
    kexe = _expand_prefix(k["executable"], sysroot)
    if not kexe.is_file() or not os.access(kexe, os.X_OK):
        return None, ["kernel_missing"], [f"kernel executable cannot be started for {kname}: {kexe}"]

    # D6 v2.4: kernels share one checked copy (staged_export); attempt_dir holds config + streams
    attempt_dir = stage_dir / f"k-{kname}-{secrets.token_hex(4)}"
    attempt_dir.mkdir(parents=True, mode=0o700)

    guest_export = "/fvaRecheck/src/export" if recheck_mode == "full" else str(staged_export)
    guest_cfg = f"/fvaRecheck/src/{kname}.config" if recheck_mode == "full" else str(attempt_dir / f"{kname}.config")

    if "config_template" in k:
        rendered = _subst_template(k["config_template"], guest_export, axioms)
        cfg_file = attempt_dir / f"{kname}.config"
        cfg_file.write_bytes(canonical_json(rendered) + b"\n")
        os.chmod(cfg_file, 0o444)

    kargs: list[str] = []
    for a in k["args"]:
        if a == "{axioms}":
            kargs.extend(axioms)
        else:
            kargs.append(a.replace("{export}", guest_export).replace("{config}", guest_cfg))

    kenv = dict(k["env"])
    if recheck_mode == "full":
        kenv["PWD"] = "/fvaRecheck/src"

    stdout_file = attempt_dir / "stdout"
    stderr_file = attempt_dir / "stderr"

    inner_cmd: list[str] = []
    if recheck_mode == "full":
        inner_cmd.extend([
            "bwrap",
            "--ro-bind", "/", "/",
            "--ro-bind", str(attempt_dir), "/fvaRecheck/src",
            "--ro-bind", str(staged_export), "/fvaRecheck/src/export",
            "--unshare-net",
            "--die-with-parent",
            "--new-session",
            "--size", str(caps["tmp_bytes"]),
            "--tmpfs", "/tmp",
            "--chdir", "/fvaRecheck/src",
            "--",
        ])
    inner_cmd.extend(["env", "-i"])
    for ek, ev in sorted(kenv.items()):
        inner_cmd.append(f"{ek}={ev}")
    inner_cmd.append(str(kexe))
    inner_cmd.extend(kargs)

    cmd = [
        "timeout", "-k", "2", _timeout_sec_str(k["timeout_ms"]),
        "prlimit", f"--as={caps['memory_bytes']}", "--core=0", f"--fsize={caps['output_bytes']}",
        *inner_cmd,
    ]
    try:
        with stdout_file.open("wb") as fout, stderr_file.open("wb") as ferr:
            proc = subprocess.Popen(cmd, cwd=str(attempt_dir), stdout=fout, stderr=ferr, start_new_session=True)
            try:
                rc = proc.wait(timeout=max(5.0, k["timeout_ms"] / 1000.0 + 5.0))
            except subprocess.TimeoutExpired:
                try:
                    os.killpg(proc.pid, 9)
                except OSError:
                    proc.kill()
                proc.wait()
                rc = 124
            finally:
                try:
                    os.killpg(proc.pid, 9)
                except OSError:
                    pass
    except OSError as exc:
        return None, ["kernel_missing"], [f"kernel launcher failed for {kname}: {exc}"]
    err_bytes = stderr_file.read_bytes() if stderr_file.is_file() else b""
    keep_bytes = caps["keep_bytes"]
    output_bytes = caps["output_bytes"]
    err_complete = len(err_bytes) <= keep_bytes and len(err_bytes) < output_bytes
    kept_text = err_bytes[:keep_bytes].decode("utf-8", errors="replace")

    if rc == 124 or rc == 137:
        return (
            {"lineage": lineage, "name": kname, "status": "timeout"},
            ["kernel_timeout"],
            [f"{kname} timed out"],
        )

    if rc < 0 or rc > 128:
        return (
            {"lineage": lineage, "name": kname, "status": "crash"},
            ["kernel_crashed"],
            [f"{kname} crashed (rc={rc})"],
        )

    mapped = k["status_map"].get(str(rc))
    if mapped is None:
        return (
            {"lineage": lineage, "name": kname, "status": "crash"},
            ["kernel_crashed"],
            [f"{kname} unmapped exit {rc}"],
        )

    crash_pat = k.get("crash_pattern")
    decline_pat = k.get("decline_pattern")

    if mapped == "accept":
        return {"lineage": lineage, "name": kname, "status": "accept"}, [], []

    if mapped == "reject":
        if crash_pat and _match_line_pattern(crash_pat, kept_text)[0]:
            return (
                {"lineage": lineage, "name": kname, "status": "crash"},
                ["kernel_crashed"],
                [f"{kname} matched crash_pattern"],
            )
        return (
            {"lineage": lineage, "name": kname, "status": "reject"},
            ["kernel_rejected"],
            [f"{kname} rejected export"],
        )

    # mapped == "decline" (D131 R4: crash_pattern first, then complete stderr + decline_pattern, else crash + unnamed_unsupported)
    if crash_pat and _match_line_pattern(crash_pat, kept_text)[0]:
        return (
            {"lineage": lineage, "name": kname, "status": "crash"},
            ["kernel_crashed"],
            [f"{kname} matched crash_pattern on decline exit"],
        )
    if err_complete and decline_pat:
        matched, cap = _match_line_pattern(decline_pat, kept_text)
        if matched and cap is not None:
            trimmed = cap.strip(" \t\r\n")
            if not trimmed:
                return (
                    {"feature": cap, "lineage": lineage, "name": kname, "status": "decline"},
                    ["unnamed_unsupported"],
                    [f"{kname} declined with blank feature"],
                )
            return {"feature": cap, "lineage": lineage, "name": kname, "status": "decline"}, [], []
    return (
        {"lineage": lineage, "name": kname, "status": "crash"},
        ["kernel_crashed", "unnamed_unsupported"],
        [f"{kname} decline without complete matching feature"],
    )


def _dedup_keep_order(items: list[str]) -> list[str]:
    seen: set[str] = set()
    out: list[str] = []
    for x in items:
        if x not in seen:
            seen.add(x)
            out.append(x)
    return out


def _load_bundle_dir(bundle_dir: Path) -> tuple[str, Bundle | None, str]:
    """D1: read DIR/manifest.json + files safely. Returns ('ok', bundle, '') | ('usage'|'unsupported'|'bundle_mismatch', None, detail)."""
    if not bundle_dir.exists() or not bundle_dir.is_dir():
        return "usage", None, f"bundle directory not found: {bundle_dir}"
    mpath = bundle_dir / "manifest.json"
    try:
        mfd = os.open(mpath, os.O_RDONLY | os.O_NOFOLLOW)
        try:
            mst = os.fstat(mfd)
            if not stat.S_ISREG(mst.st_mode):
                return "usage", None, f"manifest.json is not a regular file in {bundle_dir}"
            with os.fdopen(mfd, "rb", closefd=False) as fh:
                mraw = fh.read(MAX_MANIFEST + 1)
        finally:
            os.close(mfd)
    except OSError as exc:
        return "usage", None, f"cannot read manifest.json: {exc}"

    if len(mraw) > MAX_MANIFEST:
        return "bundle_mismatch", None, "manifest.json exceeds 4 MiB"

    # Check another fvapi.bundle.* format -> unsupported (exit 6)
    try:
        parsed_any = decode_json(mraw)
        if isinstance(parsed_any, dict):
            fmt = parsed_any.get("format")
            if isinstance(fmt, str) and fmt.startswith("fvapi.bundle.") and fmt != "fvapi.bundle.v1":
                return "unsupported", None, f"unsupported bundle format: {fmt}"
    except JsonError:
        return "bundle_mismatch", None, "manifest.json is not valid JSON"

    manifest = read_manifest(mraw)
    if manifest is None:
        return "bundle_mismatch", None, "manifest.json failed fvapi.bundle.v1 validation"

    # Validate ALL paths against U8 A1 rules BEFORE opening any file (D1 / H5)!
    listed_paths = [f["path"] for f in manifest["files"]]
    # CTRL:manifest-path-opened-unread
    if not proper_paths(["manifest.json", *listed_paths]):
        # CTRL:manifest-open-then-reject
        return "bundle_mismatch", None, "manifest paths violate U8 A1 rules"

    content: list[tuple[str, bytes]] = [("manifest.json", mraw)]
    total_read = len(mraw)
    root_fd = os.open(bundle_dir, os.O_RDONLY | os.O_DIRECTORY)
    try:
        for frec in manifest["files"]:
            rel: str = frec["path"]
            want_size: int = frec["bytes"]
            want_sha: str = frec["sha256"]
            segs = rel.split("/")
            cur_fd = root_fd
            opened_fds: list[int] = []
            try:
                # CTRL:symlink-followed-in-dir
                nofollow = os.O_NOFOLLOW
                for seg in segs[:-1]:
                    nfd = os.open(seg, os.O_RDONLY | os.O_DIRECTORY | nofollow, dir_fd=cur_fd)
                    opened_fds.append(nfd)
                    cur_fd = nfd
                ffd = os.open(segs[-1], os.O_RDONLY | nofollow, dir_fd=cur_fd)
                opened_fds.append(ffd)
                st = os.fstat(ffd)
                if not stat.S_ISREG(st.st_mode):
                    return "bundle_mismatch", None, f"bundle entry is not a regular file: {rel}"
                if st.st_size != want_size:
                    return "bundle_mismatch", None, f"size mismatch for {rel}"
                total_read += want_size
                if total_read > MAX_ARCHIVE:
                    return "bundle_mismatch", None, "bundle files exceed 16 MiB"
                chunks: list[bytes] = []
                while True:
                    chunk = os.read(ffd, 65536)
                    if not chunk:
                        break
                    chunks.append(chunk)
                data = b"".join(chunks)
            except OSError as exc:
                return "bundle_mismatch", None, f"cannot read bundle file {rel}: {exc}"
            finally:
                for fd in reversed(opened_fds):
                    os.close(fd)
            if len(data) != want_size or sha256_hex(data) != want_sha:
                return "bundle_mismatch", None, f"digest or size mismatch for {rel}"
            content.append((rel, data))
    finally:
        os.close(root_fd)

    archive = write_archive(content)
    if archive is None:
        return "bundle_mismatch", None, "bundle archive exceeds U8 A1/A2 limits"
    bundle = read_bundle(archive)
    if bundle is None:
        return "bundle_mismatch", None, "bundle failed Bundle.read"
    return "ok", bundle, ""


def _fetch_export_pieces(
    settings: Settings,
    run_ctx: RunContext,
    bundle_sha: str,
    exp_rec: J,
) -> tuple[str, bytes | None, str, int]:
    """D5 + B6: fetch up to 4 pieces in parallel, keeping valid cached/arrived pieces.
    Returns ('ok', export_bytes, '', 0) | ('bundle_mismatch', None, detail, 1) | ('error', None, err_code, exit_code) with detail in error_info.
    """
    pieces_hashes: list[str] = exp_rec["pieces"]
    n = len(pieces_hashes)
    total_bytes: int = exp_rec["bytes"]
    results: list[bytes | None] = [None] * n
    missing: list[tuple[int, str, int]] = []

    for i, psha in enumerate(pieces_hashes):
        psize = piece_size(total_bytes, i, n)
        cached = run_ctx.read_cached("piece", psha, psize)
        if cached is not None:
            results[i] = cached
        else:
            missing.append((i, psha, psize))

    if missing:
        if settings.url is None or settings.key is None:
            raise UsageError("missing FVAPI_URL or FVAPI_KEY_FILE needed to download uncached export pieces")

        # Deduplicate concurrent downloads of identical piece hashes while preserving indices
        unique_missing: dict[str, int] = {}
        for _, psha, psize in missing:
            unique_missing[psha] = psize

        fetched: dict[str, tuple[str, bytes | None, str, int]] = {}

        def _get_one(psha: str, psize: int) -> tuple[str, str, bytes | None, str, int]:
            res = exchange(
                settings,
                run_ctx,
                "bundle",
                f"/v1/bundles/{bundle_sha}/pieces/{psha}",
                body=None,
                bound=PIECE_SIZE,
            )
            if res.outcome == "ok":
                data: bytes = res.value
                if not take_object_counts("piece", psize, psha, data):
                    return psha, "bundle_mismatch", None, f"piece {psha} failed size/sha256 check", 1
                run_ctx.store_cached(psha, data)
                return psha, "ok", data, "", 0
            if res.outcome == "error" and res.status == 404:
                return psha, "bundle_mismatch", None, f"service returned 404 for piece {psha}", 1
            if res.outcome == "unsupported" or (res.outcome == "error" and res.status == 400 and res.error == "unsupported"):
                return psha, "unsupported", None, res.detail or "unsupported", 6
            if res.outcome == "error":
                return psha, res.error, None, res.detail, 5
            return psha, res.outcome, None, res.detail, 5

        with ThreadPoolExecutor(max_workers=4) as pool:
            futs = [pool.submit(_get_one, psha, psize) for psha, psize in unique_missing.items()]
            for fut in as_completed(futs):
                psha, st, data, det, rc = fut.result()
                fetched[psha] = (st, data, det, rc)

        # Check errors deterministically in piece order (all successful pieces already saved to cache!)
        for i, psha, _ in missing:
            st, data, det, rc = fetched[psha]
            if st != "ok" or data is None:
                return st, None, det, rc
            results[i] = data

    whole_list = [d for d in results if d is not None]
    if len(whole_list) != n:
        return "bundle_mismatch", None, "missing export pieces", 1
    whole = take_export_counts(exp_rec, whole_list)
    if whole is None:
        return "bundle_mismatch", None, "assembled export failed size/sha256 check", 1
    return "ok", whole, "", 0


def run_verify_flow(
    settings: Settings,
    run_ctx: RunContext,
    *,
    bundle: Bundle,
    helper: HelperSession,
    step1: J,
    caller_axioms: list[str],
    export_file: Path | None,
) -> tuple[str, J, int]:
    """Run D2(target select) -> D5 -> D3+D7 -> D6 -> D9.
    Returns ('verdict', verify_record, 0|1) or ('error', error_record, 2|5|6).
    """
    entry = bundle.manifest["entry"]
    manifest_info: J = {
        "bundle_sha256": bundle.archive_sha256,
        "entry": {"id": entry["id"], "revision": entry["revision"]},
    }
    stmt_info: J = {
        "declaration": step1["declaration"],
        "imports": step1["imports"],
        "package_modules": [],
        "statement_digest": step1["statement_digest"],
    }

    def fail_record(
        causes: list[str],
        diags: list[str],
        *,
        theorem: str | None = None,
        axioms_info: J | None = None,
        export_info: J | None = None,
        kernels_info: list[J] | None = None,
        accepted_by: list[str] | None = None,
    ) -> tuple[str, J, int]:
        rec: J = {
            "causes": _dedup_keep_order(causes),
            "diagnostics": [scrub_key(d, settings.key) for d in diags],
            "manifest": manifest_info,
            "statement": stmt_info,
            "verdict": "fail",
        }
        if theorem is not None:
            rec["theorem"] = theorem
        if axioms_info is not None:
            rec["axioms"] = axioms_info
        if export_info is not None:
            rec["export"] = export_info
        if kernels_info is not None:
            rec["kernels"] = kernels_info
        if accepted_by is not None:
            rec["accepted_by"] = accepted_by
        # CTRL:wrong-exit-code
        return "verdict", rec, 1

    # D2 tail: pick first target in E's order matching statement_digest
    target_idx: int | None = None
    for idx, t in enumerate(entry["targets"]):
        if t["statement_digest"] == step1["statement_digest"]:
            target_idx = idx
            break
    # CTRL:target-name-not-checked
    if target_idx is None:
        helper.close()
        return fail_record(["challenge_mismatch"], ["no target in manifest matches statement_digest"])

    target = entry["targets"][target_idx]
    proof_rec = bundle.manifest["proofs"][target_idx]
    exp_rec = bundle.manifest["exports"][proof_rec["export"]]
    manifest_info["target"] = target
    bundle_axioms: list[str] = list(proof_rec["axioms"])

    # D5: load export
    run_export = run_ctx.run_dir / "export"
    if export_file is not None:
        try:
            exp_bytes = export_file.read_bytes()
        except OSError as exc:
            helper.close()
            raise UsageError(f"cannot read --export file: {exc}") from None
        export_from = "file"
        x_axioms: list[str] | None = None
    else:
        st, maybe_bytes, det, rc = _fetch_export_pieces(settings, run_ctx, bundle.archive_sha256, exp_rec)
        if st == "bundle_mismatch":
            helper.close()
            return fail_record(["bundle_mismatch"], [det], theorem=target["declaration"], axioms_info={"bundle": bundle_axioms, "permitted": []})
        if st != "ok" or maybe_bytes is None:
            helper.close()
            return "error", {"detail": scrub_key(det, settings.key), "error": st}, rc
        exp_bytes = maybe_bytes
        export_from = "bundle"
        x_axioms = list(exp_rec["axioms"])

    fd = os.open(run_export, os.O_WRONLY | os.O_CREAT | os.O_TRUNC | os.O_NOFOLLOW, 0o600)
    try:
        os.write(fd, exp_bytes)
    finally:
        os.close(fd)
    os.chmod(run_export, 0o444)
    exp_sha_before = sha256_hex(exp_bytes)
    export_info: J = {"bytes": len(exp_bytes), "from": export_from, "sha256": exp_sha_before}

    # D3 + D7 side by side (E3 v2.3: record 2 sends bundle file `paths`)
    sysroot = resolve_sysroot(settings)
    bundle_paths = [f["path"] for f in bundle.manifest["files"]]
    # CTRL:manifest-axioms-trusted
    permitted_input = list(caller_axioms)
    step2: J = {
        "axioms": x_axioms,
        "export": str(run_export),
        "paths": bundle_paths,
        "permitted": permitted_input,
        "targets": list(settings.profile["comparator"]["targets"]),
        "theorem": target["declaration"],
    }

    with ThreadPoolExecutor(max_workers=2) as pool:
        fut_host = pool.submit(check_host, settings, sysroot)
        fut_d3 = pool.submit(helper.finish_step2_3, step2, run_ctx.run_dir)
        host_causes, host_diags = fut_host.result()
        d3_status, step3, d3_cause, d3_detail = fut_d3.result()

    if d3_status != "ok" or step3 is None:
        # D3/D9 v2.4: name_taken ends the run without a verdict whatever D7 found beside it
        if d3_cause == "name_taken":
            return "error", {"cause": "name_taken", "detail": d3_detail, "error": "malformed"}, 2
        if d3_cause == "incomplete_environment" and not host_causes:
            return "error", {"cause": "incomplete_environment", "detail": d3_detail, "error": "malformed"}, 2
        causes = [d3_cause, *host_causes]
        diags = [d3_detail, *host_diags]
        return fail_record(
            causes,
            diags,
            theorem=target["declaration"],
            axioms_info={"bundle": bundle_axioms, "permitted": []},
            # CTRL:d5-omit-export-on-fail
            export_info=export_info,
        )

    stmt_info["package_modules"] = list(step3["package_modules"])
    permitted_axioms: list[str] = list(step3["permitted_axioms"])
    thm_text: str = step3["theorem"]
    canary_name: str = step3["canary"]
    axioms_info: J = {"bundle": bundle_axioms, "permitted": permitted_axioms}

    # D3 v2.4: verify challenge.json + canary.json bytes exactly match third record's canonical JSON before D6
    want_ch_cfg = canonical_json({
        "challenge_module": "Challenge",
        "definition_names": [],
        "permitted_axioms": permitted_axioms,
        "solution_module": "Solution",
        "theorem_names": [thm_text],
    }) + b"\n"
    want_can_cfg = canonical_json({
        "challenge_module": "Challenge",
        "definition_names": [],
        "permitted_axioms": permitted_axioms,
        "solution_module": "Solution",
        "theorem_names": [canary_name],
    }) + b"\n"
    ch_cfg_path = run_ctx.run_dir / "challenge.json"
    can_cfg_path = run_ctx.run_dir / "canary.json"
    cfg_causes: list[str] = []
    cfg_diags: list[str] = []
    try:
        if ch_cfg_path.read_bytes() != want_ch_cfg:
            cfg_causes.append("challenge_failed")
            cfg_diags.append("challenge.json bytes do not match helper record")
        if can_cfg_path.read_bytes() != want_can_cfg:
            cfg_causes.append("challenge_failed")
            cfg_diags.append("canary.json bytes do not match helper record")
    except OSError as exc:
        cfg_causes.append("challenge_failed")
        cfg_diags.append(f"cannot read comparator config: {exc}")

    if cfg_causes or host_causes:
        return fail_record(
            [*cfg_causes, *host_causes],
            [*cfg_diags, *host_diags],
            theorem=thm_text,
            axioms_info=axioms_info,
            export_info=export_info,
        )

    # D6 v2.4: 0444 permissions on export, challenge, canary, and the two configs + pre-hash
    ch_path = run_ctx.run_dir / "challenge"
    can_path = run_ctx.run_dir / "canary"
    os.chmod(ch_path, 0o444)
    os.chmod(can_path, 0o444)
    os.chmod(run_export, 0o444)
    os.chmod(ch_cfg_path, 0o444)
    os.chmod(can_cfg_path, 0o444)

    ch_sha_before = sha256_hex(ch_path.read_bytes())
    can_sha_before = sha256_hex(can_path.read_bytes())
    exp_sha_check = sha256_hex(run_export.read_bytes())
    causes_d6: list[str] = []
    diags_d6: list[str] = []
    # D6 v2.10: at first look, export's sha256 must match what D5 took (else export_failed, no checker starts)
    # CTRL:d6-first-look-rebaselines
    if exp_sha_check != exp_sha_before:
        # CTRL:d6-first-look-runs-checkers
        return fail_record(
            ["export_failed"],
            ["export digest changed before checkers"],
            theorem=thm_text,
            axioms_info=axioms_info,
            export_info=export_info,
        )

    kernel_stage = run_ctx.run_dir / "kernels"
    kernel_stage.mkdir(mode=0o700, exist_ok=True)
    # D6 v2.4: one checked copy shared by all kernels (separate path + inode from RUN/export)
    shared_export = kernel_stage / "export"
    shutil.copyfile(run_export, shared_export)
    os.chmod(shared_export, 0o444)
    if sha256_hex(shared_export.read_bytes()) != exp_sha_before:
        return fail_record(
            ["export_failed"],
            ["staged kernel export copy digest mismatch"],
            theorem=thm_text,
            axioms_info=axioms_info,
            export_info=export_info,
        )

    kcanary_path = kernel_stage / "canary-export"
    kcanary_path.write_bytes(KERNEL_CANARY_EXPORT)
    os.chmod(kcanary_path, 0o444)

    assert sysroot is not None
    profile = settings.profile
    caps = profile["caps"]
    recheck_mode: str = profile["recheck"]["mode"]
    lake_exe = _expand_prefix(profile["comparator"]["executable"], sysroot)

    # Nanoda gets permitted axioms + propext without guillemets (D4 v2.5: fixed targets declare propext)
    nanoda_axioms: list[str] = []
    for ax in permitted_axioms:
        parsed_ax = parse_lean_name_u5(ax)
        plain_ax = lean_name_to_plain(parsed_ax) if parsed_ax is not None else ax
        if plain_ax not in nanoda_axioms:
            nanoda_axioms.append(plain_ax)
    # CTRL:nanoda-missing-propext
    if "propext" not in nanoda_axioms:
        nanoda_axioms.append("propext")

    kernel_results_map: dict[str, J] = {}

    def _task_cmp_sol() -> tuple[str, Any]:
        return "cmp_sol", _run_comparator(lake_exe, ch_cfg_path, ch_path, run_export, run_ctx.run_dir / "cmp-sol", caps)

    def _task_cmp_can() -> tuple[str, Any]:
        return "cmp_can", _run_comparator(lake_exe, can_cfg_path, can_path, can_path, run_ctx.run_dir / "cmp-can", caps)

    def _task_k_sol(kobj: J) -> tuple[str, Any]:
        return f"k_sol:{kobj['name']}", _run_kernel(kobj, sysroot, shared_export, kernel_stage, nanoda_axioms, caps, recheck_mode)

    def _task_k_can(kobj: J) -> tuple[str, Any]:
        return f"k_can:{kobj['name']}", _run_kernel(kobj, sysroot, kcanary_path, kernel_stage, [], caps, recheck_mode)

    with ThreadPoolExecutor(max_workers=settings.jobs) as pool:
        futs = [pool.submit(_task_cmp_sol), pool.submit(_task_cmp_can)]
        for kobj in profile["kernels"]:
            futs.append(pool.submit(_task_k_sol, kobj))
            futs.append(pool.submit(_task_k_can, kobj))
        for fut in as_completed(futs):
            tag, res = fut.result()
            if tag == "cmp_sol":
                out_c, _rc_c, diag_c = res
                if out_c != "ok":
                    causes_d6.append(out_c)
                    if diag_c:
                        diags_d6.append(diag_c)
            elif tag == "cmp_can":
                out_c, _rc_c, diag_c = res
                # CTRL:cmp-canary-ignored
                if out_c == "forbidden_axiom":
                    pass
                elif out_c == "ok":
                    causes_d6.append("canary_accepted")
                    diags_d6.append(f"comparator accepted canary: {diag_c}")
                else:
                    causes_d6.append(out_c)
                    diags_d6.append(f"comparator canary failed with {out_c}: {diag_c}")
            elif tag.startswith("k_sol:"):
                kname = tag.split(":", 1)[1]
                kstatus, kcauses, kdiags = res
                if kstatus is not None:
                    kernel_results_map[kname] = kstatus
                causes_d6.extend(kcauses)
                diags_d6.extend(kdiags)
            elif tag.startswith("k_can:"):
                kname = tag.split(":", 1)[1]
                kstatus, kcauses, kdiags = res
                # CTRL:canary-yes-ignored
                if kstatus is not None and kstatus["status"] in ("reject", "crash"):
                    pass
                elif kstatus is None:
                    causes_d6.append("kernel_missing")
                    diags_d6.extend(kdiags)
                elif kstatus["status"] == "accept":
                    causes_d6.append("canary_accepted")
                    diags_d6.append(f"kernel canary accepted by {kname}")
                elif kstatus["status"] == "timeout":
                    causes_d6.append("kernel_timeout")
                    diags_d6.append(f"kernel canary timed out for {kname}")
                elif kcauses:
                    causes_d6.extend(kcauses)
                    diags_d6.extend(kdiags)
                else:
                    causes_d6.append("kernel_crashed")
                    diags_d6.append(f"kernel canary for {kname} ended as {kstatus['status']}")

    # Collect kernel results in profile order + evaluate P1 policy
    kernels_ordered: list[J] = []
    for kobj in profile["kernels"]:
        kr = kernel_results_map.get(kobj["name"])
        if kr is None:
            causes_d6.append("kernel_missing")
        else:
            kernels_ordered.append(kr)

    accepted_by = [kr["name"] for kr in kernels_ordered if kr["status"] == "accept"]
    has_default_acc = "leanchecker" in accepted_by
    has_indep_acc = any(LINEAGES[name] != "lean" for name in accepted_by)
    if not (has_default_acc and has_indep_acc):
        # D9 v2.4: stands beside the cause that says why whenever default or independent did not accept
        causes_d6.append("insufficient_independent_kernels")
        diags_d6.append("policy requires leanchecker and an independent-lineage kernel to accept")

    # D6 v2.4: re-hash export, shared kernel copy, challenge, canary + check both configs AFTER last checker
    # CTRL:export-not-rehashed
    try:
        if (
            sha256_hex(run_export.read_bytes()) != exp_sha_before
            or sha256_hex(shared_export.read_bytes()) != exp_sha_before
            or sha256_hex(ch_path.read_bytes()) != ch_sha_before
            or sha256_hex(can_path.read_bytes()) != can_sha_before
            or ch_cfg_path.read_bytes() != want_ch_cfg
            or can_cfg_path.read_bytes() != want_can_cfg
        ):
            causes_d6.append("export_failed")
            diags_d6.append("export, staged copy, challenge, canary, or config bytes changed during verification")
    except OSError as exc:
        causes_d6.append("export_failed")
        diags_d6.append(f"failed to re-hash files after verification: {exc}")

    causes_final = _dedup_keep_order(causes_d6)
    verdict = "pass" if not causes_final else "fail"
    record: J = {
        "axioms": axioms_info,
        "causes": causes_final,
        "diagnostics": [scrub_key(d, settings.key) for d in diags_d6],
        "export": export_info,
        "manifest": manifest_info,
        "statement": stmt_info,
        "theorem": thm_text,
        "verdict": verdict,
    }
    if kernels_ordered:
        record["kernels"] = kernels_ordered
        record["accepted_by"] = accepted_by
    if verdict == "pass":
        record["receipt"] = {
            "at_ms": int(time.time() * 1000),
            "build": f"fvapi/{VERSION}",
            "challenge_sha256": ch_sha_before,
            "comparator": f"sha256:{profile['comparator']['sha256']}",
            "export_from": export_from,
            "export_sha256": exp_sha_before,
            "kernels": kernels_ordered,
            "manifest": manifest_info,
            "permitted_axioms": permitted_axioms,
            "statement": stmt_info,
            "theorem": thm_text,
            "verification_profile": profile["id"],
        }
        return "verdict", record, 0
    return "verdict", record, 1


# ---------------------------------------------------------------------------
# Archive retrieval helper (shared by lookup + fetch)
# ---------------------------------------------------------------------------

def _fetch_archive(
    settings: Settings,
    run_ctx: RunContext,
    archive_sha: str,
    expected_packed: int | None,
) -> tuple[str, bytes | None, Path | None, str, int]:
    cached = run_ctx.read_cached("archive", archive_sha, expected_packed)
    if cached is not None:
        return "ok", cached, run_ctx.object_path(archive_sha), "", 0
    res = exchange(
        settings,
        run_ctx,
        "bundle",
        f"/v1/bundles/{archive_sha}",
        body=None,
        bound=MAX_ARCHIVE,
    )
    if res.outcome == "ok":
        data: bytes = res.value
        want_size = expected_packed if expected_packed is not None else len(data)
        # CTRL:bundle-used-before-sum
        if not take_object_counts("archive", want_size, archive_sha, data):
            return "bundle_mismatch", None, None, "archive failed size/sha256 check", 1
        stored = run_ctx.store_cached(archive_sha, data)
        return "ok", data, stored, "", 0
    if res.outcome == "error" and res.status == 404:
        return "not_found", None, None, res.detail or "unknown bundle", 5
    if res.outcome == "unsupported" or (res.outcome == "error" and res.status == 400 and res.error == "unsupported"):
        return "unsupported", None, None, res.detail or "unsupported", 6
    if res.outcome == "error":
        return res.error, None, None, res.detail, 5
    return res.outcome, None, None, res.detail, 5


# ---------------------------------------------------------------------------
# Output formatting (F1 + F2)
# ---------------------------------------------------------------------------

def emit_output(json_mode: bool, payload: J, exit_code: int, *, is_error: bool, plain_text: str, secret_key: str | None = None) -> int:
    try:
        if json_mode:
            out_bytes = canonical_json(payload) + b"\n"
            if secret_key and secret_key.encode("ascii") in out_bytes:
                raise RuntimeError("key leak prevented")
            sys.stdout.buffer.write(out_bytes)
            sys.stdout.buffer.flush()
        else:
            text = scrub_key(plain_text, secret_key)
            if is_error:
                text = _plain_safe(text)
            if not text.endswith("\n"):
                text += "\n"
            stream = sys.stderr if is_error else sys.stdout
            stream.write(text)
            stream.flush()
    except OSError:
        return 5
    return exit_code


def _plain_entry_unchecked(entry_obj: J) -> list[str]:
    lines: list[str] = []
    # CTRL:plain-no-unchecked-header
    lines.append("entry (unchecked):")
    lines.append(f"  title: {_plain_safe(str(entry_obj['title']))}")
    lines.append(f"  claim: {_plain_safe(str(entry_obj['claim']))}")
    lines.append(f"  licence_spdx: {_plain_safe(str(entry_obj['licence_spdx']))}")
    lines.append(f"  terms: {_plain_safe(str(entry_obj['terms']))}")
    return lines


def _plain_verify(rec: J) -> str:
    verdict = rec["verdict"]
    lines = [f"verify: {verdict}"]
    if rec.get("causes"):
        lines.append(f"causes: {', '.join(_plain_safe(str(c)) for c in rec['causes'])}")
    if "theorem" in rec:
        lines.append(f"theorem: {_plain_safe(str(rec['theorem']))}")
    if "export" in rec:
        ex = rec["export"]
        src_note = "caller-supplied export file judged" if ex["from"] == "file" else "bundle export judged"
        lines.append(f"export: {ex['sha256']} ({ex['bytes']} bytes; {src_note})")
    if "axioms" in rec:
        lines.append(f"permitted axioms: {', '.join(_plain_safe(str(a)) for a in rec['axioms']['permitted']) or '(none)'}")
    if "statement" in rec:
        pm = rec["statement"].get("package_modules", [])
        if pm:
            lines.append(f"statement depends on package modules: {', '.join(_plain_safe(str(m)) for m in pm)}")
        else:
            lines.append("statement stands on caller imports alone")
    if rec.get("accepted_by"):
        lines.append(f"accepted_by: {', '.join(rec['accepted_by'])}")
    if rec.get("kernels"):
        for kr in rec["kernels"]:
            if kr.get("status") == "decline" and "feature" in kr:
                lines.append(f"kernel {kr['name']}: decline ({_plain_safe(str(kr['feature']))})")
    if "manifest" in rec or "axioms" in rec:
        lines.append("manifest (unchecked):")
        if "manifest" in rec:
            mf = rec["manifest"]
            ent = mf.get("entry", {})
            lines.append(f"  bundle_sha256: {mf.get('bundle_sha256', '')}")
            if ent:
                lines.append(f"  entry: {ent.get('id', '')} r{ent.get('revision', '')}")
        if "axioms" in rec:
            lines.append(f"  bundle axioms: {', '.join(_plain_safe(str(a)) for a in rec['axioms']['bundle']) or '(none)'}")
    return "\n".join(lines)


# ---------------------------------------------------------------------------
# Subcommand handlers: lookup (E1), fetch (E2), verify (D)
# ---------------------------------------------------------------------------

def cmd_lookup(argv: list[str], json_mode: bool) -> int:
    spec_id: str | None = None
    sha256_arg: str | None = None
    digest_arg: str | None = None
    challenge_file: str | None = None
    theorem_arg: str | None = None
    axioms_raw: str | None = None
    profile_flag: str | None = None

    i = 0
    while i < len(argv):
        a = argv[i]
        if a == "--spec" and i + 1 < len(argv) and spec_id is None:
            spec_id = argv[i + 1]; i += 2
        elif a == "--sha256" and i + 1 < len(argv) and sha256_arg is None:
            sha256_arg = argv[i + 1]; i += 2
        elif a == "--digest" and i + 1 < len(argv) and digest_arg is None:
            digest_arg = argv[i + 1]; i += 2
        elif a == "--challenge" and i + 1 < len(argv) and challenge_file is None:
            challenge_file = argv[i + 1]; i += 2
        elif a == "--theorem" and i + 1 < len(argv) and theorem_arg is None:
            theorem_arg = argv[i + 1]; i += 2
        elif a == "--axioms" and i + 1 < len(argv) and axioms_raw is None:
            axioms_raw = argv[i + 1]; i += 2
        elif a == "--profile" and i + 1 < len(argv) and profile_flag is None:
            profile_flag = argv[i + 1]; i += 2
        else:
            raise UsageError(f"invalid lookup argument: {a}")

    if challenge_file is None and (theorem_arg is not None or axioms_raw is not None or profile_flag is not None):
        raise UsageError("--theorem, --axioms, and --profile require --challenge")
    if challenge_file is not None and digest_arg is not None:
        raise UsageError("cannot supply both --challenge and --digest")
    if spec_id is None and sha256_arg is None and digest_arg is None and challenge_file is None:
        raise UsageError("lookup requires at least one of --spec, --sha256, --digest, or --challenge")
    if spec_id is not None and not is_ident(spec_id):
        raise UsageError(f"invalid --spec identifier: {spec_id!r}")
    if sha256_arg is not None and not is_sha256(sha256_arg):
        raise UsageError(f"invalid --sha256 digest: {sha256_arg!r}")
    if digest_arg is not None and not is_digest(digest_arg):
        raise UsageError(f"invalid --digest value: {digest_arg!r}")
    if theorem_arg is not None and parse_lean_name_u5(theorem_arg) is None:
        raise UsageError(f"invalid --theorem name: {theorem_arg!r}")

    caller_axioms = parse_axioms_arg(axioms_raw) if challenge_file is not None else []
    if caller_axioms is None:
        raise UsageError("invalid --axioms value")

    settings = load_settings(profile_flag=profile_flag, need_network=True, need_profile=(challenge_file is not None))

    with RunContext(settings.cache_dir) as run_ctx:
        helper: HelperSession | None = None
        step1: J | None = None
        if challenge_file is not None:
            sysroot = resolve_sysroot(settings)
            helper = HelperSession(run_ctx.run_dir, challenge_file, theorem_arg, sysroot)
            st1, rec1, _c1, rc1 = helper.start_step1()
            if st1 != "ok" or rec1 is None:
                assert rec1 is not None
                return emit_output(
                    json_mode,
                    rec1,
                    rc1,
                    is_error=True,
                    plain_text=f"fvapi: lookup: {rec1.get('cause', rec1['error'])}: {rec1['detail']}",
                    secret_key=settings.key,
                )
            step1 = rec1
            digest_arg = step1["statement_digest"]

        try:
            keys_body: J = {}
            if spec_id is not None:
                keys_body["spec_id"] = spec_id
            if sha256_arg is not None:
                keys_body["artifact_sha256"] = sha256_arg
            if digest_arg is not None:
                keys_body["statement_digest"] = digest_arg

            res = exchange(
                settings,
                run_ctx,
                "lookup",
                "/v1/lookup",
                body=canonical_json(keys_body),
                bound=MAX_OTHER_BODY,
            )
            if res.outcome == "error" and res.status == 404 and res.error == "miss":
                if helper is not None:
                    helper.close()
                miss_det = _plain_safe(str(res.value.get("detail", "")))
                miss_plain = f"miss: row {res.value['row']['id']} ({res.value['row']['state']})" + (f" — {miss_det}" if miss_det else "")
                return emit_output(
                    json_mode,
                    res.value,
                    3,
                    is_error=False,
                    plain_text=miss_plain,
                    secret_key=settings.key,
                )
            if res.outcome == "unsupported" or (res.outcome == "error" and res.status == 400 and res.error == "unsupported"):
                if helper is not None:
                    helper.close()
                err_obj = {"detail": res.detail or "unsupported", "error": "unsupported"}
                return emit_output(json_mode, err_obj, 6, is_error=True, plain_text=f"fvapi: lookup: unsupported: {_plain_safe(err_obj['detail'])}", secret_key=settings.key)
            if res.outcome != "ok":
                if helper is not None:
                    helper.close()
                code = res.error if res.outcome == "error" else res.outcome
                err_obj = {"detail": scrub_key(res.detail, settings.key), "error": code}
                return emit_output(json_mode, err_obj, 5, is_error=True, plain_text=f"fvapi: lookup: {code}: {_plain_safe(err_obj['detail'])}", secret_key=settings.key)

            hit: J = res.value
            bref: J = hit["bundle"]
            ast, archive_bytes, local_path, adet, arc = _fetch_archive(settings, run_ctx, bref["sha256"], bref["packed_bytes"])
            if ast in ("bundle_mismatch", "not_found"):
                if helper is not None:
                    helper.close()
                fail_v: J = {"causes": ["bundle_mismatch"], "diagnostics": [adet], "verdict": "fail"}
                return emit_output(json_mode, fail_v, 1, is_error=False, plain_text=_plain_verify(fail_v), secret_key=settings.key)
            if ast != "ok" or archive_bytes is None or local_path is None:
                if helper is not None:
                    helper.close()
                err_obj = {"detail": scrub_key(adet, settings.key), "error": ast}
                return emit_output(json_mode, err_obj, arc, is_error=True, plain_text=f"fvapi: lookup: {ast}: {err_obj['detail']}", secret_key=settings.key)

            bundle = read_bundle(archive_bytes)
            if bundle is None or not take_hit_agrees(bundle, hit) or not take_hit_keys_match(bundle, keys_body):
                if helper is not None:
                    helper.close()
                # Nothing of a bad bundle is kept in cache (E1)
                try:
                    local_path.unlink()
                except OSError:
                    pass
                fail_v = {"causes": ["bundle_mismatch"], "diagnostics": ["downloaded archive failed Bundle.read, hitAgrees, or asked-keys check"], "verdict": "fail"}
                return emit_output(json_mode, fail_v, 1, is_error=False, plain_text=_plain_verify(fail_v), secret_key=settings.key)

            entry = bundle.manifest["entry"]
            out_bundle = dict(bref)
            out_bundle["local_path"] = str(local_path)
            answer: J = {
                "bundle": out_bundle,
                "claim": entry["claim"],
                "entry": hit["entry"],
                "licence_spdx": entry["licence_spdx"],
                "other_matches": hit["other_matches"],
                "outcome": "hit",
                "revision": hit["revision"],
                "terms": entry["terms"],
                "title": entry["title"],
            }

            if helper is not None and step1 is not None:
                kind_v, payload_v, rc_v = run_verify_flow(
                    settings,
                    run_ctx,
                    bundle=bundle,
                    helper=helper,
                    step1=step1,
                    caller_axioms=caller_axioms,
                    export_file=None,
                )
                if kind_v == "error":
                    return emit_output(
                        json_mode,
                        payload_v,
                        rc_v,
                        is_error=True,
                        plain_text=f"fvapi: lookup: {payload_v.get('cause', payload_v['error'])}: {payload_v['detail']}",
                        secret_key=settings.key,
                    )
                answer["verification"] = payload_v
                plain_lines = [
                    f"hit: {answer['entry']} r{answer['revision']}",
                    f"bundle: {local_path}",
                    _plain_verify(payload_v),
                    *_plain_entry_unchecked(answer),
                ]
                return emit_output(json_mode, answer, rc_v, is_error=False, plain_text="\n".join(plain_lines), secret_key=settings.key)

            plain_lines = [
                f"hit: {answer['entry']} r{answer['revision']}",
                f"bundle: {local_path}",
                *_plain_entry_unchecked(answer),
            ]
            return emit_output(json_mode, answer, 0, is_error=False, plain_text="\n".join(plain_lines), secret_key=settings.key)
        finally:
            if helper is not None:
                helper.close()


def cmd_fetch(argv: list[str], json_mode: bool) -> int:
    target_arg: str | None = None
    rev_arg: int | None = None
    out_dir: str | None = None

    i = 0
    while i < len(argv):
        a = argv[i]
        if a == "--revision" and i + 1 < len(argv) and rev_arg is None:
            raw_r = argv[i + 1]
            if not re.fullmatch(r"[1-9][0-9]*", raw_r) or int(raw_r) > MAX_INT:
                raise UsageError(f"invalid --revision: {raw_r!r}")
            rev_arg = int(raw_r)
            i += 2
        elif a == "-o" and i + 1 < len(argv) and out_dir is None:
            out_dir = argv[i + 1]
            i += 2
        elif not a.startswith("-") and target_arg is None:
            target_arg = a
            i += 1
        else:
            raise UsageError(f"invalid fetch argument: {a}")

    if target_arg is None or out_dir is None:
        raise UsageError("fetch requires ID|SHA and -o DIR")

    is_sha = is_sha256(target_arg)
    if is_sha:
        if rev_arg is not None:
            raise UsageError("--revision cannot be used with an archive SHA-256")
    else:
        if not is_ident(target_arg):
            raise UsageError(f"invalid entry id or archive sha256: {target_arg!r}")

    dst = Path(out_dir)
    if dst.exists() or dst.is_symlink():
        raise UsageError(f"output directory already exists: {dst}")
    if not dst.parent.is_dir():
        raise UsageError(f"parent of output directory does not exist: {dst.parent}")

    settings = load_settings(need_network=True, need_profile=False)

    with RunContext(settings.cache_dir) as run_ctx:
        entry_resp: J | None = None
        if is_sha:
            archive_sha = target_arg
            expected_packed: int | None = None
        else:
            pq = f"/v1/entries/{target_arg}" + (f"?revision={rev_arg}" if rev_arg is not None else "")
            res = exchange(settings, run_ctx, "entry", pq, body=None, bound=MAX_OTHER_BODY)
            if res.outcome == "unsupported" or (res.outcome == "error" and res.status == 400 and res.error == "unsupported"):
                err_obj = {"detail": res.detail or "unsupported", "error": "unsupported"}
                return emit_output(json_mode, err_obj, 6, is_error=True, plain_text=f"fvapi: fetch: unsupported: {err_obj['detail']}", secret_key=settings.key)
            if res.outcome != "ok":
                code = res.error if res.outcome == "error" else res.outcome
                err_obj = {"detail": scrub_key(res.detail, settings.key), "error": code}
                return emit_output(json_mode, err_obj, 5, is_error=True, plain_text=f"fvapi: fetch: {code}: {err_obj['detail']}", secret_key=settings.key)
            entry_resp = res.value
            assert entry_resp is not None
            # CTRL:fetch-id-rev-unchecked
            if entry_resp["id"] != target_arg or (rev_arg is not None and entry_resp["revision"] != rev_arg):
                err_obj = {
                    "detail": f"entry response ({entry_resp['id']} r{entry_resp['revision']}) does not match request",
                    "error": "bad_response",
                }
                return emit_output(
                    json_mode,
                    err_obj,
                    5,
                    is_error=True,
                    plain_text=f"fvapi: fetch: bad_response: {err_obj['detail']}",
                    secret_key=settings.key,
                )
            archive_sha = entry_resp["bundle"]["sha256"]
            expected_packed = entry_resp["bundle"]["packed_bytes"]

        ast, archive_bytes, local_path, adet, arc = _fetch_archive(settings, run_ctx, archive_sha, expected_packed)
        if ast == "not_found":
            if is_sha:
                err_obj = {"detail": adet, "error": "unknown_bundle"}
                return emit_output(json_mode, err_obj, 5, is_error=True, plain_text=f"fvapi: fetch: unknown_bundle: {adet}", secret_key=settings.key)
            fail_v: J = {"causes": ["bundle_mismatch"], "diagnostics": [adet], "verdict": "fail"}
            return emit_output(json_mode, fail_v, 1, is_error=False, plain_text=_plain_verify(fail_v), secret_key=settings.key)
        if ast == "bundle_mismatch":
            fail_v = {"causes": ["bundle_mismatch"], "diagnostics": [adet], "verdict": "fail"}
            return emit_output(json_mode, fail_v, 1, is_error=False, plain_text=_plain_verify(fail_v), secret_key=settings.key)
        if ast != "ok" or archive_bytes is None or local_path is None:
            err_obj = {"detail": scrub_key(adet, settings.key), "error": ast}
            return emit_output(json_mode, err_obj, arc, is_error=True, plain_text=f"fvapi: fetch: {ast}: {err_obj['detail']}", secret_key=settings.key)

        bundle = read_bundle(archive_bytes)
        if bundle is None or (entry_resp is not None and not take_entry_agrees(bundle, entry_resp)):
            try:
                local_path.unlink()
            except OSError:
                pass
            fail_v = {"causes": ["bundle_mismatch"], "diagnostics": ["archive failed Bundle.read or entryAgrees"], "verdict": "fail"}
            return emit_output(json_mode, fail_v, 1, is_error=False, plain_text=_plain_verify(fail_v), secret_key=settings.key)

        try:
            unpack_bundle(bundle.content, dst)
        except OSError as exc:
            err_obj = {"detail": f"unpack failed: {exc}", "error": "internal"}
            return emit_output(json_mode, err_obj, 5, is_error=True, plain_text=f"fvapi: fetch: internal: {err_obj['detail']}", secret_key=settings.key)

        entry = bundle.manifest["entry"]
        out: J = {
            "bundle": {
                "local_path": str(local_path),
                "packed_bytes": bundle.packed_bytes,
                "path": f"/v1/bundles/{bundle.archive_sha256}",
                "sha256": bundle.archive_sha256,
                "unpacked_bytes": bundle.unpacked_bytes,
            },
            "claim": entry["claim"],
            "directory": str(dst),
            "entry": entry["id"],
            "licence_spdx": entry["licence_spdx"],
            "revision": entry["revision"],
            "terms": entry["terms"],
            "title": entry["title"],
        }
        plain_lines = [
            f"fetched: {entry['id']} r{entry['revision']} -> {dst}",
            *_plain_entry_unchecked(out),
        ]
        return emit_output(json_mode, out, 0, is_error=False, plain_text="\n".join(plain_lines), secret_key=settings.key)


def cmd_verify(argv: list[str], json_mode: bool) -> int:
    dir_arg: str | None = None
    challenge_file: str | None = None
    theorem_arg: str | None = None
    axioms_raw: str | None = None
    export_arg: str | None = None
    profile_flag: str | None = None

    i = 0
    while i < len(argv):
        a = argv[i]
        if a == "--challenge" and i + 1 < len(argv) and challenge_file is None:
            challenge_file = argv[i + 1]; i += 2
        elif a == "--theorem" and i + 1 < len(argv) and theorem_arg is None:
            theorem_arg = argv[i + 1]; i += 2
        elif a == "--axioms" and i + 1 < len(argv) and axioms_raw is None:
            axioms_raw = argv[i + 1]; i += 2
        elif a == "--export" and i + 1 < len(argv) and export_arg is None:
            export_arg = argv[i + 1]; i += 2
        elif a == "--profile" and i + 1 < len(argv) and profile_flag is None:
            profile_flag = argv[i + 1]; i += 2
        elif not a.startswith("-") and dir_arg is None:
            dir_arg = a; i += 1
        else:
            raise UsageError(f"invalid verify argument: {a}")

    if dir_arg is None or challenge_file is None:
        raise UsageError("verify requires DIR and --challenge FILE")
    if theorem_arg is not None and parse_lean_name_u5(theorem_arg) is None:
        raise UsageError(f"invalid --theorem name: {theorem_arg!r}")
    caller_axioms = parse_axioms_arg(axioms_raw)
    if caller_axioms is None:
        raise UsageError("invalid --axioms value")

    export_file: Path | None = None
    if export_arg is not None:
        export_file = Path(export_arg)
        if not export_file.is_file():
            raise UsageError(f"cannot read --export file: {export_file}")
        try:
            with export_file.open("rb") as fh:
                fh.read(1)
        except OSError:
            raise UsageError(f"cannot read --export file: {export_file}") from None

    settings = load_settings(profile_flag=profile_flag, need_network=False, need_profile=True)

    # D1: read DIR/manifest.json + listed files
    d1_st, bundle, d1_det = _load_bundle_dir(Path(dir_arg))
    if d1_st == "usage":
        raise UsageError(d1_det)
    if d1_st == "unsupported":
        err_obj = {"detail": d1_det, "error": "unsupported"}
        return emit_output(json_mode, err_obj, 6, is_error=True, plain_text=f"fvapi: verify: unsupported: {d1_det}", secret_key=settings.key)
    if d1_st != "ok" or bundle is None:
        fail_v: J = {"causes": ["bundle_mismatch"], "diagnostics": [d1_det], "verdict": "fail"}
        return emit_output(json_mode, fail_v, 1, is_error=False, plain_text=_plain_verify(fail_v), secret_key=settings.key)

    with RunContext(settings.cache_dir) as run_ctx:
        sysroot = resolve_sysroot(settings)
        helper = HelperSession(run_ctx.run_dir, challenge_file, theorem_arg, sysroot)
        try:
            st1, step1, _c1, rc1 = helper.start_step1()
            if st1 != "ok" or step1 is None:
                assert step1 is not None
                return emit_output(
                    json_mode,
                    step1,
                    rc1,
                    is_error=True,
                    plain_text=f"fvapi: verify: {step1.get('cause', step1['error'])}: {step1['detail']}",
                    secret_key=settings.key,
                )
            kind_v, payload_v, rc_v = run_verify_flow(
                settings,
                run_ctx,
                bundle=bundle,
                helper=helper,
                step1=step1,
                caller_axioms=caller_axioms,
                export_file=export_file,
            )
            if kind_v == "error":
                return emit_output(
                    json_mode,
                    payload_v,
                    rc_v,
                    is_error=True,
                    plain_text=f"fvapi: verify: {payload_v.get('cause', payload_v['error'])}: {payload_v['detail']}",
                    secret_key=settings.key,
                )
            return emit_output(json_mode, payload_v, rc_v, is_error=False, plain_text=_plain_verify(payload_v), secret_key=settings.key)
        finally:
            helper.close()


def main(argv: list[str] | None = None) -> int:
    args = list(sys.argv[1:] if argv is None else argv)
    json_mode = False
    if args and args[0] == "--json":
        json_mode = True
        args = args[1:]
    try:
        if not args:
            raise UsageError("missing command")
        cmd = args[0]
        rest = args[1:]
        if cmd == "--json":
            raise UsageError("--json may appear only once, first")
        if cmd == "--version":
            if rest:
                raise UsageError("--version takes no arguments")
            return emit_output(json_mode, {"version": VERSION}, 0, is_error=False, plain_text=f"fvapi {VERSION}")
        if cmd == "lookup":
            return cmd_lookup(rest, json_mode)
        if cmd == "fetch":
            return cmd_fetch(rest, json_mode)
        if cmd == "verify":
            return cmd_verify(rest, json_mode)
        raise UsageError(f"unknown command: {cmd}")
    except UsageError as exc:
        err: J = {"detail": exc.detail, "error": exc.code}
        if exc.cause is not None:
            err["cause"] = exc.cause
        return emit_output(json_mode, err, exc.exit_code, is_error=True, plain_text=f"fvapi: {exc.code}: {exc.detail}")
    except OSError as exc:
        err = {"detail": f"system error: {exc}", "error": "internal"}
        return emit_output(json_mode, err, 5, is_error=True, plain_text=f"fvapi: internal: {exc}")


if __name__ == "__main__":
    raise SystemExit(main())
