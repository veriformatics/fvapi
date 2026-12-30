"""U5 L13 oracle. Plain shelves, no postings: scan all pairs and peel whole layers."""
from __future__ import annotations

import json
import re
from collections.abc import Iterator
from dataclasses import dataclass
from typing import Any, NoReturn

MAX = 2**53 - 1
SPEC, ART, DIG = KEY_ORDER = ("spec_id", "artifact_sha256", "statement_digest")
FIELDS = (SPEC, DIG, "module", "declaration")
IDENT = r"[a-z0-9](?:[a-z0-9._-]{0,126}[a-z0-9])?"
SHA = r"[a-f0-9]{64}"
DIGEST = r"[a-z0-9]{1,16}:" + SHA
GRAMMAR = {SPEC: IDENT, ART: SHA, DIG: DIGEST}
Json = dict[str, Any]
Target = tuple[str, str, str, str]


@dataclass(frozen=True)
class Entry:
    pair: tuple[str, int]
    artifact: str | None
    targets: frozenset[Target]

    def ref(self) -> Json:
        return {"id": self.pair[0], "revision": self.pair[1]}


def holds(e: Entry, keys: dict[str, str]) -> bool:
    # W1a: two existentials, not one common target.
    return ((ART not in keys or e.artifact == keys[ART])
            and (SPEC not in keys or any(s == keys[SPEC] for s, _, _, _ in e.targets))
            and (DIG not in keys or any(d == keys[DIG] for _, d, _, _ in e.targets)))


def layers(candidates: list[Entry]) -> Iterator[list[Entry]]:
    rest = {e.pair: e for e in candidates}
    while rest:
        covers = {e.targets for e in rest.values()}
        layer = [e for e in rest.values() if not any(e.targets < c for c in covers)]
        yield layer
        for e in layer:
            del rest[e.pair]


def tie(e: Entry) -> tuple[int, bytes]:
    return -e.pair[1], e.pair[0].encode()


def peel(candidates: list[Entry]) -> list[Entry]:
    return [e for layer in layers(candidates) for e in sorted(layer, key=tie)]


def invalid(_: str = "") -> NoReturn:
    raise ValueError("invalid")


def obj(pairs: list[tuple[str, Any]]) -> Json:
    values = dict(pairs)
    if len(values) != len(pairs):
        invalid()
    return values


def integer(text: str) -> int:
    n = int(text)
    if text == "-0" or abs(n) > MAX:
        invalid()
    return n


def scalar(pattern: str, value: Any) -> str:
    if not isinstance(value, str) or re.fullmatch(pattern, value) is None:
        invalid()
    return value


def lean_name(value: Any) -> str:
    s = scalar(r"[^\x00-\x1f\x7f]+", value)
    if len(s.encode()) > 1024:
        invalid()
    return s


def target(t: Any) -> Target:
    if not isinstance(t, dict) or t.keys() != set(FIELDS):
        invalid()
    return (scalar(IDENT, t[SPEC]), scalar(DIGEST, t[DIG]),
            lean_name(t["module"]), lean_name(t["declaration"]))


def parse(line: bytes) -> Entry | dict[str, str]:
    # Decode explicitly: json.loads(bytes) also accepts UTF-16/32 and strips a BOM.
    # L13 fields already imply J1's depth and byte caps; encoding lean_name rejects
    # lone surrogates accepted by Python. The seam collapses all J3 errors to one.
    cmd = json.loads(line.decode("utf-8"), object_pairs_hook=obj, parse_int=integer,
                     parse_float=invalid, parse_constant=invalid)
    if not isinstance(cmd, dict):
        invalid()
    if cmd.get("op") == "lookup" and cmd.keys() == {"op", "keys"}:
        keys = cmd["keys"]
        if not isinstance(keys, dict) or not keys or not keys.keys() <= GRAMMAR.keys():
            invalid()
        return {k: scalar(GRAMMAR[k], v) for k, v in keys.items()}
    if cmd.get("op") != "admit" or cmd.keys() - {"artifact"} != {"op", "id", "revision", "targets"}:
        invalid()
    name = scalar(IDENT, cmd["id"])
    rev = cmd["revision"]
    if isinstance(rev, bool) or not isinstance(rev, int) or not 1 <= rev <= MAX:
        invalid()
    artifact = scalar(SHA, cmd["artifact"]) if "artifact" in cmd else None
    if not isinstance(cmd["targets"], list) or not 1 <= len(cmd["targets"]) <= 256:
        invalid()
    ts = [target(t) for t in cmd["targets"]]
    # Scalar order = UTF-8 byte order on each decoded component (P00d).
    if ts != sorted(set(ts)):
        invalid()
    return Entry((name, rev), artifact, frozenset(ts))


def canonical(value: Json) -> bytes:
    # Python's compact UTF-8 output agrees with J4 except for DEL.
    return json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(",", ":")).encode().replace(b"\x7f", b"\\u007f")


def lines(data: bytes) -> list[bytes]:
    # splitlines() would also split CR, and stripping would lose blank lines.
    parts = data.split(b"\n")
    if not parts[-1]:
        parts.pop()
    return parts


class Shelf:
    def __init__(self) -> None:
        self.entries: dict[tuple[str, int], Entry] = {}

    def ordered(self, keys: dict[str, str]) -> list[Entry]:
        return peel([e for e in self.entries.values() if holds(e, keys)])

    def lookup(self, keys: dict[str, str]) -> Json:
        answer = self.ordered(keys)
        if answer:
            return {"hit": answer[0].ref(), "others": [e.ref() for e in answer[1:]]}
        lists = [{"key": k, "value": keys[k],
                  "matched": [e.ref() for e in self.ordered({k: keys[k]})]}
                 for k in KEY_ORDER if k in keys]
        return {"keys": lists}

    def reply(self, line: bytes) -> Json:
        try:
            cmd = parse(line)
        except (ValueError, RecursionError):
            return {"error": "invalid"}
        if isinstance(cmd, Entry):
            if cmd.pair in self.entries:
                return {"error": "invalid"}
            self.entries[cmd.pair] = cmd
            return {"entries": len(self.entries)}
        return self.lookup(cmd)

    def run(self, data: bytes) -> bytes:
        return b"".join(canonical(self.reply(line)) + b"\n" for line in lines(data))
