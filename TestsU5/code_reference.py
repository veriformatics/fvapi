"""Independent cf1 reader + oracle. Sources: code-cf1.md, U5 G2–6,
WebAssembly Core 3 §5 + instruction index, threads + legacy exceptions.

A description interleaves literal byte strings with (kind, file index).
Numbering, encoding and ranking operate on those descriptions, not on Wasm.
"""
from __future__ import annotations

import hashlib
import json
import re
from collections.abc import Iterable, Iterator, Sequence
from dataclasses import dataclass
from typing import Any

HEADER = b"\0asm\1\0\0\0"
ORDER = (1, 2, 3, 4, 5, 13, 6, 7, 8, 9, 12, 10, 11)
KINDS: dict[str, str] = dict(zip("ftbmgxde", ("function", "type", "table", "memory", "global", "tag",
                                "data segment", "element segment"), strict=True))
SPECIAL = {"__wasm_call_ctors": "call_ctors", "__wasm_apply_data_relocs": "apply_data_relocs",
           "_initialize": "initialize"}
MODULE = {"imports": "imported functions", "segments": "data segments", "data_bytes": "data bytes",
          "start": "start function", **{v: "export " + k for k, v in SPECIAL.items()}}
HEAP = set(range(0x69, 0x75))
VALUE = HEAP | set(range(0x7B, 0x80))
Thing = tuple[str, int]
Piece = bytes | Thing
Fields = dict[str, Any]
Difference = tuple[str, int | str | None, int | str | None]


class Refused(Exception):
    def __init__(self, cause: str = "malformed", *others: str):
        super().__init__(cause)
        self.cause = cause
        self.causes = tuple(dict.fromkeys((cause, *others)))


def require(ok: bool, cause: str = "malformed") -> None:
    if not ok:
        raise Refused(cause)


def leb(n: int) -> bytes:
    # Shortest *unsigned* LEB, for the listing alone.
    return bytes([n]) if n < 128 else bytes([128 + n % 128]) + leb(n // 128)


def text(b: bytes) -> bytes:
    return leb(len(b)) + b


def canonical(value: Any) -> bytes:
    # J4 also escapes DEL; scalar order = UTF-8 byte order.
    s = json.dumps(value, sort_keys=True, ensure_ascii=False, allow_nan=False, separators=(",", ":"))
    return s.replace("\x7f", "\\u007f").encode() + b"\n"


# code-cf1.md: table in operand order. Prefix group numbers are decimal.
PLAIN = {0x00, 0x01, 0x05, 0x0A, 0x0B, 0x0F, 0x19, 0x1A, 0x1B, 0xD1, 0xD3, 0xD4}
PLAIN.update(range(0x45, 0xC5))
OPS = {**dict.fromkeys(PLAIN, ""), **dict.fromkeys([2, 3, 4, 6], "block"), 7: "x", 8: "x",
       **dict.fromkeys([9, 12, 13, 24, 32, 33, 34, 0xD5, 0xD6], "n"), 14: "labels",
       16: "f", 17: "t b", 18: "f", 19: "t b", 20: "t", 21: "t", 28: "types", 31: "block catches",
       35: "g", 36: "g", 37: "b", 38: "b", **dict.fromkeys(range(0x28, 0x3F), "mem"),
       63: "m", 64: "m", 65: "c5", 66: "c10", 67: "4", 68: "8", 0xD0: "heap", 0xD2: "f"}
FD_GAPS = {154, 162, 165, 166, 175, 176, 178, 179, 180, 187, 194, 197, 198, 207, 208,
           210, 211, 212, 226, 238}
GROUPS = {
    0xFC: dict(enumerate([""] * 8 + ["d m", "d", "m m", "m", "e b", "e", "b b", "b", "b", "b"])),
    0xFD: {**dict.fromkeys([*range(12), 92, 93], "mem"), 12: "16", 13: "16",
           **dict.fromkeys(range(21, 35), "1"), **dict.fromkeys(range(84, 92), "mem 1"),
           **dict.fromkeys(set(range(14, 21)) | set(range(35, 84)) | (set(range(94, 276)) - FD_GAPS), "")},
    0xFE: {**dict.fromkeys([0, 1, 2, *range(16, 79)], "mem"), 3: "1"},
}


class Cursor:
    def __init__(self, data: bytes):
        self.data = data
        self.i = 0

    def more(self) -> bool:
        return self.i < len(self.data)

    def peek(self) -> int:
        require(self.more())
        return self.data[self.i]

    def byte(self) -> int:
        b = self.peek()
        self.i += 1
        return b

    def take(self, n: int) -> bytes:
        start = self.i
        self.i += n
        require(self.i <= len(self.data))
        return self.data[start:self.i]

    def number(self, width: int = 5, *, signed: bool = False) -> int:
        value = 0
        for shift in range(0, width * 7, 7):
            b = self.byte()
            value += (b & 127) << shift
            if b < 128:
                return value - (1 << (shift + 7)) if signed and b & 64 else value
        raise Refused()

    def index(self, *, signed: bool = False) -> int:
        value = self.number(signed=signed)
        require(0 <= value < 1 << 32)
        return value

    def blob(self) -> bytes:
        return self.take(self.index())

    def value(self, *, reference: bool = False) -> int:
        b = self.byte()
        require(b in (HEAP if reference else VALUE), "unsupported")
        return b

    def types(self) -> bytes:
        return bytes(self.value() for _ in range(self.index()))

    def limits(self, *, memory: bool) -> bytes:
        flags = self.byte()
        require(flags in ((0, 1, 3, 4, 5, 7) if memory else (0, 1, 4, 5)), "unsupported")
        for _ in range(1 + (flags & 1)):
            self.number(10)  # Core §5.3: both address types spell limits as u64.
        return bytes([flags >> 2, (flags >> 1) & 1] if memory else [flags >> 2])

    def expression(self) -> None:
        for _ in self.instructions(constant=True):
            pass

    def instructions(self, *, constant: bool = False) -> Iterator[Piece]:
        # Preserve spans verbatim between substitutions, including opcode
        # spellings, vector lengths, labels, locals and the final end.
        start = self.i
        if not constant:
            for _ in range(self.index()):
                self.index()  # Each run count fits u32; their sum need not.
                self.value()
        last = None
        while self.more():
            last = self.byte()
            if last == 11 and constant:
                return
            if last in PLAIN:
                continue
            form = GROUPS[last].get(self.index()) if last in GROUPS else OPS.get(last)
            if form is None:
                raise Refused("unsupported")
            for part in form.split():
                before = self.i
                if part in KINDS:
                    yield self.data[start:before]
                    yield part, self.index()
                    start = self.i
                elif part in ("block", "heap"):
                    if part == "block" and self.peek() == 0x40:
                        self.byte()
                    elif self.peek() in (VALUE if part == "block" else HEAP):
                        self.byte()
                    else:
                        # Negative one-byte s33 patterns are type codes.
                        # Other lead bytes start an actual signed index.
                        require(not 0x40 <= self.peek() <= 0x7F, "unsupported")
                        yield self.data[start:before]
                        yield "t", self.index(signed=True)
                        start = self.i
                elif part == "mem":
                    flags = self.index()
                    require(flags < 128 and flags % 64 < 16, "unsupported")
                    yield self.data[start:before] + bytes([flags % 64])
                    yield "m", self.index() if flags & 64 else 0
                    start = self.i
                    self.number(10)
                elif part == "catches":
                    for _ in range(self.index()):
                        variant = self.byte()
                        require(variant <= 3, "unsupported")
                        if variant < 2:
                            yield self.data[start:self.i]
                            yield "x", self.index()
                            start = self.i
                        self.number()
                elif part == "labels":
                    for _ in range(self.index() + 1):
                        self.number()
                elif part == "types":
                    self.types()
                elif part in ("n", "c5", "c10"):
                    self.number(10 if part == "c10" else 5)
                else:
                    self.take(int(part))
        require(not constant and last == 11)
        yield self.data[start:self.i]


@dataclass(frozen=True)
class Row:
    index: int
    name: str | None
    listing: bytes = b""
    things: tuple[Thing, ...] = ()
    refused: str | None = None
    alternatives: tuple[str, ...] = ()

    @property
    def fingerprint(self) -> str:
        assert self.listing and not self.refused
        return "cf1:" + hashlib.sha256(self.listing).hexdigest()

    def fields(self) -> Fields:
        row: Fields = {"index": self.index}
        if self.name is not None:
            row["name"] = self.name
        if self.refused:
            row.update(refused=self.refused, detail="...")
        else:
            row.update(fingerprint=self.fingerprint, things=" ".join(k + str(i) for k, i in self.things))
        return row


@dataclass(frozen=True)
class Report:
    module: Fields
    rows: list[Row]

    def json(self, raw: bytes) -> Fields:
        return {"artifact_sha256": hashlib.sha256(raw).hexdigest(),
                "code": {**self.module, "functions": [row.fields() for row in self.rows]}}

    def status(self, named: bool) -> int:
        if not named:
            return 0
        causes = {r.refused for r in self.rows} - {None}
        return 2 if causes - {"unsupported"} else 6 if causes else 0


class Module:
    def __init__(self, raw: bytes):
        self.desc: dict[str, list[tuple[Piece, ...]]] = {k: [] for k in KINDS}
        self.exports: dict[str, int] = {}
        self.aliases: list[tuple[str, int]] = []
        self.bodies: list[bytes] = []
        self.meta: Fields = {"imports": 0, "data_bytes": 0}
        source = Cursor(raw)
        require(source.take(4) == HEADER[:4])
        require(source.take(4) == HEADER[4:], "unsupported")
        # G3: diagnose every independently framed section. A damaged payload
        # cannot hide a second fault in the section order, or vice versa.
        faults: list[str] = []
        counts = {3: 0, 10: 0}
        position = -1
        while source.more():
            section = source.byte()
            if section and section not in ORDER:
                faults.append("unsupported")
            try:
                c = Cursor(source.blob())
            except Refused as exc:
                # No next boundary: never resynchronize on arbitrary bytes.
                raise Refused(exc.cause, *faults) from exc
            if section not in ORDER:
                continue
            if ORDER.index(section) <= position:
                faults.append("malformed")
            position = ORDER.index(section)
            if section in (9, 12):
                continue
            try:
                count = c.index()
                if section in counts:
                    counts[section] = count
                if section == 8:
                    self.meta["start"] = count
                else:
                    self.read(section, c, count)
                require(not c.more())
            except Refused as exc:
                faults.extend(exc.causes)
        if counts[3] != counts[10]:
            faults.append("malformed")
        if faults:
            raise Refused(*faults)
        self.defined = range(self.meta["imports"], len(self.desc["f"]))
        for name, key in SPECIAL.items():
            if name in self.exports:
                self.meta[key] = self.exports[name]

    def read(self, section: int, c: Cursor, count: int) -> None:
        sizes = []
        for _ in range(count):
            if section == 1:
                require(c.byte() == 0x60, "unsupported")
                self.desc["t"].append((b"\2" + text(c.types()) + text(c.types()),))
            elif section == 2:
                origin = b"\1" + text(c.blob()) + text(c.blob())
                kind = c.byte()
                require(kind < 5, "unsupported")
                self.declare("fbmgx"[kind], origin, c)
                self.meta["imports"] += int(kind == 0)
            elif section in (3, 4, 5, 6, 13):
                self.declare({3: "f", 4: "b", 5: "m", 6: "g", 13: "x"}[section], b"\0", c)
            elif section == 7:
                try:
                    name = c.blob().decode()
                except UnicodeDecodeError as exc:
                    raise Refused() from exc
                kind = c.byte()
                require(kind < 5, "unsupported")
                index = c.index()
                if kind == 0:
                    self.aliases.append((name, index))
                    self.exports.setdefault(name, index)
            elif section == 10:
                self.bodies.append(c.blob())
            elif section == 11:
                mode = c.index()
                require(mode <= 2, "unsupported")
                if mode == 2:
                    c.index()
                if mode != 1:
                    c.expression()
                sizes.append(len(c.blob()))
            else:
                raise AssertionError(section)
        if sizes:
            self.meta["data_bytes"] = sum(sizes)
            segments = " ".join(map(str, sizes))
            if len(segments) <= 1024:
                self.meta["segments"] = segments

    def declare(self, kind: str, origin: bytes, c: Cursor) -> None:
        desc = self.desc[kind]
        if kind == "f":
            desc.append((b"\1" + origin, ("t", c.index())))
        elif kind == "b":
            initial = origin == b"\0" and c.peek() == 0x40
            if initial:
                require(c.take(2) == b"\x40\0", "unsupported")
            desc.append((b"\3" + origin + bytes([c.value(reference=True)]) + c.limits(memory=False),))
            if initial:
                c.expression()
        elif kind == "m":
            desc.append((b"\4" + origin + c.limits(memory=True),))
        elif kind == "g":
            value, mutable = c.value(), c.byte()
            require(mutable <= 1, "unsupported")
            desc.append((b"\5" + origin + bytes([value, mutable]),))
            if origin == b"\0":
                c.expression()
        elif kind == "x":
            require(c.byte() == 0, "unsupported")
            desc.append((b"\6" + origin, ("t", c.index())))
        else:
            raise AssertionError(kind)

    def select(self, names: Sequence[str]) -> list[int]:
        if not names:
            return sorted({i for _, i in self.aliases if i in self.defined})
        result = set()
        for name in names:
            if re.fullmatch(r"#[0-9]+", name):
                digits = name[1:].lstrip("0") or "0"
                index = int(digits) if len(digits) <= 10 else -1
            else:
                index = self.exports.get(name, -1)
            require(index in self.defined, "missing_function")
            result.add(index)
        return sorted(result)

    def description(self, thing: Thing) -> Iterator[Piece]:
        kind, index = thing
        if kind in ("d", "e"):
            yield b"\7" if kind == "d" else b"\x08"
            return
        require(index < len(self.desc[kind]))
        yield from self.desc[kind][index]
        if kind == "f" and index in self.defined:
            yield from Cursor(self.bodies[index - self.defined.start]).instructions()

    def listing(self, root: int) -> tuple[bytes, tuple[Thing, ...]]:
        order: list[Thing] = [("f", root)]
        number = {order[0]: 0}
        result = bytearray(b"cf1\0")
        faults: list[str] = []

        def pieces(thing: Thing) -> Iterator[Piece]:
            # Stop decoding this description on its first fault. Other things
            # already mentioned are independently reachable and framed.
            try:
                yield from self.description(thing)
            except Refused as exc:
                faults.extend(exc.causes)

        # Appending on first mention implements FIFO expansion even for cycles.
        for thing in order:
            for piece in pieces(thing):
                if isinstance(piece, bytes):
                    escaped = bytearray(len(piece) * 2)
                    escaped[1::2] = piece
                    result.extend(escaped)
                else:
                    if piece not in number:
                        if len(order) == 256:
                            raise Refused("too_large", *faults)
                        number[piece] = len(order)
                        order.append(piece)
                    result.extend(b"\1" + leb(number[piece]))
            result.append(2)
            if len(result) > 2097152:
                raise Refused("too_large", *faults)
        if faults:
            raise Refused(*faults)
        return bytes(result), tuple(order)

    def report(self, names: Sequence[str] = ()) -> Report:
        rows = []
        for index in self.select(names):
            name = min((n for n, i in self.aliases if i == index and 0 < len(n.encode()) <= 256),
                       default=None)
            try:
                listing, things = self.listing(index)
                rows.append(Row(index, name, listing, things))
            except Refused as exc:
                rows.append(Row(index, name, refused=exc.cause, alternatives=exc.causes[1:]))
        return Report(self.meta, rows)


def differences(p: Row, o: Row, proven: Fields, own: Fields) -> list[Difference] | None:
    if p.refused or o.refused or p.fingerprint != o.fingerprint or len(p.things) != len(o.things):
        return None
    out: list[Difference] = []
    for k, ((kind, a), (other, b)) in enumerate(zip(p.things, o.things, strict=True)):
        if kind != other:
            return None
        if a != b:
            out.append((f"{KINDS[kind]} {k} index", a, b))
        if kind == "f":
            left, right = a - proven["imports"], b - own["imports"]
            if (left < 0) != (right < 0):
                return None
            if left >= 0 and left != right:
                out.append((f"function {k} defined index", left, right))
    for key, what in MODULE.items():
        if proven.get(key) != own.get(key):
            out.append((what, proven.get(key), own.get(key)))
    return out


def nearest(own: Report, entries: Iterable[tuple[str, Report]]) -> list[Fields]:
    result = []
    for ident, proven in entries:
        apart = sum(proven.module.get(key) != own.module.get(key) for key in MODULE)
        matched = {}
        pairs = []
        for p in proven.rows:
            costs = []
            for o in own.rows:
                changes = differences(p, o, proven.module, own.module)
                if changes is not None:
                    pairs.append({"proven": p.index, "own": o.index, "differences": changes})
                    matched[p.fingerprint] = len(p.listing)
                    costs.append(sum(i != j for i, j in zip(p.things, o.things, strict=True)))
            apart += min(costs, default=0)
        if pairs:
            result.append({"id": ident, "common": sum(matched.values()), "apart": apart, "pairs": pairs})
    return sorted(result, key=lambda e: (-e["common"], e["apart"], e["id"]))
