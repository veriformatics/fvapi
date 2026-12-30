"""`cf1` of a WebAssembly file's functions, written from docs/code-cf1.md alone: the second
implementation that the vectors + the generated cases of stage `code` are checked against.

    cf1.py FILE...    one line a function that the file exports: index, things, listing in hex
"""

import hashlib
import pathlib
import sys
from typing import NamedTuple

FUNCTION, TYPE, TABLE, MEMORY, GLOBAL, TAG, DATA, ELEMENT = range(8)
LETTERS = "ftbmgxde"
MOST_THINGS, MOST_BYTES = 256, 2_097_152
ORDER = [1, 2, 3, 4, 5, 13, 6, 7, 8, 9, 12, 10, 11]
ABSTRACT = set(range(0x69, 0x75))
VALUES = ABSTRACT | set(range(0x7B, 0x80))


class Refused(Exception):
    """No fingerprint; the argument = malformed | unsupported | too_large."""


class Bytes:
    """A piece of a file, read front to back."""

    def __init__(self, held: bytes, at: int = 0, stop: int | None = None) -> None:
        self.held, self.at, self.stop = held, at, len(held) if stop is None else stop

    def byte(self) -> int:
        if self.at >= self.stop:
            raise Refused("malformed")
        self.at += 1
        return self.held[self.at - 1]

    def take(self, n: int) -> bytes:
        if self.at + n > self.stop:
            raise Refused("malformed")
        self.at += n
        return self.held[self.at - n : self.at]

    def number(self, most: int = 5) -> int:
        value = 0
        for place in range(most):
            low = self.byte()
            value |= (low & 0x7F) << 7 * place
            if low < 0x80:
                return value
        raise Refused("malformed")

    def index(self) -> int:
        value = self.number()
        if value >= 1 << 32:
            raise Refused("malformed")
        return value

    def positive(self) -> int:
        """A signed number that is not negative: the sign = bit 6 of the last byte."""
        value = self.index()
        if self.held[self.at - 1] & 0x40:
            raise Refused("malformed")
        return value

    def one(self, those: set[int], cause: str = "malformed") -> int:
        value = self.byte()
        if value not in those:
            raise Refused(cause)
        return value

    def part(self) -> "Bytes":
        n = self.index()
        first = self.at
        self.take(n)
        return Bytes(self.held, first, first + n)

    def end(self) -> None:
        if self.at != self.stop:
            raise Refused("malformed")


Piece = int | tuple[int, int]

ONE: dict[int, tuple[object, ...]] = {}


def rows(codes: str, *behind: object) -> None:
    for code in codes.split():
        first, _, last = code.partition("-")
        for one in range(int(first, 16), int(last or first, 16) + 1):
            ONE[one] = behind


rows("00 01 05 0A 0B 0F 19 1A 1B 45-C4 D1 D3 D4")
rows("02 03 04 06", "block")
rows("07 08", TAG)
rows("09 0C 0D 18 20 21 22 D5 D6 41", "n")
rows("0E", "labels")
rows("10 12 D2", FUNCTION)
rows("11 13", TYPE, TABLE)
rows("14 15", TYPE)
rows("1C", "types")
rows("1F", "block", "catches")
rows("23 24", GLOBAL)
rows("25 26", TABLE)
rows("28-3E", "mem")
rows("3F 40", MEMORY)
rows("42", "n10")
rows("43", "raw4")
rows("44", "raw8")
rows("D0", "heap")

FC: dict[int, tuple[object, ...]] = {n: () for n in range(8)}
FC |= {
    8: (DATA, MEMORY), 9: (DATA,), 10: (MEMORY, MEMORY), 11: (MEMORY,), 12: (ELEMENT, TABLE),
    13: (ELEMENT,), 14: (TABLE, TABLE), 15: (TABLE,), 16: (TABLE,), 17: (TABLE,)}
GAPS = {154, 162, 165, 166, 175, 176, 178, 179, 180, 187, 194, 197, 198, 207, 208, 210, 211, 212, 226, 238}


def grouped(group: int, code: int) -> tuple[object, ...] | None:
    if group == 0xFC:
        return FC.get(code)
    if group == 0xFE:
        return ("raw1",) if code == 3 else ("mem",) if code < 3 or 16 <= code <= 78 else None
    if group != 0xFD or code > 275 or code in GAPS:
        return None
    if code < 12 or code in (92, 93):
        return ("mem",)
    if code < 14:
        return ("raw16",)
    if 21 <= code <= 34:
        return ("raw1",)
    return ("mem", "raw1") if 84 <= code <= 91 else ()


class Code:
    """The pieces of a function's code."""

    def __init__(self, own: Bytes) -> None:
        self.own, self.pieces = own, list[Piece]()

    def same(self, first: int) -> None:
        self.pieces += self.own.held[first : self.own.at]

    def thing(self, kind: int, index: int) -> None:
        self.pieces.append((kind, index))

    def instruction(self) -> bool:
        own, first = self.own, self.own.at
        opcode = own.byte()
        behind = ONE.get(opcode) if opcode < 0xFC else grouped(opcode, own.index())
        if behind is None:
            raise Refused("unsupported")
        self.same(first)
        for what in behind:
            self.operand(what)
        return opcode == 0x0B

    def operand(self, what: object) -> None:
        own, first = self.own, self.own.at
        if isinstance(what, int):
            self.thing(what, own.index())
        elif what in ("block", "heap"):
            short = ABSTRACT if what == "heap" else VALUES | {0x40}
            code = own.byte()
            if code in short:
                self.same(first)
            elif 0x40 <= code < 0x80:
                raise Refused("unsupported")
            else:
                own.at = first
                self.thing(TYPE, own.positive())
        elif what == "mem":
            flags = own.number()
            if flags % 64 >= 16 or flags >= 128:
                raise Refused("unsupported")
            memory = own.index() if flags >= 64 else 0
            self.pieces.append(flags % 64)
            self.thing(MEMORY, memory)
            first = own.at
            own.number(10)
            self.same(first)
        elif what == "catches":
            n = own.index()
            self.same(first)
            for _ in range(n):
                self.pieces.append(kind := own.one({0, 1, 2, 3}, "unsupported"))
                if kind < 2:
                    self.thing(TAG, own.index())
                first = own.at
                own.number()
                self.same(first)
        else:
            if what == "labels":
                for _ in range(own.index() + 1):
                    own.number()
            elif what == "types":
                for _ in range(own.index()):
                    own.one(VALUES, "unsupported")
            elif what == "n":
                own.number()
            elif what == "n10":
                own.number(10)
            else:
                own.take(int(str(what)[3:]))
            self.same(first)


def code_pieces(own: Bytes) -> list[Piece]:
    code, first = Code(own), own.at
    for _ in range(own.index()):
        own.index()
        own.one(VALUES, "unsupported")
    code.same(first)
    while True:
        last = code.instruction()
        if own.at == own.stop:
            if not last:
                raise Refused("malformed")
            return code.pieces


def expression(own: Bytes) -> None:
    code = Code(own)
    while not code.instruction():
        pass


def limits(own: Bytes, flags: set[int]) -> tuple[int, int]:
    flag = own.one(flags, "unsupported")
    for _ in range(2 if flag & 1 else 1):
        own.number(10)
    return flag >> 2, flag >> 1 & 1


def table(own: Bytes) -> bytes:
    return bytes([own.one(ABSTRACT, "unsupported"), limits(own, {0, 1, 4, 5})[0]])


def memory(own: Bytes) -> bytes:
    return bytes(limits(own, {0, 1, 3, 4, 5, 7}))


def variable(own: Bytes) -> bytes:
    return bytes([own.one(VALUES, "unsupported"), own.one({0, 1}, "unsupported")])


def tag(own: Bytes) -> int:
    own.one({0}, "unsupported")
    return own.index()


class Thing(NamedTuple):
    names: tuple[bytes, bytes] | None
    is_: bytes | int


BRINGS = {0: (FUNCTION, Bytes.index), 1: (TABLE, table), 2: (MEMORY, memory), 3: (GLOBAL, variable), 4: (TAG, tag)}


class Module:
    def __init__(self, file: bytes) -> None:
        if file[:4] != b"\0asm" or len(file) < 8:
            raise Refused("malformed")
        if file[4:8] != b"\1\0\0\0":
            raise Refused("unsupported")
        whole, parts, order = Bytes(file, 8), dict[int, Bytes](), list[int]()
        while whole.at < whole.stop:
            number = whole.byte()
            part = whole.part()
            if number:
                order.append(number)
                parts[number] = part
        if any(n not in ORDER for n in order):
            raise Refused("unsupported")
        if order != sorted(set(order), key=ORDER.index):
            raise Refused("malformed")

        def every(number: int, read, own: Bytes | None = None) -> list:
            own = parts.get(number)
            if own is None:
                return []
            found = [read(own) for _ in range(own.index())]
            own.end()
            return found

        self.types: list[bytes] = every(1, self.signature)
        self.things: dict[int, list[Thing]] = {kind: [] for kind, _ in BRINGS.values()}
        self.imports = 0
        every(2, self.import_)
        self.imports = len(self.things[FUNCTION])
        own = every(3, Bytes.index)
        self.things[FUNCTION] += [Thing(None, one) for one in own]
        for number, kind, read in ((4, TABLE, self.table), (5, MEMORY, memory), (13, TAG, tag), (6, GLOBAL, self.variable)):
            self.things[kind] += [Thing(None, one) for one in every(number, read)]
        self.exports: list[tuple[str, int, int]] = every(7, self.export)
        self.start = None
        if 8 in parts:
            self.start = parts[8].index()
            parts[8].end()
        self.code: list[Bytes] = every(10, Bytes.part)
        self.segments: list[int] = every(11, self.segment)
        if len(own) != len(self.code):
            raise Refused("malformed")

    def signature(self, own: Bytes) -> bytes:
        own.one({0x60}, "unsupported")
        text = b""
        for _ in range(2):
            text += blob(bytes(own.one(VALUES, "unsupported") for _ in range(own.index())))
        return text

    def import_(self, own: Bytes) -> None:
        names = tuple(part.take(part.stop - part.at) for part in (own.part(), own.part()))
        kind, read = BRINGS[own.one(set(BRINGS), "unsupported")]
        self.things[kind].append(Thing((names[0], names[1]), read(own)))

    def table(self, own: Bytes) -> bytes:
        if own.held[own.at : own.at + 1] != b"\x40" or own.at == own.stop:
            return table(own)
        own.byte()
        own.one({0}, "unsupported")
        found = table(own)
        expression(own)
        return found

    def variable(self, own: Bytes) -> bytes:
        found = variable(own)
        expression(own)
        return found

    def export(self, own: Bytes) -> tuple[str, int, int]:
        part = own.part()
        try:
            name = part.take(part.stop - part.at).decode()
        except UnicodeDecodeError:
            raise Refused("malformed") from None
        return name, own.one({0, 1, 2, 3, 4}, "unsupported"), own.index()

    def segment(self, own: Bytes) -> int:
        form = own.index()
        if form > 2:
            raise Refused("unsupported")
        if form == 2:
            own.index()
        if form != 1:
            expression(own)
        part = own.part()
        return part.stop - part.at

    def describe(self, kind: int, index: int) -> list[Piece]:
        if kind in (DATA, ELEMENT):
            return [7 if kind == DATA else 8]
        every = self.types if kind == TYPE else self.things[kind]
        if index >= len(every):
            raise Refused("malformed")
        if kind == TYPE:
            return [2, *self.types[index]]
        names, is_ = self.things[kind][index]
        head = {FUNCTION: 1, TABLE: 3, MEMORY: 4, GLOBAL: 5, TAG: 6}[kind]
        pieces: list[Piece] = [head, *(b"\0" if names is None else b"\1" + blob(names[0]) + blob(names[1]))]
        if isinstance(is_, bytes):
            return pieces + [*is_]
        pieces.append((TYPE, is_))
        if kind == FUNCTION and names is None:
            own = self.code[index - self.imports]
            pieces += code_pieces(Bytes(own.held, own.at, own.stop))
        return pieces


def short(n: int) -> bytes:
    text = bytearray()
    while n >= 0x80:
        text.append(n & 0x7F | 0x80)
        n >>= 7
    return bytes(text) + bytes([n])


def blob(held: bytes) -> bytes:
    return short(len(held)) + held


def listing(module: Module, function: int) -> tuple[list[tuple[int, int]], bytes]:
    things = [(FUNCTION, function)]
    text = bytearray(b"cf1\0")
    at = 0
    while at < len(things):
        for piece in module.describe(*things[at]):
            if isinstance(piece, int):
                text += bytes([0, piece])
            else:
                if piece not in things:
                    things.append(piece)
                text += b"\1" + short(things.index(piece))
        text.append(2)
        at += 1
        if len(things) > MOST_THINGS or len(text) > MOST_BYTES:
            raise Refused("too_large")
    return things, bytes(text)


def fingerprint(text: bytes) -> str:
    return "cf1:" + hashlib.sha256(text).hexdigest()


def spelled(things: list[tuple[int, int]]) -> str:
    return " ".join(LETTERS[kind] + str(index) for kind, index in things)


def main(paths: list[str]) -> None:
    for path in paths:
        module = Module(pathlib.Path(path).read_bytes())
        counts = " ".join(str(len(module.things[kind])) for kind in (FUNCTION, TABLE, MEMORY, GLOBAL, TAG))
        print("module", len(module.types), counts, module.imports, module.start, module.segments)
        for name, kind, index in module.exports:
            if kind != 0:
                continue
            try:
                things, text = listing(module, index)
            except Refused as refused:
                print(name, index, refused)
                continue
            print(name, index, spelled(things), text.hex())


if __name__ == "__main__":
    main(sys.argv[1:])
