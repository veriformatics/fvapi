"""WebAssembly modules as data, for the tests of `cf1`: an assembler in which every spelling is
explicit, a seeded generator of small modules (the forms of the format, no types checked), copies
with other numbers. The things' kinds = cf1.py's."""

from __future__ import annotations

import random
from dataclasses import dataclass, field, replace
from typing import NamedTuple

import cf1
from cf1 import DATA, ELEMENT, FUNCTION, GLOBAL, MEMORY, TABLE, TAG, TYPE

KINDS = (FUNCTION, TABLE, MEMORY, GLOBAL, TAG)  # the kinds that an import brings, by its number


def number(n: int, more: int = 0) -> bytes:
    """Unsigned LEB128 with so many bytes more than it needs."""
    text = bytearray(cf1.short(n))
    for _ in range(more):
        text[-1] |= 0x80
        text.append(0)
    return bytes(text)


def signed(n: int) -> bytes:
    """A type's index where a type may stand by itself."""
    text = bytearray()
    while n > 0x3F:
        text.append(n & 0x7F | 0x80)
        n >>= 7
    return bytes(text) + bytes([n])


class Ref(NamedTuple):
    """An index in code."""

    kind: int
    index: int
    alone: bool = False  # a block's or a heap type: signed
    more: int = 0


class Arg(NamedTuple):
    """A memory argument."""

    align: int
    memory: int
    named: bool
    offset: bytes


Part = bytes | Ref | Arg
Code = list[Part]
END: Code = [b"\x0b"]


class Import(NamedTuple):
    source: bytes
    name: bytes
    kind: int
    is_: int | bytes  # a function's, a tag's type | the bytes of the others


class Function(NamedTuple):
    type: int
    locals: bytes
    code: Code


@dataclass
class Module:
    types: list[bytes] = field(default_factory=list)
    imports: list[Import] = field(default_factory=list)
    functions: list[Function] = field(default_factory=list)
    tables: list[tuple[bytes, Code]] = field(default_factory=list)  # behind `40 00` where code follows
    memories: list[bytes] = field(default_factory=list)
    tags: list[int] = field(default_factory=list)
    globals: list[tuple[bytes, Code]] = field(default_factory=list)
    exports: list[tuple[bytes, int, int]] = field(default_factory=list)
    start: int | None = None
    elements: list[list[int]] = field(default_factory=list)
    data: list[tuple[int, Code, bytes]] = field(default_factory=list)  # form, place, bytes
    custom: list[tuple[int, bytes]] = field(default_factory=list)  # in front of section number …, contents

    def own(self, kind: int) -> list:
        return {FUNCTION: self.functions, TYPE: self.types, TABLE: self.tables, MEMORY: self.memories,
                GLOBAL: self.globals, TAG: self.tags, DATA: self.data, ELEMENT: self.elements}[kind]

    def brought(self, kind: int) -> int:
        return sum(one.kind == kind for one in self.imports)

    def count(self, kind: int) -> int:
        return self.brought(kind) + len(self.own(kind))


def spell(code: Code) -> bytes:
    text = b""
    for part in code:
        if isinstance(part, Ref):
            text += signed(part.index) if part.alone else number(part.index, part.more)
        elif isinstance(part, Arg):
            text += number(part.align + (64 if part.named else 0))
            text += (number(part.memory) if part.named else b"") + part.offset
        else:
            text += part
    return text


def many(own: list[bytes]) -> bytes:
    return number(len(own)) + b"".join(own)


def sections(m: Module) -> list[tuple[int, bytes]]:
    blob = cf1.blob
    parts = {
        1: m.types,
        2: [blob(one.source) + blob(one.name) + bytes([KINDS.index(one.kind)]) + (
            (b"\0" if one.kind == TAG else b"") + number(one.is_) if isinstance(one.is_, int) else one.is_) for one in m.imports],
        3: [number(one.type) for one in m.functions],
        4: [b"\x40\0" + own + spell(code) if code else own for own, code in m.tables],
        5: m.memories,
        13: [b"\0" + number(own) for own in m.tags],
        6: [own + spell(code) for own, code in m.globals],
        7: [blob(name) + bytes([KINDS.index(kind)]) + number(index) for name, kind, index in m.exports],
        9: [b"\1\0" + many([number(index) for index in own]) for own in m.elements],
        10: [blob(one.locals + spell(one.code)) for one in m.functions],
        11: [number(form) + (number(0) if form == 2 else b"") + spell(place) + blob(held) for form, place, held in m.data]}
    found = {n: many(own) for n, own in parts.items() if own}
    if m.start is not None:
        found[8] = number(m.start)
    if m.data:
        found[12] = number(len(m.data))
    return [(n, found[n]) for n in cf1.ORDER if n in found]


def file(m: Module) -> bytes:
    text = b"\0asm\1\0\0\0"
    custom = list(m.custom)
    for n, contents in sections(m):
        while custom and custom[0][0] <= cf1.ORDER.index(n):
            text += b"\0" + cf1.blob(custom.pop(0)[1])
        text += bytes([n]) + cf1.blob(contents)
    return text + b"".join(b"\0" + cf1.blob(contents) for _, contents in custom)


# Generated modules

def code_of(r: random.Random, m: Module, length: int) -> Code:
    """Instructions at random, each with operands of its form; no block is closed on purpose."""
    def thing(kind: int, alone: bool = False) -> Ref | None:
        return Ref(kind, r.randrange(m.count(kind)), alone, r.choice((0, 0, 0, 1, 2))) if m.count(kind) else None

    def raw(most: int) -> bytes:
        return number(r.choice((0, 1, 5, 200, 70000)), r.choice((0, 0, 0, 1)) if most > 5 else 0)

    def operand(what: object) -> Code | None:
        if isinstance(what, int):
            own = thing(what)
            return None if own is None else [own]
        if what in ("block", "heap"):
            own = thing(TYPE, True)
            if own is None or r.random() < 0.5:
                return [bytes([r.choice(sorted(cf1.ABSTRACT if what == "heap" else cf1.VALUES | {0x40}))])]
            return [own]
        if what == "mem":
            count = m.count(MEMORY)
            memory = r.randrange(count) if count else 0
            named = memory > 0 or r.random() < 0.2
            return [Arg(r.randrange(5), memory, named, raw(10))] if count else None
        if what == "labels":
            n = r.randrange(4)
            return [number(n) + b"".join(number(r.randrange(300)) for _ in range(n + 1))]
        if what == "types":
            return [many([bytes([r.choice(sorted(cf1.VALUES))]) for _ in range(r.randrange(3))])]
        if what == "catches":
            clauses: Code = []
            n = r.randrange(3) if m.count(TAG) else 0
            for _ in range(n):
                kind = r.randrange(4)
                clauses += [bytes([kind])] + ([Ref(TAG, r.randrange(m.count(TAG)))] if kind < 2 else []) + [number(r.randrange(9))]
            return [number(n), *clauses]
        if what in ("n", "n10"):
            return [raw(5 if what == "n" else 10)]
        return [r.randbytes(int(str(what)[3:]))]

    found: Code = []
    while length > 0:
        group = r.choice((0, 0, 0, 0, 0, 0xFC, 0xFD, 0xFE))
        opcode = r.choice(sorted(cf1.ONE)) if group == 0 else r.randrange(280)
        behind = cf1.ONE[opcode] if group == 0 else cf1.grouped(group, opcode)
        if behind is None:
            continue
        operands = [operand(what) for what in behind]
        if None in operands:
            continue
        found.append(bytes([opcode]) if group == 0 else bytes([group]) + number(opcode, r.choice((0, 0, 0, 1))))
        for own in operands:
            found += own or []
        length -= 1
    return found


def module(r: random.Random) -> Module:
    """A small module; names of imports and exports repeat, types and code do too."""
    def values(most: int) -> bytes:
        return many([bytes([r.choice((0x7F, 0x7E, 0x7D, 0x7C, 0x7B, 0x70, 0x6F))]) for _ in range(r.randrange(most))])

    def limits(flags: tuple[int, ...]) -> bytes:
        flag = r.choice(flags)
        return bytes([flag]) + number(r.randrange(200)) + (number(r.randrange(70000)) if flag & 1 else b"")

    def place() -> Code:
        return [r.choice((b"\x41", b"\x42")) + number(r.randrange(64))] + END

    m = Module(types=[b"\x60" + values(4) + values(3) for _ in range(r.randint(1, 5))])
    tables, memories = (0, 1, 4, 5), (0, 1, 3, 4, 5, 7)
    is_ = {FUNCTION: lambda: r.randrange(len(m.types)), TAG: lambda: r.randrange(len(m.types)),
           TABLE: lambda: b"\x70" + limits(tables), MEMORY: lambda: limits(memories),
           GLOBAL: lambda: bytes([r.choice((0x7F, 0x7E)), r.randrange(2)])}
    for _ in range(r.randrange(9)):
        kind = r.choice((FUNCTION, FUNCTION, *KINDS))
        m.imports.append(Import(r.choice((b"env", b"wasi", b"GOT.mem")), r.choice((b"a", b"b", b"", "é".encode())), kind, is_[kind]()))
    m.tables = [(b"\x70" + limits(tables), [b"\xd0\x70"] + END if r.random() < 0.3 else []) for _ in range(r.randrange(3))]
    m.memories = [limits(memories) for _ in range(r.randrange(3))]
    m.tags = [r.randrange(len(m.types)) for _ in range(r.randrange(3))]
    m.globals = [(bytes([r.choice((0x7F, 0x7E)), r.randrange(2)]), place()) for _ in range(r.randrange(4))]
    m.data = [r.choice(((0, place()), (1, []), (2, place()))) + (r.randbytes(r.randrange(40)),) for _ in range(r.randrange(4))]
    m.functions = [Function(r.randrange(len(m.types)), b"\0", []) for _ in range(r.randint(1, 8))]
    functions = m.count(FUNCTION)
    m.elements = [[r.randrange(functions) for _ in range(r.randrange(4))] for _ in range(r.randrange(3))]
    for i, own in enumerate(m.functions):
        held = many([number(r.randrange(1, 90)) + bytes([r.choice((0x7F, 0x7E))]) for _ in range(r.randrange(3))])
        m.functions[i] = Function(own.type, held, code_of(r, m, r.randrange(12)) + END)
    if len(m.functions) > 1 and r.random() < 0.3:
        m.functions[-1] = m.functions[0]
    names = [b"f", b"g", b"calc", b"", "é".encode(), b"__wasm_call_ctors", b"_initialize", b"n" * 256, b"n" * 257]
    m.exports = [(r.choice(names), kind, r.randrange(m.count(kind))) for kind in
                 [r.choice((FUNCTION, FUNCTION, FUNCTION, *KINDS)) for _ in range(r.randrange(9))] if m.count(kind)]
    m.start = r.randrange(functions) if r.random() < 0.3 else None
    m.custom = [(r.randrange(13), b"\x04name" + r.randbytes(5)) for _ in range(r.randrange(3))]
    m.custom.sort(key=lambda one: one[0])
    return m


def renumbered(r: random.Random, m: Module, more: bool = True) -> tuple[Module, dict[int, list[int]]]:
    """The same module with its things in another order, some unrelated ones among them; for each kind
    the new index of each old one."""
    imports: list[tuple[int | None, Import]] = list(enumerate(m.imports))
    if more:
        imports += [(None, Import(b"env", b"more", kind, 0 if kind in (FUNCTION, TAG) else b"\x7f\0"))
                    for kind in r.choices((FUNCTION, GLOBAL, TAG), k=r.randrange(4))]
    r.shuffle(imports)
    extra = {TYPE: b"\x60\0\0", FUNCTION: Function(0, b"\0", END), TABLE: (b"\x70\0\0", []), MEMORY: b"\0\0", TAG: 0,
             GLOBAL: (b"\x7f\0", [b"\x41\0", *END]), DATA: (1, [], b"more"), ELEMENT: [0]}
    to: dict[int, list[int]] = {}
    orders: dict[int, list[int | None]] = {}
    for kind in extra:
        front = [i for i, one in imports if one.kind == kind] if kind in KINDS else []
        olds = [i for i, one in enumerate(m.imports) if one.kind == kind] if kind in KINDS else []
        order: list[int | None] = list(range(len(m.own(kind))))
        if more and r.random() < 0.5:
            order.append(None)
        r.shuffle(order)
        orders[kind] = order
        to[kind] = [front.index(i) for i in olds] + [len(front) + order.index(i) for i in range(len(m.own(kind)))]

    def moved(code: Code) -> Code:
        return [part._replace(index=to[part.kind][part.index]) if isinstance(part, Ref) else
                part._replace(memory=to[MEMORY][part.memory], named=part.named or to[MEMORY][part.memory] > 0)
                if isinstance(part, Arg) else part for part in code]

    def ordered(kind: int, change) -> list:
        own = m.own(kind)
        return [extra[kind] if i is None else change(own[i]) for i in orders[kind]]

    return replace(
        m, types=ordered(TYPE, lambda own: own),
        imports=[one._replace(is_=to[TYPE][one.is_]) if i is not None and isinstance(one.is_, int) else one for i, one in imports],
        functions=ordered(FUNCTION, lambda own: Function(to[TYPE][own.type], own.locals, moved(own.code))),
        tables=ordered(TABLE, lambda own: (own[0], moved(own[1]))), memories=ordered(MEMORY, lambda own: own),
        tags=ordered(TAG, lambda own: to[TYPE][own]), globals=ordered(GLOBAL, lambda own: (own[0], moved(own[1]))),
        exports=[(name, kind, to[kind][index]) for name, kind, index in m.exports],
        start=None if m.start is None else to[FUNCTION][m.start],
        elements=ordered(ELEMENT, lambda own: [to[FUNCTION][i] for i in own]), data=ordered(DATA, lambda own: own)), to


def every_opcode() -> Module:
    """Two functions an opcode, 0–251 and 0–300 behind each group's byte, `call 16` over and over behind it, 24 or 25
    bytes of 16: one byte more or less that an instruction takes = no code, two = another listing."""
    behind = [b"\x10" * n + b"\x0b" for n in (24, 25)]
    bodies = [bytes([one]) for one in range(0xFC)] + [bytes([group]) + number(one) for group in (0xFC, 0xFD, 0xFE, 0xFF) for one in range(301)]
    kinds = {FUNCTION: 0, TABLE: b"\x70\0\0", MEMORY: b"\0\0", GLOBAL: b"\x7f\0", TAG: 0}
    return Module(types=[b"\x60\0\0"] * 17, imports=[Import(b"m", number(i), kind, is_) for kind, is_ in kinds.items() for i in range(17)],
                  functions=[Function(0, b"\0", [body + more]) for body in bodies for more in behind],
                  data=[(1, [], b"")] * 17, elements=[[]] * 17)
