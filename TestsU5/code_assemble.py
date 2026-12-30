"""Small binary assembler. Raw forms allow deliberate departures from Core."""
from __future__ import annotations

from collections.abc import Iterable, Sequence


MAGIC = bytes.fromhex("0061736d01000000")
EMPTY = b"\x60\0\0"
END = b"\x0b"


def u(n: int, width: int = 1, *, signed: bool = False) -> bytes:
    # Minimum width: pad either sign out to width bytes if requested.
    assert signed or n >= 0
    out = bytearray()
    while True:
        b = n & 127
        n >>= 7
        if len(out) + 1 >= width and n == (-1 if signed and b & 64 else 0):
            return bytes(out) + bytes([b])
        out.append(128 + b)


def span(b: bytes, width: int = 1) -> bytes:
    return u(len(b), width) + b


def vec(items: Iterable[bytes], width: int = 1) -> bytes:
    items = tuple(items)
    return u(len(items), width) + b"".join(items)


def sec(tag: int, content: bytes, width: int = 1) -> bytes:
    return bytes([tag]) + span(content, width)


def name(n: str | bytes) -> bytes:
    return span(n.encode() if isinstance(n, str) else n)


def imp(kind: str, desc: bytes, field: str | bytes = "port", namespace: str | bytes = "hôte") -> bytes:
    return name(namespace) + name(field) + bytes(["fbmgx".index(kind)]) + desc


def exp(label: str | bytes, index: int, kind: str = "f") -> bytes:
    return name(label) + bytes(["fbmgx".index(kind)]) + u(index)


def typ(params: bytes = b"", results: bytes = b"") -> bytes:
    return b"\x60" + span(params) + span(results)


def limits(flags: int = 0, low: int = 1, high: int = 7) -> bytes:
    return bytes([flags]) + u(low) + (u(high) if flags & 1 else b"")


def table(flags: int = 0, element: int = 112, init: bytes | None = None) -> bytes:
    head = bytes([element]) + limits(flags)
    return head if init is None else b"\x40\0" + head + init + END


def glob(value: int = 127, mutable: int = 0, init: bytes = b"\x41\0") -> bytes:
    return bytes([value, mutable]) + init + END


def data(payload: bytes, offset: int | None = None, memory: int | None = None) -> bytes:
    if offset is None:
        return b"\1" + span(payload)
    head = b"\0" if memory is None else b"\2" + u(memory)
    return head + b"\x41" + u(offset, signed=True) + END + span(payload)


def mem(index: int | None, offset: int = 0, align: int = 0, width: int = 1) -> bytes:
    flags = align if index is None else 64 | align
    return u(flags, width) + (b"" if index is None else u(index, width)) + u(offset)


def body(ops: bytes = b"", locals_: Iterable[bytes] = ()) -> bytes:
    return vec(locals_) + ops + END


def mod(bodies: Sequence[bytes] = (), *, types: Sequence[bytes] = (EMPTY,),
        imports: Sequence[bytes] = (), functions: Sequence[int] | None = None,
        tables: Sequence[bytes] = (), memories: Sequence[bytes] = (), tags: Sequence[bytes] = (),
        globals_: Sequence[bytes] = (), exports: Sequence[bytes] | None = None,
        start: int | None = None, elements: Sequence[bytes] = (), segments: Sequence[bytes] = (),
        count: int | None = None, custom: bytes | None = None, width: int = 1) -> bytes:
    # Default exports assume no function imports. With imports specify export indices.
    fn = functions if functions is not None else [0] * len(bodies)
    names = exports if exports is not None else [exp(f"r{i}", i) for i in range(len(bodies))]
    sections = [(1, types), (2, imports), (3, [u(i, width) for i in fn]), (4, tables), (5, memories),
                (13, tags), (6, globals_), (7, names), (8, []), (9, elements), (12, []),
                (10, [span(b, width) for b in bodies]), (11, segments)]
    chunks = [MAGIC]
    for tag, items in sections:
        if tag == 8 and start is not None:
            chunks.append(sec(tag, u(start, width), width))
        elif tag == 12 and count is not None:
            chunks.append(sec(tag, u(count, width), width))
        elif items:
            chunks.append(sec(tag, vec(items, width), width))
    return (sec(0, custom) if custom is not None else b"").join(chunks)
