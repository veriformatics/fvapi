"""Seeded Wasm metamorphisms. Build references by *logical* index; independently
permute the file indices in every space. No encoder from the reader is used.
"""
from __future__ import annotations

from collections.abc import Iterator
from dataclasses import dataclass
from random import Random

from TestsU5.code_assemble import EMPTY, body, data, exp, glob, imp, limits, mem, mod, name, table, u, vec
from TestsU5.code_cases import Case, Entry
from TestsU5.code_reference import Difference, Fields, Module, Thing, differences

# Logical f0 + f1 are two roots with one listing. f2 + f3 are helpers.
# f-1 = an import. Every kind gets the chance to move independently.
COUNTS = {"f": 5, "t": 3, "m": 2, "b": 2, "x": 2, "g": 2, "d": 2, "e": 2}


@dataclass(frozen=True)
class Layout:
    positions: dict[Thing, int]
    imports: int
    sizes: dict[str, int]
    padding: int

    def index(self, k: str, i: int = 0, *, signed: bool = False) -> bytes:
        return u(self.positions[k, i], self.padding, signed=signed)

    def physical(self, kind: str, items: list[bytes]) -> list[bytes]:
        assert len(items) == self.sizes[kind]
        return [items[i] for i in sorted(range(len(items)), key=lambda i: self.positions[kind, i])]


def layout(rng: Random, moved: bool) -> Layout:
    imports = rng.randrange(2, 5) if moved else 1
    positions = {("f", -1): imports - 1}
    sizes = {}
    for kind, n in COUNTS.items():
        sizes[kind] = n + (rng.randint(1, 3) if moved else 0)
        shift = imports if kind == "f" else 0
        order = list(range(sizes[kind]))
        if moved:
            rng.shuffle(order)
            if order[0] == 0:
                order[0], order[1] = order[1], order[0]
        for i, file_index in enumerate(order):
            positions[kind, i] = shift + file_index
    return Layout(positions, imports, sizes, rng.randint(2, 5) if moved else 1)


@dataclass(frozen=True)
class Built:
    raw: bytes
    layout: Layout
    metadata: Fields

    def function(self, i: int) -> int:
        return self.layout.positions["f", i]


def assemble(seed: int, plan: Layout, *, patch: int = 0, bad: bool = False) -> Built:
    # Replay the same choices for both layouts. All stack effects balance:
    # the functions, tags, blocks + indirect calls have type [] -> [].
    rng = Random(seed)
    ix, pos, sizes = plan.index, plan.positions, plan.sizes
    address = b"\x41" + u(rng.randrange(1 << 14), signed=True)
    zero = b"\x41\0"
    tag = rng.randrange(2)
    addr = mem(None if pos["m", 0] == 0 and seed % 2 else pos["m", 0], rng.randrange(300),
               rng.randrange(3), plan.padding)
    parts = [
        b"\x10" + ix("f", 2), b"\x10" + ix("f", -1), b"\x10" + ix("f", 2),
        b"\x02" + ix("t", 1, signed=True) + b"\x03\x40\x01\x0b\x0b",
        zero + b"\x11" + ix("t", 2) + ix("b", rng.randrange(2)),
        address + b"\x28" + addr + b"\x1a", b"\x3f" + ix("m", 1) + b"\x1a",
        b"\x23" + ix("g", rng.randrange(2)) + b"\x1a",
        b"\x02\x40\x1f\x40\1\0" + ix("x", tag) + b"\0\1\x0b\x0b",
        b"\xfc\x09" + ix("d", rng.randrange(2)), b"\xfc\x0d" + ix("e", rng.randrange(2)),
        b"\x20" + u(0, rng.randrange(1, 6)) + b"\x1a",
    ]
    parts.extend(rng.choices(parts, k=rng.randrange(6)))
    rng.shuffle(parts)
    root = body(b"".join(parts), [u(1, rng.randrange(1, 6)) + b"\x7f"])
    # The single altered byte belongs to a helper, not the exported roots.
    call = b"\x10" + ix("f", 3) if rng.randrange(2) else b""
    helper = body(b"\x41" + bytes([rng.randrange(64) ^ patch]) + b"\x1a" + call)
    other = body(b"\x10" + ix("f", 2) if rng.randrange(2) else b"\x01")
    spare = body(b"\xff" if bad else b"\x01" * rng.randrange(2, 9))
    bodies = plan.physical("f", [root, root, helper, other, spare] + [body()] * (sizes["f"] - 5))
    extra = [imp("f", ix("t"), f"absent{i}") for i in range(plan.imports - 1)]
    imports = [*extra, imp("f", ix("t"), "∂" + str(seed % 20))]
    exports = [exp(label, pos["f", i]) for i, label in enumerate(["a", "b", "helper", "pair", "spare"])]
    exports.extend([exp("Ω", pos["f", 0]), exp("z", pos["f", 1]), exp("_initialize", pos["f", 3]),
                    exp("__wasm_call_ctors", pos["f", 4]), exp("__wasm_apply_data_relocs", pos["f", 2])])
    rng.shuffle(exports)
    start = pos["f", seed % 5]
    # Passive data and funcref elements, in independently permuted orders.
    sizes_in_file = sorted(range(sizes["d"]), key=lambda i: pos["d", i])
    lengths = [i + (seed % 10) for i in sizes_in_file]
    segments = [data(bytes([i]) * n) for i, n in zip(sizes_in_file, lengths, strict=True)]
    elements = plan.physical("e", [b"\1\0" + vec([ix("f", i % 5)]) for i in range(sizes["e"])])
    tags = plan.physical("x", [b"\0" + ix("t", i % 3) for i in range(sizes["x"])])
    globals_ = plan.physical("g", [glob(mutable=i % 2, init=b"\x41" + u(i, signed=True))
                                  for i in range(sizes["g"])])
    memories = plan.physical("m", [limits(i % 2, 1, 3 + i) for i in range(sizes["m"])])
    tables = plan.physical("b", [table(i % 2) for i in range(sizes["b"])])
    raw = mod(bodies, types=[EMPTY] * sizes["t"], functions=[pos["t", 0]] * len(bodies), imports=imports,
              tables=tables, memories=memories, tags=tags, globals_=globals_, exports=exports, start=start,
              elements=elements, count=len(segments), segments=segments, custom=name("seed") + u(seed),
              width=plan.padding)
    return Built(raw, plan, {"imports": plan.imports, "segments": " ".join(map(str, lengths)),
                             "data_bytes": sum(lengths), "start": start, "call_ctors": pos["f", 4],
                             "apply_data_relocs": pos["f", 2], "initialize": pos["f", 3]})


def planted(a: Built, b: Built) -> None:
    # Predict G4 independently from the physical wiring. In particular,
    # a defined-index-only difference is possible even at the same index.
    am, bm = Module(a.raw), Module(b.raw)
    assert am.meta == a.metadata and bm.meta == b.metadata
    left = am.report().rows
    right = {r.index: r for r in bm.report().rows}
    assert left[0].fingerprint == left[1].fingerprint
    mapped = {(k, old): b.layout.positions[k, i] for (k, i), old in a.layout.positions.items()}
    spelling = {"x": "tag", "b": "table", "f": "function", "g": "global", "t": "type",
                "m": "memory", "d": "data segment", "e": "element segment"}
    for row in left:
        target = right[mapped["f", row.index]]
        assert row.listing == target.listing and row.fingerprint == target.fingerprint
        assert tuple((k, mapped[k, i]) for k, i in row.things) == target.things
        changes: list[Difference] = []
        for n, (k, i) in enumerate(row.things):
            j = mapped[k, i]
            if i != j:
                changes.append((f"{spelling[k]} {n} index", i, j))
            x, y = i - a.layout.imports, j - b.layout.imports
            if k == "f" and x >= 0 and x != y:
                changes.append((f"function {n} defined index", x, y))
        for label, x, y in zip(["imported functions", "data segments", "data bytes", "start function",
                                "export __wasm_call_ctors", "export __wasm_apply_data_relocs", "export _initialize"],
                               a.metadata.values(), b.metadata.values(), strict=True):
            if x != y:
                changes.append((label, x, y))
        assert differences(row, target, a.metadata, b.metadata) == changes


def generated(seed: int, count: int) -> Iterator[Case]:
    choices = Random(seed)
    for trial in range(count):
        tag = f"generated/{trial}"
        rng = Random(choices.getrandbits(64))
        s = rng.getrandbits(31)
        a = assemble(s, layout(rng, False))
        b = assemble(s, layout(rng, True))
        planted(a, b)
        changed = assemble(s, a.layout, patch=1)
        assert sum(x != y for x, y in zip(a.raw, changed.raw, strict=True)) == 1
        assert Module(a.raw).listing(a.function(0))[0] != Module(changed.raw).listing(a.function(0))[0]
        yield Case(tag + "/base", "G2,G3,G9", "disagree on a generated module", a.raw)
        yield Case(tag + "/moved", "G3,G9", "change the listing under an independent renumbering", b.raw)
        yield Case(tag + "/patch", "G3,G9", "miss a changed byte in a reached body", changed.raw)
        yield Case(tag + "/sibling", "G3,G6", "reject file for one bad body", assemble(s, b.layout, bad=True).raw)
        spoiled = bytearray(rng.choice([a, b]).raw)
        spoiled[rng.randrange(len(spoiled))] ^= 1 << rng.randrange(8)
        yield Case(tag + "/spoiled", "G3,G8", "accept or refuse a spoiled file incorrectly", bytes(spoiled))
        # Exact planted differences for a pair, independent of the random shelf.
        yield Case(tag + "/mapped", "G4,G8", "lose or reorder a planted substitution", b.raw,
                   entries=(Entry("source", a.raw, ("a", "b", "helper", "pair", "spare")),))
        # Cycle deterministically through 0..12, with two identical entries
        # under different ids for a final-key tie wherever possible.
        n = trial % 13
        ids = rng.sample(range(100, 1000), n)
        catalog = []
        for j, ident in enumerate(ids):
            if j < 2:
                source, args = a, ("a", "b")
            else:
                source = rng.choice([a, b, changed])
                chosen = sorted(rng.sample(range(5), rng.randint(1, 5)), key=source.function)
                args = tuple(str(source.function(i)) for i in chosen)
            catalog.append(Entry(f"case{ident}", source.raw, args))
        rng.shuffle(catalog)
        yield Case(tag + "/nearest", "G4,G5", "mispair or misrank a generated catalog", b.raw,
                   entries=tuple(catalog))
