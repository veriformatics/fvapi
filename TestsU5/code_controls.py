"""Wrong programs for the two seams. Compare via the same drivers as the binaries."""
from __future__ import annotations

from collections.abc import Iterator, Sequence

from TestsU5.code_reference import (
    MODULE, Cursor, Fields, Module, Piece, Refused, Report, Thing, leb,
)


class Thin(Module):
    def listing(self, root: int) -> tuple[bytes, tuple[Thing, ...]]:
        self.root = root
        return super().listing(root)

    def description(self, thing: Thing) -> Iterator[Piece]:
        if thing[0] == "f" and thing[1] != self.root and thing[1] in self.defined:
            yield from self.desc["f"][thing[1]]
        else:
            yield from super().description(thing)


class FileNumber(Module):
    def listing(self, root: int) -> tuple[bytes, tuple[Thing, ...]]:
        raw, things = super().listing(root)
        c = Cursor(raw)
        out = bytearray(c.take(4))
        while c.more():
            tag = c.byte()
            out.append(tag)
            if tag == 0:
                out.append(c.byte())
            elif tag == 1:
                out.extend(leb(things[c.index()][1]))
        return bytes(out), things


class Count(Module):
    def report(self, names: Sequence[str] = ()) -> Report:
        report = super().report(names)
        return Report({**report.module, "imports": 0}, report.rows)


class MemoryIndex(Module):
    def description(self, thing: Thing) -> Iterator[Piece]:
        for piece in super().description(thing):
            if isinstance(piece, tuple) and piece[0] == "m":
                yield leb(piece[1])
            else:
                yield piece


class MergeTypes(Module):
    def description(self, thing: Thing) -> Iterator[Piece]:
        types = self.desc["t"]
        for piece in super().description(thing):
            if isinstance(piece, tuple) and piece[0] == "t" and piece[1] < len(types):
                yield "t", types.index(types[piece[1]])
            else:
                yield piece


class ExportName(Module):
    def description(self, thing: Thing) -> Iterator[Piece]:
        if thing[0] == "f":
            yield min((n.encode() for n, i in self.exports.items() if i == thing[1]), default=b"")
        yield from super().description(thing)


class Fatal(Module):
    def report(self, names: Sequence[str] = ()) -> Report:
        report = super().report(names)
        for row in report.rows:
            if row.refused:
                raise Refused(row.refused)
        return report


class LastName(Module):
    def report(self, names: Sequence[str] = ()) -> Report:
        from dataclasses import replace
        report = super().report(names)
        rows = []
        for row in report.rows:
            high = max((n for n, i in self.exports.items() if i == row.index), default=None)
            rows.append(replace(row, name=high))
        return Report(report.module, rows)


READERS: dict[str, type[Module]] = {
    "omit-callee-code": Thin, "absolute-numbers": FileNumber, "zero-imports": Count,
    "literal-memory-index": MemoryIndex, "merge-types": MergeTypes, "include-names": ExportName,
    "fatal-row": Fatal, "highest-alias": LastName,
}
RANKINGS = ("reverse-changes", "derived-in-apart", "repeat-common", "reverse-id", "one-pair",
            "all-pairs-cost", "ignore-module")


def perturb(variant: str, raw: bytes, matches: list[Fields]) -> list[Fields]:
    # Recompute costs from changes to avoid depending on the correct score.
    if variant == "reverse-id":
        matches.sort(key=lambda e: e["id"], reverse=True)
    lengths = {r.index: len(r.listing) for r in Module(raw).report().rows}
    module = set(MODULE.values())
    for e in matches:
        if variant == "reverse-changes":
            for pair in e["pairs"]:
                pair["differences"].reverse()
        elif variant in ("derived-in-apart", "all-pairs-cost", "ignore-module"):
            per_proven: dict[int, list[int]] = {}
            fields = set()
            for pair in e["pairs"]:
                labels = [change[0] for change in pair["differences"]]
                fields.update(module.intersection(labels))
                n = sum(k not in module and (variant == "derived-in-apart" or " defined " not in k)
                        for k in labels)
                per_proven.setdefault(pair["proven"], []).append(n)
            e["apart"] = sum(sum(v) if variant == "all-pairs-cost" else min(v) for v in per_proven.values())
            if variant != "ignore-module":
                e["apart"] += len(fields)
        elif variant == "repeat-common":
            e["common"] = sum(lengths[pair["own"]] for pair in e["pairs"])
        elif variant == "one-pair":
            e["pairs"] = e["pairs"][:1]
    return sorted(matches, key=lambda e: (-e["common"], e["apart"]))
