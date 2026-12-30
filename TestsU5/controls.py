"""Negative controls: run defective drivers through the same byte comparison."""
from __future__ import annotations

from collections import Counter
from dataclasses import replace
from functools import cmp_to_key

from TestsU5.reference import ART, DIG, SPEC, Entry, Json, Shelf, canonical, holds, layers, lines, peel, tie

PLANTS = ("pairwise", "collapse-id", "newest-only", "global-layers", "spec-coverage",
          "revision-text", "id-reverse", "drop-1025th", "equals-dominate", "same-target",
          "cardinality", "absent-wildcard", "miss-input-order", "stop-on-invalid")


def pairwise(a: Entry, b: Entry) -> int:
    if a.targets > b.targets:
        return -1
    if a.targets < b.targets:
        return 1
    return (tie(a) > tie(b)) - (tie(a) < tie(b))


class Wrong(Shelf):
    def __init__(self, plant: str):
        super().__init__()
        self.plant = plant

    def ordered(self, keys: dict[str, str]) -> list[Entry]:
        all_entries = list(self.entries.values())
        if self.plant == "newest-only":
            latest = {e.pair[0]: e for e in sorted(all_entries, key=lambda e: e.pair[1])}
            all_entries = list(latest.values())
        if self.plant == "global-layers":
            return [e for e in peel(all_entries) if holds(e, keys)]
        if self.plant == "absent-wildcard":
            all_entries = [replace(e, artifact=e.artifact or keys.get(ART)) for e in all_entries]
        hits = [e for e in all_entries if holds(e, keys)]
        if self.plant == "same-target" and SPEC in keys and DIG in keys:
            hits = [e for e in hits if any(t[:2] == (keys[SPEC], keys[DIG]) for t in e.targets)]
        if self.plant == "spec-coverage":
            hits = [replace(e, targets=frozenset((s, "", "", "") for s, _, _, _ in e.targets)) for e in hits]
        if self.plant == "equals-dominate":
            counts = Counter(e.targets for e in hits)
            hits = [e for e in hits if counts[e.targets] == 1]
        if self.plant == "pairwise":
            return sorted(hits, key=cmp_to_key(pairwise))
        if self.plant == "cardinality":
            return sorted(hits, key=lambda e: (-len(e.targets), tie(e)))
        if self.plant in ("revision-text", "id-reverse"):
            wrong = []
            for layer in layers(hits):
                layer.sort(key=lambda e: e.pair[0], reverse=self.plant == "id-reverse")
                layer.sort(key=lambda e: str(e.pair[1]) if self.plant == "revision-text" else e.pair[1], reverse=True)
                wrong.extend(layer)
            return wrong
        result = peel(hits)
        if self.plant == "collapse-id":
            by_id = {}
            for e in result:
                by_id.setdefault(e.pair[0], e)
            return list(by_id.values())
        if self.plant == "drop-1025th":
            del result[1024:1025]
        return result

    def lookup(self, keys: dict[str, str]) -> Json:
        result = super().lookup(keys)
        if self.plant == "miss-input-order" and "keys" in result:
            result["keys"].sort(key=lambda item: list(keys).index(item["key"]))
        return result

    def run(self, data: bytes) -> bytes:
        if self.plant != "stop-on-invalid":
            return super().run(data)
        replies = bytearray()
        for line in lines(data):
            reply = self.reply(line)
            replies.extend(canonical(reply) + b"\n")
            if "error" in reply:
                break
        return bytes(replies)
