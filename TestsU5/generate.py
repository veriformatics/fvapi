"""Generated shelves and metamorphic laws. Reproduce a trial by seed and index."""
from __future__ import annotations

import json
from dataclasses import dataclass
from itertools import product
from random import Random

from TestsU5.cases import Event, admit, encode, q, stream, subsets
from TestsU5.reference import ART, DIG, MAX, SPEC, Json, Target, lines


@dataclass(frozen=True)
class Trial:
    data: bytes
    permutation: bytes
    start: int
    queries: list[Json]

    def laws(self, answer: bytes, reordered: bytes) -> None:
        if answer != reordered:
            raise AssertionError("admission order changed the replies")
        rows = lines(answer)
        n = len(self.queries)
        first = rows[self.start:self.start + n]
        if first != rows[self.start + n + 1:self.start + 2*n + 1]:
            raise AssertionError("entry matching no supplied key changed a reply")
        if first[0] != rows[-2] or "hit" not in json.loads(first[0]):
            raise AssertionError("a larger entry missing the required artifact changed the hit")
        # The same property would be false for a miss's individual key lists.
        # The new strict superset becomes the head of both lists it matches;
        # every previous layer moves down one, without internal reordering.
        old = json.loads(first[1])["keys"]
        new = json.loads(rows[-1])["keys"]
        for before, after in zip(old, new, strict=True):
            head = [] if before["key"] == ART else [{"id": "near", "revision": MAX}]
            if after["matched"] != head + before["matched"]:
                raise AssertionError("incorrect per-key change after a partial match")
        # Independent of the oracle: compare actual single-key hits with the
        # actual key lists of misses, including empty lists and the full tail.
        pairs = [(cmd["keys"], json.loads(line)) for cmd, line in zip(self.queries, first, strict=True)]
        singles = {next(iter(k.items())): res for k, res in pairs if len(k) == 1}
        for _, res in pairs:
            for item in res.get("keys", []):
                single = singles[item["key"], item["value"]]
                matches = item["matched"]
                if matches and matches[0] != single.get("hit"):
                    raise AssertionError("key-list head is not that key's hit")
                full = [single["hit"], *single["others"]] if "hit" in single else []
                if full != matches:
                    raise AssertionError("key list is not that key's hit + others")


def generated(seed: int, index: int) -> Trial:
    rng = Random(f"{seed}:{index}")
    a, b, c, d, e, f, g = (f"{rng.getrandbits(256):064x}" for _ in range(7))
    tag = rng.choice(("sd1", "sd2", "0", "v" * 16))
    dx, dy, dz = [tag + ":" + value for value in (d, e, f)]
    s, t, u = rng.sample(["s", "s1", "s-1", "s.1", "s_1", "0", "9" * 128], 3)
    x = (s, dx, "M", "x")
    y = (t, dy, "N", "y")
    z = (s, dz, "M", "x")
    pool: list[Target] = [x, y, z, (s, dx, "M", "y"), (t, dx, "α", "x"), (u, dy, "β", "y")]
    ids = rng.sample(["a", "a-a", "a.a", "a0", "a_a", "aa", "0", "9"], 6)
    # Trial zero mixes a cyclic triple, an equal tie, and a global-only
    # dominator with generated postings across 1024. Later trials stay small.
    entries = [admit(ids[0], 9, x, y, art=a)]
    queries = [q({DIG: dy, ART: a, SPEC: s}), q({DIG: dy, ART: c, SPEC: s})]
    if index == 0:
        entries.extend((admit(ids[0], MAX, x, art=a), admit(ids[1], 10, z, art=a),
                        admit(ids[2], 10, z, art=a), admit(ids[3], 1, z, pool[4], art=b),
                        admit(ids[4], 2, y, art=None)))
        wide = [("wide", "p:" + g, "W", str(i)) for i in range(4)]
        for j in range(rng.randint(1025, 1035)):
            entries.append(admit(f"w{j}", rng.randint(1, 10), *rng.sample(wide, rng.randint(1, 3)), art=b))
        queries.append(q({SPEC: "wide"}))
    else:
        pairs = list(product(ids, (1, 2, 9, 10, MAX)))
        pairs.remove((ids[0], 9))
        for name, rev in rng.sample(pairs, rng.randint(1, 20)):
            ts = rng.sample(pool, rng.randint(1, rng.choice((2, 3, 6))))
            entries.append(admit(name, rev, *ts, art=rng.choice([a, a, b, None])))
        rng.shuffle(entries)
        for _ in range(rng.randint(2, 8)):
            vals = {SPEC: rng.choice((s, t, u)), ART: rng.choice((a, b)), DIG: rng.choice((dx, dy, dz))}
            queries.append(q(dict(rng.sample(list(vals.items()), rng.randint(1, 3)))))
    queries.extend(subsets(queries[0]["keys"]))
    queries.extend((q({SPEC: "absent", ART: a}), q({DIG: "none:" + d, SPEC: s})))
    for cmd in queries.copy():
        for k, v in cmd["keys"].items():
            single = q({k: v})
            if single not in queries:
                queries.append(single)

    # A duplicate and an unrelated bad line before the queries probe recovery.
    bad: list[Event] = [b"", b"\xff", q({}), admit("invalid", 1, x, x),
                        admit("invalid", rng.choice([0, MAX + 1]), x),
                        encode(q({SPEC: s})).replace(b'"keys":', b'"keys":{},"keys":')]
    errors = [entries[0], rng.choice(bad)]
    irrelevant = admit("irrelevant", 1, ("other", "z:" + g, "N", "h"), art=None)
    near = admit("near", MAX, *pool, ("extra", dx, "M", "f"), art=b)
    tail = stream(*errors, *queries, irrelevant, *queries, near, queries[0], queries[1])
    shuffled = entries.copy()
    rng.shuffle(shuffled)
    if shuffled == entries:
        shuffled.reverse()
    return Trial(stream(*entries) + tail, stream(*shuffled) + tail, len(entries) + len(errors), queries)
