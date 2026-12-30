"""L1–L3 + L13 named transcripts. Each case starts with a fresh driver."""
from __future__ import annotations

import json
from dataclasses import dataclass
from itertools import combinations, permutations, product
from collections.abc import Iterator

from TestsU5.reference import ART, DIG, FIELDS, MAX, SPEC, Json, Target

ARGS = ("dev", "lookup", "run")
A, B, C = "0" * 64, "1" * 64, "f" * 64
D, E, F = "sd1:" + A, "sd1:" + B, "sd1:" + C
X = ("x", D, "M", "f")
Y = ("y", E, "N", "g")
Z = ("z", F, "O", "h")
ART_ONLY = {ART: A}
ALL = {DIG: D, ART: A, SPEC: "x"}  # input order reverses L3
Event = bytes | Json


@dataclass(frozen=True)
class Case:
    ident: str
    clause: str
    catches: str
    data: bytes
    args: tuple[str, ...] = ARGS

    def row(self) -> str:
        return "\t".join((self.ident, self.clause, self.catches))


def encode(event: Event) -> bytes:
    if isinstance(event, bytes):
        return event
    return json.dumps(event, separators=(",", ":"), ensure_ascii=False).encode()


def stream(*events: Event) -> bytes:
    return b"".join(encode(e) + b"\n" for e in events)


def record(t: Target) -> Json:
    return dict(zip(FIELDS, t, strict=True))


def admit(name: str, rev: int, *ts: Target, art: str | None = A) -> Json:
    event: Json = {"op": "admit", "id": name, "revision": rev, "targets": [record(t) for t in sorted(ts)]}
    if art is not None:
        event["artifact"] = art
    return event


def q(keys: Json) -> Json:
    return {"op": "lookup", "keys": keys}


def subsets(keys: Json) -> Iterator[Json]:
    for size in range(1, len(keys) + 1):
        for ps in combinations(keys.items(), size):
            yield q(dict(ps))


def invalids(*events: Event) -> bytes:
    # Positive controls bracket the group: neither reset nor partial insert survives.
    return stream(admit("safe", 1, X), *events, q(ALL), admit("a", 1, Y), q(ART_ONLY))


def framing() -> Iterator[Case]:
    for name, args in (("missing", ARGS[:-1]), ("other", (*ARGS[:-1], "rank")),
                       ("extra", (*ARGS, "extra")), ("flag", (*ARGS, "--bad"))):
        yield Case("args/" + name, "L13", "accept wrong arguments or exit other than 2", b"", args)
    yield Case("frame/empty", "L13", "invent a line for empty stdin", b"")
    one = admit("a", 1, X)
    yield Case("frame/blank", "L13,J2", "strip blank lines, split on CR, stop after invalid or append a line after LF",
               stream(b"", one, b"", b" \r\t", b"\r" + encode(q(ALL)) + b"\r", b"", q(ART_ONLY), b""))
    yield Case("frame/last", "L13", "lose final unterminated lookup", stream(one) + encode(q(ALL)))
    yield Case("frame/whitespace", "L13", "drop final nonempty whitespace without LF", stream(one) + b" \t")
    yield Case("frame/waits-for-eof", "L13", "start writing replies before consuming the input",
               b"\n" * 8192 + b" " * (256 * 1024) + stream(q(ALL)))


def discovery() -> Iterator[Case]:
    yield Case("keys/empty", "L1,L3", "hit an empty shelf, drop empty lists or permute miss keys", stream(*subsets(ALL)))
    split = {DIG: E, ART: A, SPEC: "x"}
    yield Case("keys/split", "L1,W1a", "require a common target for spec and digest, or ignore a key",
               stream(admit("split", 2, Y, X), admit("x", 3, X), admit("y", 4, Y),
                      admit("wrong-subject", 5, X, Y, Z, art=B), *subsets(split)))
    yield Case("keys/history", "L1,L3", "hide a replaced revision or combine keys across revisions of one id",
               stream(admit("same", 10, X), admit("same", 1, Y, art=B), q({DIG: E}),
                      admit("same", MAX, Z, art=None), q(ALL), q({DIG: E, ART: B, SPEC: "y"}),
                      q({DIG: E, ART: A, SPEC: "z"}), q({DIG: D, SPEC: "y"})))
    yield Case("keys/artifact", "L1,W1a", "treat absent artifact as wildcard, digest as artifact, or match only a prefix",
               stream(admit("none", 4, X, art=None), admit("near", 5, X, art=A[:-1] + "1"),
                      admit("exact", 1, X), *subsets(ALL), q({ART: B}), q({ART: A[:-1] + "1"})))
    unknown = ["0:" + A, "sd2:" + A, "a1" * 8 + ":" + A]
    yield Case("keys/tags", "L13,P00b", "limit the seam to sd1 or compare digest bodies without tags",
               stream(admit("known", 5, X), *(q({DIG: d}) for d in unknown),
                      *(admit("tag", n, ("x", d, "M", "f")) for n, d in enumerate(unknown, 1)),
                      *(q({DIG: d}) for d in [D, *unknown]), q({SPEC: "x"})))
    multi = (X, ("x", E, "M", "g"), ("y", D, "M", "f"), ("x", D, "M", "g"), ("x", D, "N", "f"))
    yield Case("keys/repeated-target-keys", "L1,L2,P00d", "reject shared fields or emit a posting per witness instead of per pair",
               stream(admit("many", 1, *multi), admit("one", 5, X), *subsets(ALL), q({SPEC: "y", DIG: E})))
    # Every binary pattern of present/empty lists for two or three keys.
    # One key with any match is always a hit.
    disjoint = [admit("s", 4, ("x", E, "S", "s"), art=B), admit("s", 1, ("x", E, "S", "s"), Z, art=B),
                admit("a", 4, Y), admit("a", 1, Y, Z), admit("d", 4, ("y", D, "D", "d"), art=None),
                admit("d", 1, ("y", D, "D", "d"), Z, art=None)]
    combinations_of_lists = [dict(zip((DIG, ART, SPEC), vs, strict=True))
                             for vs in product((D, "miss:" + A), (A, C), ("x", "w"))]
    for size in (2, 3):
        queries = [q(dict(items)) for vals in combinations_of_lists for items in combinations(vals.items(), size)]
        yield Case(f"miss/{size}", "L1,L2,L3", "union instead of conjunction, omit/reorder lists or rank over the wrong key",
                   stream(*disjoint, *queries))
    yield Case("miss/growth", "L1,L3", "freeze every list when a new revision satisfies only some keys of a miss",
               stream(q(ALL), admit("one", 1, X, art=B), q(ALL), q({SPEC: "x"}), q({DIG: D}), q(ART_ONLY)))
    yield Case("miss/pairwise", "L1,L3", "combine three pairwise witnesses into one hit",
               stream(admit("sa", 3, ("x", E, "M", "f")), admit("ad", 2, ("y", D, "M", "f")),
                      admit("sd", 1, X, art=B), *subsets(ALL)))


def ranking() -> Iterator[Case]:
    by_art = q(ART_ONLY)
    yield Case("rank/pairs", "L1,L2", "peel by id instead of revision pair, or lose unrelated coverage of the same id",
               stream(admit("one", 10, X), admit("one", MAX, Z), admit("one", 1, X, Y),
                      admit("one", 9, Y), by_art, q({SPEC: "x"}), q({SPEC: "y"})))
    yield Case("rank/local", "L1,L2", "an excluded superset lowers a candidate's rank even though its artifact differs",
               stream(admit("a", 10, X), admit("b", 9, Z), by_art, admit("else", 11, X, Y, art=B), by_art))
    chain: list[Target] = [("x", D, "M", f"n{i:03d}") for i in range(65)]
    yield Case("rank/chain", "L2", "truncate deep layers or miss a strict superset across 64 candidates",
               stream(*(admit(f"c{i}", 66 - i, *chain[:i]) for i in range(1, 66)), q(ALL)))
    yield Case("rank/antichain", "L2", "rank incomparable sets by cardinality or shared fields",
               stream(admit("small", 5, X), admit("large", 1, Y, Z, ("x", D, "M", "h")),
                      admit("middle", 2, ("x", D, "M", "g"), Z), by_art, q({SPEC: "x"})))
    yield Case("rank/parents", "L2", "use number of supersets or shortest path, not longest strict chain",
               stream(admit("a", 9, X), admit("b", 7, X, Y), admit("c", 8, X, Y, Z),
                      admit("d", 3, X, ("w", E, "W", "j")), admit("e", 4, Y),
                      admit("f", 6, Z), admit("g", 1, Z, ("w", E, "W", "j")), by_art))
    cycle = [admit("a", 1, X, Y), admit("b", 3, X), admit("c", 2, Z)]
    for order in permutations(range(3)):
        label = "".join("abc"[i] for i in order)
        yield Case("cycle/" + label, "L2,Ranking", "pairwise comparison cycles; insertion order changes the pick",
                   stream(*(cycle[i] for i in order), by_art))
    yield Case("rank/equal", "L2", "let equal sets dominate, merge their entries or lose identical revisions",
               stream(admit("b", 1, X, Y), admit("a", 1, X, Y), admit("a", 8, X, Y), admit("b", MAX, X), q(ALL)))
    for label, alt in (("spec", ("y", D, "M", "f")), ("digest", ("x", E, "M", "f")),
                       ("module", ("x", D, "N", "f")), ("declaration", ("x", D, "M", "g"))):
        yield Case("rank/" + label, "L2,P00d", "ignore " + label + " in complete coverage",
                   stream(admit("old", 1, X, alt), admit("new", 2, X), q(ALL)))
    names = ["a", "a-a", "a.a", "a0", "a10", "a9", "a_a", "aa", "aa1", "b", "0", "9", "z" * 128]
    yield Case("rank/id-bytes", "L2", "locale, natural or reverse order for prefixes, punctuation or digits",
               stream(*(admit(name, 10, X) for name in reversed(names)), q(ALL)))
    yield Case("rank/numbers", "L2,P00b", "sort revisions as text, by arrival, or in a narrow integer",
               stream(*(admit("a", n, X) for n in (MAX, 9, 10, MAX - 1, 1, 2**32, 2**32 - 1)), q(ALL)))


def boundaries() -> Iterator[Case]:
    for k, v in ALL.items():
        commands: list[Event] = []
        for i in range(1, 2050):
            commands.append(admit(f"p{2050-i:04d}", 1 + i % 11, X))
            if i in (1023, 1024, 1025, 2048, 2049):
                absent = {SPEC: "missing"} if k == ART else {ART: C}
                commands.extend((q({k: v}), q({k: v, **absent})))
        yield Case("postings/" + k, "L1,L2,L3,L13", "drop, duplicate or misorder postings on either side of 1024 and 2048",
                   stream(*commands))


def membership() -> Iterator[Case]:
    base = admit("a", 1, X)
    ask = q(ALL)
    reversed_target = dict(reversed(record(X).items()))
    shuffled = dict(reversed((base | {"targets": [reversed_target]}).items()))
    yield Case("members/order", "L13,J2,J3,J4", "require sorted JSON input or preserve input order or escapes in output",
               stream(b"\t " + encode(shuffled).replace(b'"x"', b'"\\u0078"') + b"\r ",
                      encode(dict(reversed(ask.items()))).replace(b"spec_id", b"spec_\\u0069d"),
                      b'{"keys":{"spec_id":"\\u0077"},"op":"look\\u0075p"}'))
    missing: list[Event] = []
    for cmd in (base, ask):
        missing.extend({k: v for k, v in cmd.items() if k != drop} for drop in cmd if drop != "artifact")
    missing.extend(base | {"targets": [{k: v for k, v in record(X).items() if k != drop}]} for drop in FIELDS)
    yield Case("members/missing", "L13", "accept a missing required member or an empty set of keys",
               invalids(*missing, q({})))
    yield Case("members/unknown", "L13", "ignore extra root, target or key members, or accept a different operation",
               invalids(base | {ART: A}, ask | {"id": "a"}, base | {"targets": [record(X) | {"extra": 0}]},
                        q(ALL | {"artifact": A}), q({"unknown": "a"}), ask | {"op": "LOOKUP"}, base | {"op": "admit "}))
    yield Case("members/duplicates", "L13,J3", "first/last wins, or compare keys before decoding escapes",
               invalids(encode(base).replace(b'"id":', b'"id":"a","id":'),
                        encode(base).replace(b'"module":', b'"mod\\u0075le":"N","module":'),
                        encode(ask).replace(b'"keys":', b'"keys":{},"keys":'),
                        encode(ask).replace(b'"spec_id":', b'"spec_id":"y","spec_\\u0069d":'),
                        encode(ask).replace(b'"op":', b'"op":"lookup","op":')))
    types: list[Event] = []
    for wrong in (None, True, False, -1, [], {}):
        types.extend(base | {k: wrong} for k in base)
        types.extend(base | {"targets": [record(X) | {k: wrong}]} for k in FIELDS)
        types.extend(q(ALL | {k: wrong}) for k in ALL)
        types.extend((base | {"targets": [wrong]}, ask | {"keys": wrong}, ask | {"op": wrong}))
    yield Case("members/types", "L13,J1", "coerce bool, null, integer or container fields, including present null artifact",
               invalids(*types, base | {"targets": "[]"}, ask | {"keys": "{}"}))
    yield Case("members/retry", "L13", "overwrite, double-count or reserve a pair after rejection",
               stream(base, base, admit("a", 1, Y, art=B), q(ALL), q({ART: B}),
                      admit("a", 2, X, X), admit("a", 2, Y), q(ART_ONLY)))


def scalars() -> Iterator[Case]:
    base = admit("a", 1, X)
    good = "0" + "-_." * 42 + "z"
    yield Case("scalar/ident-good", "L13,ident", "narrow identifier alphabet, length or endpoint rules",
               stream(admit(good, 1, (good, D, "M", "f")), admit("0", 1, ("0", D, "M", "f")),
                      q({SPEC: good}), q({SPEC: "0"})))
    ids = ["", "x" * 129, "-", "-x", "x_", ".x", "x.", "X", "x/X", "x@x", "á", "x\n", "0\0a"]
    yield Case("scalar/ident-bad", "L13,ident", "admit malformed entry or target identifiers or accept them as keys",
               invalids(*(base | {"id": s} for s in ids), *(admit("a", 1, (s, D, "M", "f")) for s in ids),
                        *(q({SPEC: s}) for s in ids)))
    hashes = ["", A[1:], A + "0", A[1:] + "g", "A" * 64, C + "\n", "sha256:" + A, "１" * 64]
    yield Case("scalar/sha", "L13,sha256", "accept non-hex, uppercase, prefixed or wrong-width subjects or keys",
               invalids(*(admit("a", 1, X, art=s) for s in hashes), *(q({ART: s}) for s in hashes)))
    digests = [A, "sd1", "sd1::" + A, *[s + ":" + A for s in ("", "a" * 17, "S", "a_", "-", "ß")],
               *("sd1:" + h for h in hashes)]
    yield Case("scalar/digest", "L13,digest", "ignore digest tag bounds, separator, case or hash grammar",
               invalids(*(admit("a", 1, ("x", s, "M", "f")) for s in digests), *(q({DIG: s}) for s in digests)))
    long = "𐀀" * 256
    edge = ("x", D, long, "a" * 1024)
    name = ' \u0080\u0085\u2028\u2029\ufeff\uffff\U0010ffff /"\\ '
    yield Case("scalar/name-good", "L13,lean_name,J2", "restrict names to Lean syntax or exclude legal scalar values or 1024 bytes",
               stream(admit("a", 1, edge, ("x", D, name, " ")), q(ALL),
                      json.dumps(admit("a", 2, ("x", D, name, " "))).encode().replace(b"/", b"\\/"), q(ALL)))
    bad = ["", "a" * 1025, long + "b", *("M" + chr(n) + "f" for n in [*range(32), 127])]
    yield Case("scalar/name-bad", "L13,lean_name", "accept empty, over-byte-limit or control-containing names",
               invalids(*(admit("a", 1, ("x", D, s, "f")) for s in bad),
                        *(admit("a", 1, ("x", D, "M", s)) for s in bad)))
    lexemes = [b"0", b"-0", b"01", b"+1", b"-1", b"1.0", b"1e0", b"1E+1", b'"1"', b"true", b"NaN",
               b"Infinity", str(MAX + 1).encode(), str(-MAX - 1).encode(), b"9" * 5000]
    yield Case("scalar/revision", "L13,P00b,J2", "accept zero, out-of-range, float, coerced or non-JSON revisions",
               invalids(*(encode(base).replace(b'"revision":1', b'"revision":' + x) for x in lexemes)))


def targets() -> Iterator[Case]:
    ts: list[Target] = [("x", D, "M", f"f{i:03d}") for i in range(257)]
    yield Case("targets/size", "L13,P00d", "wrong 1..256 bounds or ignore the final target in coverage",
               stream(admit("a", 1), admit("a", 1, *ts), admit("a", 1, *ts[:256]),
                      admit("b", MAX, *ts[:255]), q(ALL), admit("c", 2, ts[255]), q(ALL)))
    sorted_ts = [("x", D, "M", "a"), ("x", D, "M", "aa"), ("x", D, "M", "é"),
                 ("x", D, "M", "\ue000"), ("x", D, "M", "𐀀"), ("x", D, "Ma", "a"),
                 ("x", E, "A", "a"), ("xa", D, "A", "a")]
    different = [("x", D, "M", "e\u0301"), ("x", D, "M", "é")]
    yield Case("targets/tuple", "L13,P00d", "sort JSON text, UTF-16, concatenated fields or normalized names instead of tuple bytes",
               stream(admit("a", 2, *sorted_ts), admit("b", 1, *different), q(ALL)))
    base = admit("a", 1, X)
    reversed_pairs = [base | {"targets": [record(b), record(a)]} for a, b in zip(sorted_ts[:-1], sorted_ts[1:], strict=True)]
    same = encode(admit("a", 1, X, X)).replace(b'"M"', b'"\\u004d"', 1)
    yield Case("targets/unsorted", "L13,P00d", "sort on admission, allow repeated decoded tuples or skip a tuple field",
               invalids(*reversed_pairs, same, admit("a", 1, X, X), admit("a", 1, *ts[:254], ts[254], ts[254])))


def lexical() -> Iterator[Case]:
    base = encode(admit("a", 1, X))
    yield Case("json/bytes", "L13,J2", "accept BOM, UTF-16, malformed UTF-8 or substitute a replacement scalar",
               invalids(b"\xef\xbb\xbf" + base, base.decode().encode("utf-16-le"),
                        *(base.replace(b'"M"', b'"' + raw + b'"') for raw in
                          (b"\xc0\x80", b"\xc1\x8d", b"\xe1\x80", b"\x80", b"\xed\xa0\x80", b"\xf4\x90\x80\x80", b"\xff"))))
    escapes = [b"\\uD800", b"\\udc00", b"\\ud800\\u0020", b"\\udc00\\ud800", b"\\u123", b"\\x41", b"\t", b"\0"]
    yield Case("json/escapes", "L13,J2", "admit bad escapes, raw controls or unpaired surrogates in a name",
               invalids(*(base.replace(b'"M"', b'"' + raw + b'"') for raw in escapes)))
    yield Case("json/text", "L13,J2", "ignore trailing data, non-JSON whitespace or malformed and nonobject lines",
               invalids(base + b"x", base + base, b"\v" + base, base + b"\f", base[:-1], base[:-1] + b",}",
                        b'"admit"', b"null", b"true", b"42", b"[]", b"{}", b"[" + base + b"]", b"#"))
    yield Case("json/bounds", "L13,J1,J3", "confuse nesting with brackets in strings, fail recovery at depth or string limits",
               stream(b"[" * 32 + b"]" * 32, b"[" * 33 + b"]" * 33, b'"' + b"x" * 65536 + b'"',
                      b'"' + b"x" * 65537 + b'"', admit("a", 1, ("x", D, "[" * 33, "f")), q(ALL)))


def cases() -> Iterator[Case]:
    for group in (framing, discovery, ranking, membership, scalars, targets, lexical, boundaries):
        yield from group()
