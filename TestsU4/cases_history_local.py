"""E-A84: history-node payload checks precede that node's first child, never earlier DFS work."""

from __future__ import annotations

from copy import deepcopy
from typing import Any

from TestsU4.cases_checkpoints import GRAPH, MISSING, PAYLOAD, VERSION, oracle_startup, put_wire, v00
from TestsU4.cases_codec import node_summary
from TestsU4.image import Image, audit_history_image
from TestsU4.issue_fixture import FixtureWorld
from TestsU4.oracle import (
    FOUNDER, HISTORY_WIDTH, INDEXES, MAX, canonical, configure, envelope, genesis, id128,
)
from TestsU4.transport import Case, Harness, equal

J = dict[str, Any]
SOURCE = "E-A84/P04d/P04e/P19/P20b"
AUTHORITY = {"name": "authority"}


def grouped_requests() -> Image:
    w = FixtureWorld()
    for batch in ((1,), (2,), (3, 4)):
        w.commit([w.request(f"history {i}") for i in batch])
    image = w.image
    _, g = image.selected()
    g["authority"] = image.history(AUTHORITY, w.effects)
    image.select(g)
    edges = image.record(g["authority"]["root"])["children"]
    equal([e["count"] for e in edges], [1, 1, 2], "M1 three sealed authority batches")
    equal(image.validate()["effects"], w.effects, "valid M1 basis")
    return image


def two_lookups() -> Image:
    # Two successful C03 commands from genesis: each writes an answer without requiring a prior admission.
    w = FixtureWorld()
    commands = []
    for i in range(2):
        keys = {"spec_id": f"entry{i}"}
        commands.append({"type": "lookup-miss", "context": w.context("lookup", canonical(keys)), "keys": keys,
                         "expected_catalog_revision": 0, "basis": {**w.state.basis(), "decision_operation": i}})
    answers, _ = w.oracle.batch(commands)
    equal([a.effect_tag for a in answers], ["lookup-miss-new"] * 2, "M2 two successful lookups")
    image = w.image
    effects = deepcopy(w.state.effects)
    for effect, answer in zip(effects, answers, strict=True):
        assert answer.row and answer.audit and answer.payload
        effect.update(request=image.put_record("request-record", answer.audit),
                      origin=image.put_record("row-origin", w.state.origins[FOUNDER, answer.row["id"]]),
                      row=image.put_record("row-revision", answer.row), answer=image.put_record("answer", answer.payload))
    g = genesis()
    g.update(number=1, previous=image.selected()[0]["generation"], last_operation=2, last_request=2,
             last_answer=2, last_change_seq=2, authority=image.history(AUTHORITY, effects))
    for name, key in (("requests", "request"), ("answers", "answer"), ("changes", "row")):
        g[name] = image.history({"name": name}, [e[key] for e in effects])
    g["views"] = {kind: {"covered_operation": 0, "tail_count": 2, "tail_bytes": sum(len(canonical(e)) for e in effects)}
                  for kind in INDEXES}
    image.select(g)
    equal(image.validate()["effects"], effects, "valid M2 basis")
    return image


def basis(rule: str) -> Image:
    if rule in ("a", "b"):
        return grouped_requests()
    if rule == "f":
        image, _ = audit_history_image(8)
        _, g = image.selected()
        g["authority"] = image.history(AUTHORITY, image.stream(g["authority"], AUTHORITY), leaf_items=2)
        image.select(g)
        return image
    image, _ = audit_history_image(HISTORY_WIDTH + 1)
    return image


def spoil(node: J, rule: str) -> None:
    edges = node["children"]
    if rule == "a":
        edges[-1]["blocks"] = 2
        node["blocks"] += 1
    elif rule == "b":
        edges[-1]["object"]["kind"] = "segment" if node["stream"]["name"] == "checkpoint" else "index-chunk"
    elif rule == "c":
        edges[0]["object"]["kind"] = "segment"
    elif rule == "d":
        # Still a valid number of blocks for this level, but the first child is not full.
        edges[0].update(last=127, count=127, blocks=127)
        edges[1].update(first=128, count=2, blocks=2)
    elif rule == "e":
        total = HISTORY_WIDTH ** 2 + 1
        node.update(last=total, count=total, blocks=total)
        edges[-1].update(last=total, count=total - HISTORY_WIDTH, blocks=total - HISTORY_WIDTH)
    else:
        equal(rule, "f")
        # Preserve every endpoint, contiguity and the parent's exact sum; neither outer edge changes.
        equal([edge["count"] for edge in edges], [2, 2, 2, 2])
        edges[1]["count"], edges[2]["count"] = 1, 3


def codec(h: Harness, rule: str) -> None:
    image = basis(rule)
    root = image.record(image.selected()[1]["authority"]["root"])
    streams: list[J] = [{"name": name} for name in ("authority", "requests", "answers", "changes")]
    streams.extend([{"name": "attempts", "caller_id": FOUNDER, "row": id128(1)},
                    {"name": "evidence", "entry": {"id": "entry", "revision": 1}},
                    *[{"name": "checkpoint", "index": index} for index in INDEXES]])
    for stream in streams:
        node = deepcopy(root)
        node["stream"] = stream
        if node["level"] == 0 and stream["name"] == "checkpoint":
            for edge in node["children"]:
                edge["object"]["kind"] = "index-chunk"
        v00(h, "history-node", canonical(envelope("history-node", node)), {"ok": node})
        spoil(node, rule)
        v00(h, "history-node", canonical(envelope("history-node", node)), {"error": PAYLOAD})
        if rule == "f":
            # Also apply the per-edge equation above the leaves, up to the last legal ordinal.
            upper = node_summary({**root, "stream": stream}, 1, 4 * HISTORY_WIDTH)
            shift = MAX - upper["last"]
            for part in [upper, *upper["children"]]:
                part["first"] += shift
                part["last"] += shift
            v00(h, "history-node", canonical(envelope("history-node", upper)), {"ok": upper})
            upper["children"][1]["count"] += 1
            upper["children"][2]["count"] -= 1
            v00(h, "history-node", canonical(envelope("history-node", upper)), {"error": PAYLOAD})


class Demands(Image):
    """Project the independent P04e walk onto first acquisition of each physical address."""

    def __init__(self, image: Image):
        super().__init__(files=image.files, special=image.special)
        self.paths: dict[str, None] = {}

    def read(self, ref: J) -> bytes:
        self.paths[self.path(ref)] = None
        return super().read(ref)


def startup(h: Harness, image: Image, expected: J | None, last: J | None = None) -> None:
    ordered = Demands(image)
    oracle_startup(ordered, expected, "head root summaries")
    # S04 exposes a component, not a full path. Demand unique leaf names even across namespaces.
    paths = set(ordered.paths) | {p for p in image.files if "/" in p}
    equal(len({p.split("/")[-1] for p in paths}), len(paths), "unambiguous S04 leaf names")
    if last is not None:
        equal(next(reversed(ordered.paths)), image.path(last), "decisive DFS acquisition")
    with h.session() as s:
        s.send(configure()).ok()
        image.import_into(s)
        reply = s.send({"op": "open"})
        events = s.send({"op": "observe"}).ok()["events"]
        names = [e["operands"]["name"] for e in events if e["kind"] == "call_before" and e["call"] == "read_file"
                 and e["operands"]["name"] not in ("LOCK", "CURRENT")]
        want = [p.split("/")[-1] for p in ordered.paths]
        s.measurements.update(requested=names, expected=want, startup_error=reply.header.get("error"))
        if expected is None:
            _, g = image.selected()
            fields = ("store_id", "last_operation", "last_request", "last_answer", "last_change_seq", "catalog_revision")
            equal(reply.ok(), {"generation": g["number"], **{k: g[k] for k in fields}}, "restored startup")
            s.send({"op": "close"}).ok()
        else:
            reply.err(**expected)
        equal(names, want, "ordinary DFS up to and including the decisive object, no further acquisition")


def local_failure(h: Harness, rule: str) -> None:
    image = basis(rule)
    _, g = image.selected()
    node = image.record(g["authority"]["root"])
    spoil(node, rule)
    # A capacity violation cannot be copied into a locally legal head. Head/root mismatch is a later graph check.
    ref = image.put_record("history-node", node)
    g["authority"]["root"] = ref
    if rule == "a":
        g["authority"]["blocks"] = node["blocks"]
    image.select(g)
    startup(h, image, PAYLOAD, ref)


def mixed(h: Harness, which: str, variant: str) -> None:
    image = grouped_requests() if which == "M1" else two_lookups()
    _, g = image.selected()
    if variant == "good":
        startup(h, image, None)
        return
    head = g["authority"]
    node = image.record(head["root"])
    first = node["children"][0]
    if which == "M1":
        segment = image.record(first["object"])
        first["object"] = put_wire(image, "segment", segment, version=2)
        expected = PAYLOAD if variant == "both" else VERSION
    else:
        answers = image.record(g["answers"]["root"])
        shared, = answers["children"]
        equal((len(node["children"]), first["count"], shared["count"]), (1, 2, 2), "two one-segment histories")
        first["object"] = shared["object"]
        if variant == "both":
            path = image.path(first["object"])
            del image.files[path]
            image.special[path.rsplit("/", 1)[0]] = {"kind": "directory"}  # only the file is absent
        expected = MISSING if variant == "both" else PAYLOAD
    if which == "M2" or variant == "both":
        spoil(node, "a")
    head.update(blocks=node["blocks"], root=image.put_record("history-node", node))
    image.select(g)
    startup(h, image, expected, head["root"] if expected == PAYLOAD else first["object"])


def unary_root(h: Harness) -> None:
    image, _ = audit_history_image(1)
    _, g = image.selected()
    head = g["authority"]
    leaf = image.record(head["root"])
    node = {**leaf, "level": 1, "children": [{**leaf["children"][0], "object": head["root"]}]}
    v00(h, "history-node", canonical(envelope("history-node", node)), {"ok": node})
    head["root"] = image.put_record("history-node", node)
    image.select(g)
    startup(h, image, GRAPH)


def cases() -> list[Case]:
    return [*[Case("P-E-A84-" + rule, "T1", SOURCE + "/V00", lambda h, r=rule: codec(h, r)) for rule in "abcdef"],
            *[Case("R-E-A84-" + rule, "T4", SOURCE + "/V15", lambda h, r=rule: local_failure(h, r)) for rule in "abcdef"],
            *[Case(f"R-E-A84-{which}-{variant}", "T4", SOURCE + "/V15", lambda h, m=which, v=variant: mixed(h, m, v))
              for which in ("M1", "M2") for variant in ("both", "restored", "good")],
            Case("R-E-A84-unary-root", "T4", SOURCE + "/V00/V15", unary_root)]
