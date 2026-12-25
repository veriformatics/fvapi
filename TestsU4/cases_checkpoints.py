"""E-A56 V00 locality, ordered startup reads and exact P23 occupancy."""

from __future__ import annotations

from collections.abc import Callable
from functools import cache
from random import Random
from typing import Any

from TestsU4.candidates import Candidates, Draft
from TestsU4.cases_codec import checkpoint_hosts
from TestsU4.diagnostic import export
from TestsU4.image import Image, Refusal, audit_history_image
from TestsU4.issue_fixture import FixtureWorld
from TestsU4.oracle import (
    FOUNDER, INDEXES, MAX, blob, canonical, codec_record, configure, empty_head,
    envelope, error, id128, record_ref, sample_payloads, target,
)
from TestsU4.transport import Case, Failure, Harness, check, equal

PAYLOAD = error("corrupt", stage="payload")
GRAPH = error("corrupt", stage="graph")
MISSING = error("corrupt", stage="node")
FUTURE = error("unsupported", declaration={"class": "feature", "value": "future-chunk"})
VERSION = error("unsupported", declaration={"class": "version", "value": 2})
SOURCE = "E-A56/P04/P19/P21–P23"


def chunk(index: str, items: list[dict[str, Any]]) -> dict[str, Any]:
    return {"caller_id": FOUNDER, "index": index, "items": items}


def v1_chunk(p: dict[str, Any], source: dict[str, Any] | None = None) -> dict[str, Any]:
    return {**p, "source": source if source is not None else {"operation": 0, "authority": empty_head()},
            "first": 1, "last": len(p["items"])}


def order_pairs() -> dict[str, dict[str, Any]]:
    entry = {"id": "order", "revision": 2}
    entry10 = {**entry, "revision": 10}
    row = {"caller_id": FOUNDER, "id": id128(1), "record": record_ref("row-revision")}
    keys = {"statement_digest": "sd1:" + "a" * 64}
    return {
        "entries": chunk("entries", [{"entry": e, "record": record_ref("entry-revision")} for e in (entry, entry10)]),
        "entry-heads": chunk("entry-heads", [{"entry": {**entry, "id": k}, "record": record_ref("entry-revision")} for k in ("a", "b")]),
        "open-miss": chunk("open-miss", [{**row, "keys": keys}, {**row, "keys": {**keys, "spec_id": "set"}}]),
    }


def duplicate_head_key(p: dict[str, Any]) -> dict[str, Any]:
    first = p["items"][0]
    distinct = {"entry": {**first["entry"], "revision": 10}, "record": record_ref("entry-revision", b"other revision")}
    return {**p, "items": [first, distinct]}


def v00(h: Harness, kind: str, data: bytes, expected: dict[str, Any]) -> None:
    ref = {"kind": kind, **blob(data)}
    equal(codec_record(data, kind, ref), expected, "independent exact-reference V00 outcome")
    equal(h.codec(["record", kind, "--ref", ref["sha256"], str(ref["bytes"])], data), expected, kind)


def probes() -> list[Case]:
    def probe(label: str, kind: str, p: dict[str, Any], defect: dict[str, Any] | None = None, **header: Any) -> Case:
        data = canonical(envelope(kind, p, **header))
        expected = {"ok": p} if defect is None else {"error": defect}
        return Case("P-E-A56-" + label, "T1", SOURCE + "/V00", lambda h: v00(h, kind, data, expected))

    sample = sample_payloads()["index-chunk"]
    legacy = v1_chunk(sample)
    pairs = order_pairs()
    heads = pairs["entry-heads"]
    leaf, _ = checkpoint_hosts(sample_payloads(), 1)
    edge = leaf["children"][0]
    return [
        *[probe(f"chunk-extra-{field}", "index-chunk", {**sample, field: legacy[field]}, PAYLOAD)
          for field in ("source", "first", "last")],
        probe("chunk-full-v1-shape", "index-chunk", legacy, PAYLOAD),
        probe("chunk-unsupported-version", "index-chunk", sample, VERSION, version=2),
        probe("chunk-unsupported-feature", "index-chunk", sample, FUTURE, requires=["future-chunk"]),
        *[probe(f"chunk-ascending-{index}", "index-chunk", p) for index, p in pairs.items()],
        probe("chunk-descending", "index-chunk", {**heads, "items": list(reversed(heads["items"]))}, PAYLOAD),
        probe("chunk-equal-key-distinct-items", "index-chunk", duplicate_head_key(heads), PAYLOAD),
        probe("chunk-unsupported-before-order", "index-chunk", duplicate_head_key(heads), FUTURE, requires=["future-chunk"]),
        probe("leaf-range-self-mismatch", "history-node", {**leaf, "count": 2, "children": [{**edge, "count": 2}]}, PAYLOAD),
        probe("leaf-blocks-not-one", "history-node", {**leaf, "blocks": 2, "children": [{**edge, "blocks": 2}]}, PAYLOAD),
        probe("leaf-non-chunk-ref", "history-node", {**leaf, "children": [{**edge, "object": record_ref("segment")}]}, PAYLOAD),
        probe("leaf-ordinal-at-max", "history-node", {**leaf, "first": MAX, "last": MAX,
              "children": [{**edge, "first": MAX, "last": MAX}]}),
        probe("leaf-ordinal-overflow", "history-node", {**leaf, "first": MAX, "last": MAX, "count": 2,
              "children": [{**edge, "first": MAX, "last": MAX, "count": 2}]}, PAYLOAD),
    ]


def generated_order(h: Harness) -> None:
    rng = Random(0xEA56)
    for index in INDEXES:
        for width in (2, 7, 31):
            ranks = sorted(rng.sample(range(1, 300), width))
            items = []
            for rank in ranks:
                k = f"k{rank:03d}"
                entry = {"id": "entry", "revision": rank}
                row = {"caller_id": FOUNDER, "id": id128(rank), "record": record_ref("row-revision")}
                item = {
                    "entries": {"entry": entry, "record": record_ref("entry-revision")},
                    "entry-heads": {"entry": {**entry, "id": k}, "record": record_ref("entry-revision")},
                    "spec": {"spec_id": k, "entry": entry},
                    "digest": {"statement_digest": f"sd1:{rank:064x}", "entry": entry},
                    "subject": {"artifact_sha256": f"{rank:064x}", "entry": entry},
                    "rows": row,
                    "open-miss": {**row, "keys": {"spec_id": k}},
                    "idempotency": {"caller_id": FOUNDER, "key": k, "origin": record_ref("row-origin"), "row": id128(rank)},
                }[index]
                items.append(item)
            p = chunk(index, items)
            v00(h, "index-chunk", canonical(envelope("index-chunk", p)), {"ok": p})
            cut = rng.randrange(width - 1)
            for changed in ([*items[:cut], items[cut + 1], items[cut], *items[cut + 2:]],
                            [*items[:cut + 1], items[cut], *items[cut + 1:]]):
                v00(h, "index-chunk", canonical(envelope("index-chunk", chunk(index, changed))), {"error": PAYLOAD})


def put_wire(image: Image, kind: str, p: dict[str, Any], **header: Any) -> dict[str, Any]:
    data = canonical(envelope(kind, p, **header))
    ref = {"kind": kind, **blob(data)}
    image.files[image.path(ref)] = data
    return ref


def authority(image: Image, g: dict[str, Any]) -> list[dict[str, Any]]:
    return image.stream(g["authority"], {"name": "authority"})


def select_checkpoint(image: Image, g: dict[str, Any], index: str, leaves: list[tuple[dict[str, Any], int]], *,
                      covered: int | None = None, source: dict[str, Any] | None = None) -> None:
    covered = g["last_operation"] if covered is None else covered
    if source is None:
        source = {"operation": covered, "authority": g["authority"]}
    head: dict[str, Any] = empty_head()
    if leaves:
        ordinal, edges = 1, []
        for ref, count in leaves:
            edges.append({"first": ordinal, "last": ordinal + count - 1, "count": count, "blocks": 1, "object": ref})
            ordinal += count
        node = {"caller_id": FOUNDER, "stream": {"name": "checkpoint", "index": index}, "level": 0,
                "first": 1, "last": ordinal - 1, "count": ordinal - 1, "blocks": len(edges), "children": edges}
        head = {"count": node["count"], "blocks": node["blocks"], "level": 0, "root": image.put_record("history-node", node)}
    ref = image.put_record("index-checkpoint", {"caller_id": FOUNDER, "index": index, "source": source, "chunks": head})
    tail = authority(image, g)[covered:]
    g["views"][index] = {"checkpoint": ref, "covered_operation": covered, "tail_count": len(tail),
                         "tail_bytes": sum(len(canonical(e)) for e in tail)}
    image.select(g)


@cache
def rows_basis() -> Image:
    w = FixtureWorld()
    w.commit([w.request("synthetic checkpoint request one"), w.request("synthetic checkpoint request two")])
    equal(len(w.image.validate()["projection"]["rows"]), 2, "two authoritative row bindings")
    return w.image


def rows_image(variant: str) -> tuple[Image, dict[str, Any] | None]:
    image = rows_basis().clone()
    _, g = image.selected()
    items = image.fold(authority(image, g))["rows"]
    p = chunk("rows", items)
    old = None
    if variant in {"two-short", "missing-item"}:
        parts = [[item] for item in items] if variant == "two-short" else [items[:1]]
        leaves = [(image.put_record("index-chunk", chunk("rows", part)), len(part)) for part in parts]
    else:
        if variant == "foreign-chunk":
            p["caller_id"] = "foreign"
        elif variant == "substituted-item-ref":
            p["items"][0]["record"] = items[1]["record"]
        elif variant in {"local-before-missing-item", "missing-item-after-local", "unsupported-before-local",
                         "earlier-missing-before-order", "earlier-unsupported-before-order"}:
            p["items"][1]["record"] = record_ref("row-revision", b"missing later checkpoint-only ref")
            if variant != "missing-item-after-local":
                p["items"].reverse()
        elif variant == "singleton-short":
            # A single leaf is short even when it holds the complete two-item projection.
            check(len(items) < 512, "singleton short leaf")
        ref = put_wire(image, "index-chunk", p, **({"requires": ["future-chunk"]} if variant == "unsupported-before-local" else {}))
        if variant in {"legacy-selected", "legacy-unselected"}:
            old = image.put_record("index-chunk", v1_chunk(p, {"operation": g["last_operation"], "authority": g["authority"]}))
            if variant == "legacy-selected":
                ref = old
        leaves = [(ref, len(items) + int(variant == "declared-count"))]
    select_checkpoint(image, g, "rows", leaves)
    if variant == "earlier-missing-before-order":
        del image.files[image.path(g["authority"]["root"])]
    elif variant == "earlier-unsupported-before-order":
        old_root = g["authority"]["root"]
        g["authority"]["root"] = put_wire(image, "history-node", image.record(old_root), version=2)
        image.select(g)
    return image, old


def prefix_image(variant: str) -> Image:
    image, _ = audit_history_image(2)
    _, g = image.selected()
    effects = authority(image, g)
    covered = 1
    source = effects[:covered]
    if variant == "source-op":
        source = effects
    elif variant == "source-authority":
        source = [{**effects[1], "operation": 1}]
    prefix = {"operation": len(source), "authority": image.history({"name": "authority"}, source)}
    select_checkpoint(image, g, "rows", [], covered=covered, source=prefix)
    if variant == "tail-bytes":
        g["views"]["rows"]["tail_bytes"] -= 1
        image.select(g)
    return image


def wide_draft(w: FixtureWorld, facts: Candidates, group: str) -> Draft:
    claims = [target(f"{group}{i:03d}", i + 1) for i in range(256)]
    draft = facts.draft(group, checker=False, targets=claims[:1])
    sample = w.image.record(draft.evidence[0])
    # By P15 the paired byte exports are opaque, not evidence of distinct successful replays.
    evidence = [w.stage_record("evidence", {**sample, "target": claim}) for claim in claims]
    receipt = w.image.record(draft.receipt)
    receipt["evidence"] = facts.head({"name": "evidence", "entry": receipt["entry"]}, evidence)
    receipt["binding"]["targets"] = claims
    receipt_ref = w.stage_record("admission-receipt", receipt)
    p = {**draft.entry, "targets": claims, "admission": receipt_ref}
    return Draft(p, w.stage_record("entry-revision", p), receipt_ref, evidence)


@cache
def wide_bases() -> tuple[Image, Image]:
    w = FixtureWorld()
    facts = Candidates(w)
    facts.provision()
    left = facts.draft("left", checker=False, targets=[target("a001")])
    w.commit([facts.admit(draft) for draft in (left, wide_draft(w, facts, "b"), wide_draft(w, facts, "c"))])
    before = w.image.clone()
    added = facts.draft("added", checker=False, targets=[target("a002")])
    w.commit([facts.admit(added)])
    equal((w.state.catalog, w.state.operation), (4, 6), "four complete entry admissions after two committed provisions")
    return before, w.image


def wide_image(basis: Image, variant: str) -> tuple[Image, dict[str, Any]]:
    image = basis.clone()
    _, g = image.selected()
    items = image.fold(authority(image, g))["spec"]
    short, full = items[:-512], items[-512:]
    equal((len(short), len(full)), (g["catalog_revision"] - 2, 512), "one or two early keys followed by the same 512 postings")
    right = image.put_record("index-chunk", chunk("spec", full))
    if variant == "cross-duplicate":
        short = [*short, full[0]]
    left = image.put_record("index-chunk", chunk("spec", short))
    leaves = [(left, len(short)), (right, len(full))]
    if variant == "cross-order":
        leaves.reverse()
    select_checkpoint(image, g, "spec", leaves)
    return image, right


def index_mismatch_image() -> Image:
    image = wide_bases()[0].clone()
    _, g = image.selected()
    items = image.fold(authority(image, g))["entries"]
    ref = image.put_record("index-chunk", chunk("entry-heads", items))
    select_checkpoint(image, g, "entries", [(ref, len(items))])
    return image


def oracle_startup(image: Image, expected: dict[str, Any] | None, reason: str) -> None:
    check(len(image.files) <= 1024, "V08 import fixture stays inside the immutable attachment cap")
    if expected is None:
        image.validate()
    elif expected == GRAPH:
        # All exact bytes, local schemas and CURRENT number must be good before the graph defect.
        image.closure()
        try:
            image.validate()
        except Failure as exc:
            check(reason in str(exc), f"isolated graph defect {reason}: {exc}")
        else:
            raise Failure(f"oracle accepted {reason}")
    else:
        try:
            image.closure()
        except Refusal as exc:
            equal(exc.outcome, expected, "ordered independent startup refusal")
        else:
            raise Failure("oracle accepted a raw startup defect")


def startup(h: Harness, image: Image, expected: dict[str, Any] | None, reason: str = "",
            unselected: dict[str, Any] | None = None) -> None:
    oracle_startup(image, expected, reason)
    with h.session() as s:
        s.send(configure()).ok()
        image.import_into(s)
        reply = s.send({"op": "open"})
        if expected is not None:
            reply.err(expected["tag"], **{k: v for k, v in expected.items() if k != "tag"})
        else:
            _, g = image.selected()
            fields = ("store_id", "last_operation", "last_request", "last_answer", "last_change_seq", "catalog_revision")
            equal(reply.ok(), {"generation": g["number"], **{k: g[k] for k in fields}}, "exact adopted snapshot")
            selected, _ = export(s)
            equal(selected.closure(), image.closure(), "startup adopts the actual exact selected graph")
            equal(selected.files["CURRENT"], image.files["CURRENT"], "startup preserves exact CURRENT")
            if unselected is not None:
                path = image.path(unselected)
                check(path not in selected.files, "legacy orphan excluded from selected export")
                pin = id128(880056)
                s.send({"op": "pin", "pin": pin}).ok()
                s.send({"op": "read-object", "pin": pin, "reference": unselected}).err("caller_reference")
                s.send({"op": "release", "pin": pin}).ok()
                all_bytes, _ = export(s, include_unselected=True)
                equal(all_bytes.files, image.files, "startup preserves all original bytes incl. the unselected v1 chunk")
            s.send({"op": "close"}).ok()
    if expected == GRAPH:
        _, g = image.selected()
        for view in g["views"].values():
            if "checkpoint" not in view:
                continue
            ref = view["checkpoint"]
            cp = image.record(ref)
            refs = [ref]
            if cp["chunks"]["count"]:
                refs.extend([cp["chunks"]["root"], *image._checkpoint_leaves(cp["chunks"])])
            for ref in refs:
                v00(h, ref["kind"], image.read(ref), {"ok": image.record(ref)})


def reused_ordinals(h: Harness) -> None:
    pair = [wide_image(image, "valid") for image in wide_bases()]
    (before, old_ref), (after, new_ref) = pair
    equal(old_ref, new_ref, "same immutable typed chunk address at different positions and sources")
    equal(before.read(old_ref), after.read(new_ref), "reused bytes are exact")
    for leading, (image, _) in enumerate(pair, 1):
        _, g = image.selected()
        cp = image.record(g["views"]["spec"]["checkpoint"])
        root = image.record(cp["chunks"]["root"])
        equal([e["count"] for e in root["children"]], [leading, 512], "one nonfinal short leaf")
        equal(root["children"][1]["first"], leading + 1, "changed ordinal is in the edge, not the chunk")
        startup(h, image, None)


ROW_VARIANTS = (
    ("singleton-short", None, ""), ("two-short", GRAPH, "checkpoint occupancy"),
    ("declared-count", GRAPH, "leaf summary counts"), ("foreign-chunk", GRAPH, "checkpoint chunk founder"),
    ("substituted-item-ref", GRAPH, "checkpoint complete exact declarative fold"),
    ("missing-item", GRAPH, "checkpoint complete exact declarative fold"),
    ("legacy-selected", PAYLOAD, ""), ("legacy-unselected", None, ""),
    ("local-before-missing-item", PAYLOAD, ""), ("missing-item-after-local", MISSING, ""),
    ("unsupported-before-local", FUTURE, ""), ("earlier-missing-before-order", MISSING, ""),
    ("earlier-unsupported-before-order", VERSION, ""),
)
PREFIX_VARIANTS = (("empty-nonzero-source", None, ""), ("source-op", GRAPH, "checkpoint prefix operation"),
                   ("source-authority", GRAPH, "independent authority prefix"), ("tail-bytes", GRAPH, "tail bytes"))


def startup_cases() -> list[tuple[str, Callable[[], Image], dict[str, Any] | None, str]]:
    return [
        *[(label, lambda label=label: prefix_image(label), defect, reason) for label, defect, reason in PREFIX_VARIANTS],
        *[(label, lambda label=label: wide_image(wide_bases()[0], label)[0], GRAPH, "checkpoint complete exact declarative fold")
          for label in ("cross-order", "cross-duplicate")],
        ("chunk-index-mismatch", index_mismatch_image, GRAPH, "leaf/block stream identity"),
    ]


def startup_rows(h: Harness, label: str, defect: dict[str, Any] | None, reason: str) -> None:
    image, old = rows_image(label)
    startup(h, image, defect, reason, old if label == "legacy-unselected" else None)


def cases() -> list[Case]:
    return [*probes(), Case("P-E-A56-generated-P22-order-seed-ea56-8x3", "T1", SOURCE + "/V00", generated_order),
            *[Case("R-E-A56-" + label, "T4", SOURCE + "/V03", lambda h, l=label, d=defect, r=reason: startup_rows(h, l, d, r))
              for label, defect, reason in ROW_VARIANTS],
            *[Case("R-E-A56-" + label, "T4", SOURCE + "/V03", lambda h, f=fixture, d=defect, r=reason: startup(h, f(), d, r))
              for label, fixture, defect, reason in startup_cases()],
            Case("R-E-A56-reused-chunk-changed-ordinal-and-source", "T4", SOURCE + "/V03", reused_ordinals)]


def oracle_controls() -> None:
    for label, expected, reason in ROW_VARIANTS:
        oracle_startup(rows_image(label)[0], expected, reason)
    for _, fixture, expected, reason in startup_cases():
        oracle_startup(fixture(), expected, reason)
    for basis in wide_bases():
        oracle_startup(wide_image(basis, "valid")[0], None, "")
