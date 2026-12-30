"""Independent selected-byte/authority/checkpoint reader + synthetic import images."""

from __future__ import annotations

import copy
from dataclasses import dataclass, field
from typing import Any

from TestsU4.oracle import (
    FOUNDER,
    HISTORY_WIDTH,
    INDEXES,
    STREAM,
    accepts,
    blob,
    canonical,
    codec_current,
    codec_record,
    current,
    decode_canonical,
    empty_head,
    envelope,
    genesis,
    head_valid,
    id128,
    index_key,
    ordered,
    rec,
    sha,
)
from TestsU4.transport import Failure, Reply, Session, check, equal


class Refusal(Failure):
    def __init__(self, outcome: dict[str, Any]):
        self.outcome = outcome
        super().__init__(repr(outcome))


@dataclass
class Image:
    files: dict[str, bytes] = field(default_factory=dict)
    special: dict[str, dict[str, Any]] = field(default_factory=dict)
    acknowledgments: list[dict[str, Any]] = field(default_factory=list)

    def clone(self) -> Image:
        return copy.deepcopy(self)

    def path(self, ref: dict[str, Any]) -> str:
        space = "records" if "kind" in ref else "blobs"
        digest = ref["sha256"]
        return f"{space}/{digest[:2]}/{digest[2:]}"

    def put_blob(self, data: bytes) -> dict[str, Any]:
        ref = blob(data)
        self.files[self.path(ref)] = data
        return ref

    def put_record(self, kind: str, p: dict[str, Any]) -> dict[str, Any]:
        data = canonical(envelope(kind, p))
        ref = {"kind": kind, **blob(data)}
        self.files[self.path(ref)] = data
        return ref

    def select(self, p: dict[str, Any]) -> dict[str, Any]:
        ref = self.put_record("generation", p)
        self.files["CURRENT"] = canonical(current(ref, p["number"]))
        self.files.setdefault("LOCK", b"")
        return ref

    def nodes(self) -> tuple[list[dict[str, Any]], list[tuple[str, bytes]]]:
        directories = {"records", "blobs", "tmp"}
        for path in self.files.keys() | self.special.keys():
            components = path.split("/")
            for count in range(1, len(components)):
                directories.add("/".join(components[:count]))
        nodes = [{"path": path, "kind": "directory"} for path in sorted(directories) if path not in self.special]
        attachments: list[tuple[str, bytes]] = []
        for i, (path, data) in enumerate(sorted(self.files.items()), 700001):
            ancestors = ["/".join(path.split("/")[:n]) for n in range(1, len(path.split("/")))]
            if path in self.special or any(parent in self.special and self.special[parent]["kind"] != "directory" for parent in ancestors):
                continue
            ident = id128(i)
            nodes.append({"path": path, "kind": "regular", "data": ident})
            attachments.append((ident, data))
        nodes.extend({"path": path, **node} for path, node in sorted(self.special.items()))
        return sorted(nodes, key=lambda n: n["path"].encode()), attachments

    def import_into(self, session: Session) -> None:
        nodes, bodies = self.nodes()
        equal(session.send({"op": "import", "nodes": nodes, "acknowledgments": self.acknowledgments}, bodies).ok(),
              {"nodes": len(nodes)}, "fixture import node count")

    @classmethod
    def from_export(cls, reply: Reply) -> Image:
        result = reply.ok()
        equal(set(result), {"fixture", "snapshot"}, "export result fields")
        fixture = result["fixture"]
        equal(set(fixture), {"nodes", "acknowledgments"}, "export fixture fields")
        image = cls(acknowledgments=copy.deepcopy(fixture["acknowledgments"]))
        used: set[str] = set()
        paths: set[str] = set()
        for node in fixture["nodes"]:
            path = node["path"]
            check(path not in paths, "export duplicate paths")
            paths.add(path)
            if node["kind"] == "regular":
                equal(set(node), {"path", "kind", "data"}, "regular fixture node fields")
                check(node["data"] in reply.bodies, "export attachment exists")
                image.files[path] = reply.bodies[node["data"]]
                used.add(node["data"])
            else:
                image.special[path] = {key: value for key, value in node.items() if key != "path"}
        equal(used, set(reply.bodies), "every export attachment referenced")
        return image

    def read(self, ref: dict[str, Any]) -> bytes:
        kind = ref.get("kind")
        valid_reference = accepts(rec(kind), ref) if kind is not None else set(ref) == {"sha256", "bytes"}
        if not valid_reference:
            raise Refusal({"tag": "corrupt", "stage": "reference"})
        path = self.path(ref)
        for prefix in (path.split("/")[0], "/".join(path.split("/")[:2])):
            if prefix in self.special and self.special[prefix]["kind"] != "directory":
                raise Refusal({"tag": "corrupt", "stage": "node"})
        if path in self.special or path not in self.files:
            raise Refusal({"tag": "corrupt", "stage": "node"})
        data = self.files[path]
        if len(data) != ref["bytes"]:
            raise Refusal({"tag": "corrupt", "stage": "length"})
        if sha(data) != ref["sha256"]:
            raise Refusal({"tag": "corrupt", "stage": "digest"})
        return data

    def record(self, ref: dict[str, Any]) -> dict[str, Any]:
        data = self.read(ref)
        outcome = codec_record(data, ref["kind"], ref)
        if "error" in outcome:
            raise Refusal(outcome["error"])
        return outcome["ok"]

    def selected(self) -> tuple[dict[str, Any], dict[str, Any]]:
        if "CURRENT" not in self.files or "CURRENT" in self.special:
            raise Refusal({"tag": "corrupt", "stage": "current"})
        result = codec_current(self.files["CURRENT"])
        if "error" in result:
            raise Refusal(result["error"])
        control = result["ok"]
        generation = self.record(control["generation"])
        return control, generation

    def closure(self) -> dict[tuple[str, str], bytes]:
        control, generation = self.selected()
        seen: dict[tuple[str, str], bytes] = {}
        gray: set[tuple[str, str]] = set()

        def visit(ref: dict[str, Any]) -> None:
            key = ("record" if "kind" in ref else "blob", ref["sha256"])
            data = self.read(ref)  # Each typed edge checks length/kind even on cache hits.
            payload = None
            if "kind" in ref:
                outcome = codec_record(data, ref["kind"], ref)
                if "error" in outcome:
                    raise Refusal(outcome["error"])
                payload = outcome["ok"]
            if key in gray:
                raise Refusal({"tag": "corrupt", "stage": "graph"})
            if key in seen:
                return
            gray.add(key)
            if payload is not None:
                walk(payload, provenance_kind=ref["kind"])
            gray.remove(key)
            seen[key] = data

        def walk(value: Any, *, provenance_kind: str | None = None) -> None:
            if isinstance(value, dict):
                if set(value) in ({"bytes", "sha256"}, {"bytes", "sha256", "kind"}):
                    visit(value)
                else:
                    for key in sorted(value, key=lambda k: k.encode()):
                        if provenance_kind == "generation" and key == "previous":
                            continue
                        walk(value[key])
            elif isinstance(value, list):
                for child in value:
                    walk(child)
        visit(control["generation"])
        if generation["number"] != control["number"]:
            raise Refusal({"tag": "corrupt", "stage": "current"})
        return seen

    def stream(self, head: dict[str, Any], stream: dict[str, Any]) -> list[Any]:
        check(accepts(STREAM, stream), "E-A29 stream domain applies to empty and nonempty heads")
        check(head_valid(head), "P20 head relation")
        if head["count"] == 0:
            return []
        root = self.record(head["root"])
        equal((root["level"], root["count"], root["blocks"]), (head["level"], head["count"], head["blocks"]), "head root summaries")
        check(root["level"] == 0 or len(root["children"]) >= 2, "minimal-height root")
        equal(root["first"], 1, "stream starts ordinal 1")
        checkpoint = stream["name"] == "checkpoint"
        founder = self.selected()[1]["caller_id"] if checkpoint else None
        next_ordinal = 1

        def node(p: dict[str, Any], level: int, *, rightmost: bool) -> list[Any]:
            nonlocal next_ordinal
            equal(p["stream"], stream, "history stream identity")
            equal(p["level"], level, "history child level")
            if checkpoint:
                equal(p["caller_id"], founder, "checkpoint directory founder")
            if not rightmost:
                equal(p["blocks"], HISTORY_WIDTH ** (level + 1), "non-rightmost subtree full")
                equal(len(p["children"]), HISTORY_WIDTH, "non-rightmost node fanout full")
            results: list[Any] = []
            for i, edge in enumerate(p["children"]):
                child = self.record(edge["object"])
                equal(child["stream"] if level > 0 or not checkpoint else {"name": "checkpoint", "index": child["index"]},
                      stream, "leaf/block stream identity")
                if level or not checkpoint:
                    equal((edge["first"], edge["last"]), (child["first"], child["last"]), "exact child endpoints")
                if level:
                    equal((edge["count"], edge["blocks"]), (child["count"], child["blocks"]), "exact child node summaries")
                    results.extend(node(child, level - 1, rightmost=rightmost and i == len(p["children"]) - 1))
                else:
                    count = len(child["items"])
                    equal((edge["count"], edge["blocks"]), (count, 1), "leaf summary counts descriptors, not items")
                    if checkpoint:
                        equal(child["caller_id"], founder, "checkpoint chunk founder")
                        equal((edge["first"], edge["last"]), (next_ordinal, next_ordinal + count - 1), "checkpoint actual chunk ordinals")
                        next_ordinal += count
                    results.extend(child["items"])
            equal(len(results), p["count"], "node item count")
            return results
        items = node(root, head["level"], rightmost=True)
        equal(len(items), head["count"], "stream total")
        return items

    def fold(self, effects: list[dict[str, Any]]) -> dict[str, list[dict[str, Any]]]:
        entries: dict[tuple[str, int], tuple[dict[str, Any], dict[str, Any]]] = {}
        rows: dict[tuple[str, str], tuple[dict[str, Any], dict[str, Any]]] = {}
        bindings: dict[tuple[str, str], dict[str, Any]] = {}
        open_misses: dict[tuple[str, bytes], str] = {}
        audits: dict[str, tuple[dict[str, Any], dict[str, Any]]] = {}
        answers: dict[str, tuple[dict[str, Any], dict[str, Any]]] = {}
        for effect in effects:
            caller = effect["caller_id"]
            for member in ("request", "origin", "row", "answer", "entry", "receipt", "descriptor"):
                if member in effect:
                    payload = self.record(effect[member])
                    equal(payload["caller_id"], caller, "authority primary caller")
            if "request" in effect:
                req_ref = effect["request"]
                audits[req_ref["sha256"]] = self.record(req_ref), req_ref
            if "answer" in effect:
                ans_ref = effect["answer"]
                answers[ans_ref["sha256"]] = self.record(ans_ref), ans_ref
            if effect["command"] in ("lookup-hit", "check-answer", "issue-reference"):
                receipt = self.record(effect["receipt"])
                entry_key = (receipt["entry"]["id"], receipt["entry"]["revision"])
                if entry_key not in entries:
                    raise Refusal({"tag": "corrupt", "stage": "graph"})
                entry_p = entries[entry_key][0]
                if receipt["terms"] != entry_p["terms"]:
                    raise Refusal({"tag": "corrupt", "stage": "graph"})
                # E-A87 (AnswerRooted): an event holding a 2-offer nameless receipt must name an answer.
                if len(receipt["offered"]) == 2 and "answer" not in receipt and "answer" not in effect:
                    raise Refusal({"tag": "corrupt", "stage": "graph"})
                if effect["command"] == "issue-reference":
                    # E-A87 (CertificateNamed): C07 with two offers must name its answer.
                    if len(receipt["offered"]) == 2 and "answer" not in receipt:
                        raise Refusal({"tag": "corrupt", "stage": "graph"})
                    req_pair = audits.get(receipt["request"]["sha256"])
                    if req_pair is None or req_pair[1] != receipt["request"]:
                        raise Refusal({"tag": "corrupt", "stage": "graph"})
                    if any(receipt[k] != req_pair[0][k] for k in ("caller_id", "principal", "credential_id", "scope", "policy")):
                        raise Refusal({"tag": "corrupt", "stage": "graph"})
                    if "answer" in receipt:
                        ans_pair = answers.get(receipt["answer"]["sha256"])
                        if ans_pair is None or ans_pair[1] != receipt["answer"]:
                            raise Refusal({"tag": "corrupt", "stage": "graph"})
                        ans_p = ans_pair[0]
                        res = ans_p["result"]
                        expected_offers = ([entry_p["archive"], res["verification"]["certificate"]]
                                           if res["operation"] == "check" and res["verification"]["status"] == "kernel_certificate"
                                           else [entry_p["archive"]])
                        if (ans_p["caller_id"] != receipt["caller_id"]
                                or ans_p["request"] != receipt["request"]
                                or res.get("entry") != receipt["entry"]
                                or receipt["offered"] != expected_offers):
                            raise Refusal({"tag": "corrupt", "stage": "graph"})
                    elif receipt["offered"] != [entry_p["archive"]]:
                        raise Refusal({"tag": "corrupt", "stage": "graph"})
                else:
                    req_p = self.record(effect["request"])
                    ans_ref = effect["answer"]
                    ans_p = self.record(ans_ref)
                    res = ans_p["result"]
                    expected_offers = ([entry_p["archive"], res["verification"]["certificate"]]
                                       if res["operation"] == "check" and res["verification"]["status"] == "kernel_certificate"
                                       else [entry_p["archive"]])
                    if (receipt["request"] != effect["request"]
                            or ans_p["request"] != effect["request"]
                            or any(receipt[k] != req_p[k] for k in ("caller_id", "principal", "credential_id", "scope", "policy"))
                            or res.get("entry") != receipt["entry"]
                            or receipt["offered"] != expected_offers
                            or ("answer" in receipt and receipt["answer"] != ans_ref)):
                        raise Refusal({"tag": "corrupt", "stage": "graph"})
            if "entry" in effect:
                p = self.record(effect["entry"])
                identity = p["id"], p["revision"]
                previous = max((revision for entry_id, revision in entries if entry_id == p["id"]), default=0)
                equal(p["revision"], previous + 1, "entry revisions contiguous")
                check(identity not in entries, "entry revision unique")
                entries[identity] = p, effect["entry"]
            if "row" in effect:
                p = self.record(effect["row"])
                identity = p["caller_id"], p["id"]
                old = rows.get(identity)
                equal(p["revision"], old[0]["revision"] + 1 if old else 1, "row revisions contiguous")
                origin = self.record(p["origin"])
                equal((origin["caller_id"], origin["id"]), identity, "row/origin identity")
                if old:
                    equal(p["origin"], old[0]["origin"], "origin immutable")
                if origin["origin"] == "request":
                    equal(p["count"], 1, "request count stays one")
                    check("resolved" not in p, "request statement immutable")
                else:
                    binding = caller, canonical(origin["keys"])
                    if old and old[0]["state"] in ("queued", "being_proved"):
                        equal(open_misses.pop(binding, None), p["id"], "prior prefix owns the exact caller/complete-key binding")
                    if p["state"] in ("queued", "being_proved"):
                        # E-A39: a later close cannot repair an earlier conflicting prefix.
                        if binding in open_misses:
                            raise Refusal({"tag": "corrupt", "stage": "graph"})
                        open_misses[binding] = p["id"]
                rows[identity] = p, effect["row"]
            if effect["command"] == "request-created":
                origin = self.record(effect["origin"])
                if "idempotency_key" in origin:
                    key = caller, origin["idempotency_key"]
                    check(key not in bindings, "idempotency never rebound")
                    bindings[key] = {"caller_id": caller, "key": key[1], "origin": effect["origin"], "row": origin["id"]}
        projection: dict[str, list[dict[str, Any]]] = {index: [] for index in INDEXES}
        heads: dict[str, tuple[int, dict[str, Any]]] = {}
        for (entry_id, revision), (p, ref) in entries.items():
            item = {"entry": {"id": entry_id, "revision": revision}, "record": ref}
            projection["entries"].append(item)
            if revision > heads.get(entry_id, (0, {}))[0]:
                heads[entry_id] = revision, item
            for spec_id in {t["spec_id"] for t in p["targets"]}:
                projection["spec"].append({"spec_id": spec_id, "entry": item["entry"]})
            for digest in {t["statement_digest"] for t in p["targets"]}:
                projection["digest"].append({"statement_digest": digest, "entry": item["entry"]})
            if "artifact_sha256" in p["subject"]:
                projection["subject"].append({"artifact_sha256": p["subject"]["artifact_sha256"], "entry": item["entry"]})
        projection["entry-heads"] = [item for _, item in heads.values()]
        for (caller, row_id), (p, ref) in rows.items():
            projection["rows"].append({"caller_id": caller, "id": row_id, "record": ref})
            origin = self.record(p["origin"])
            if origin["origin"] == "miss" and p["state"] in ("queued", "being_proved"):
                projection["open-miss"].append({"caller_id": caller, "keys": origin["keys"], "id": row_id, "record": ref})
        projection["idempotency"] = list(bindings.values())
        for index, items in projection.items():
            items.sort(key=lambda item, index=index: index_key(index, item))
            check(ordered([index_key(index, item) for item in items]), "projection keys unique")
        return projection

    def validate(self) -> dict[str, Any]:
        if "LOCK" not in self.files or "LOCK" in self.special:
            raise Refusal({"tag": "corrupt", "stage": "node"})
        selected_bytes = self.closure()
        from TestsU4.candidates import assert_identities
        for (namespace, _), data in selected_bytes.items():
            if namespace == "record":
                record = decode_canonical(data)
                if record["kind"] == "verification-profile":
                    assert_identities(self, {"kind": "verification-profile", "bytes": len(data), "sha256": sha(data)})
        control, g = self.selected()
        effects = self.stream(g["authority"], {"name": "authority"})
        equal([e["operation"] for e in effects], list(range(1, g["last_operation"] + 1)), "authority exact operation sequence")
        generations = list(dict.fromkeys(e["generation"] for e in effects))
        equal(generations, list(range(1, g["number"] + 1)), "nonempty generation groups contiguous")
        equal([e["generation"] for e in effects], sorted(e["generation"] for e in effects), "generation groups not interleaved")
        for stream_field, member, counter in (("requests", "request", "last_request"), ("answers", "answer", "last_answer"), ("changes", "row", "last_change_seq")):
            retained = self.stream(g[stream_field], {"name": stream_field})
            equal(retained, [e[member] for e in effects if member in e], "authority/history exact projection")
            equal(len(retained), g[counter], "history counter agreement")
        equal(g["catalog_revision"], sum("entry" in e for e in effects), "catalog count = publications")
        changes = self.stream(g["changes"], {"name": "changes"})
        equal([self.record(r)["seq"] for r in changes], list(range(1, len(changes) + 1)), "change seq contiguous")
        for effect in effects:
            if effect["command"] == "admit":
                challenge = self.record(effect["receipt"])["challenge"]
                check(any(prior["command"] == "provision" and prior["descriptor"] == challenge
                          and prior["generation"] < effect["generation"] for prior in effects[:effect["operation"] - 1]),
                      "admission challenge has an earlier committed C09 provenance effect")
        projection = self.fold(effects)
        for index, view in g["views"].items():
            covered = view["covered_operation"]
            tail = effects[covered:]
            equal(view["tail_count"], len(tail), "exact checkpoint suffix count")
            equal(view["tail_bytes"], sum(len(canonical(e)) for e in tail), "tail bytes = effect bytes, no separators")
            if "checkpoint" in view:
                checkpoint = self.record(view["checkpoint"])
                equal(checkpoint["caller_id"], g["caller_id"], "checkpoint founder")
                equal(checkpoint["index"], index, "checkpoint index identity")
                equal(checkpoint["source"]["operation"], covered, "checkpoint prefix operation")
                source = self.stream(checkpoint["source"]["authority"], {"name": "authority"})
                equal(source, effects[:covered], "independent authority prefix, not row seq")
                chunks = self.stream(checkpoint["chunks"], {"name": "checkpoint", "index": index})
                lengths = [len(self.record(leaf)["items"]) for leaf in self._checkpoint_leaves(checkpoint["chunks"])]
                check(all(1 <= n <= 1024 for n in lengths) and sum(n < 512 for n in lengths) <= 1,
                      "checkpoint occupancy: at most one short chunk in the whole directory")
                equal(chunks, self.fold(source)[index], "checkpoint complete exact declarative fold")
            else:
                equal(covered, 0, "absent checkpoint source genesis")
        return {"control": control, "generation": g, "effects": effects, "projection": projection}

    def _checkpoint_leaves(self, head: dict[str, Any]) -> list[dict[str, Any]]:
        if head["count"] == 0:
            return []
        def visit(ref: dict[str, Any]) -> list[dict[str, Any]]:
            p = self.record(ref)
            if p["level"] == 0:
                return [e["object"] for e in p["children"]]
            return [leaf for e in p["children"] for leaf in visit(e["object"])]
        return visit(head["root"])

    def history(self, stream: dict[str, Any], items: list[Any], *, generation: int = 1,
                leaf_items: int = 1024) -> dict[str, Any]:
        if not items:
            return empty_head()
        edges: list[dict[str, Any]] = []
        offset = 0
        while offset < len(items):
            end = min(offset + leaf_items, len(items))
            segment_generation = items[offset]["generation"] if stream["name"] == "authority" else generation
            if stream["name"] == "authority":
                end = next((i for i in range(offset + 1, end) if items[i]["generation"] != segment_generation), end)
            block = items[offset:end]
            p = {"caller_id": FOUNDER, "stream": stream, "generation": segment_generation,
                 "first": offset + 1, "last": end, "count": len(block), "items": block}
            ref = self.put_record("segment", p)
            edges.append({"first": p["first"], "last": p["last"], "count": len(block), "blocks": 1, "object": ref})
            offset = end
        return self.directory(stream, edges)

    def directory(self, stream: dict[str, Any], edges: list[dict[str, Any]]) -> dict[str, Any]:
        """P19 bottom-up packing of segment or chunk descriptors, not their items."""
        if not edges:
            return empty_head()
        level = 0
        while True:
            nodes: list[dict[str, Any]] = []
            for offset in range(0, len(edges), HISTORY_WIDTH):
                group = edges[offset:offset + HISTORY_WIDTH]
                p = {"caller_id": FOUNDER, "stream": stream, "level": level, "first": group[0]["first"],
                     "last": group[-1]["last"], "count": sum(e["count"] for e in group),
                     "blocks": sum(e["blocks"] for e in group), "children": group}
                ref = self.put_record("history-node", p)
                nodes.append({"first": p["first"], "last": p["last"], "count": p["count"], "blocks": p["blocks"], "object": ref})
            if len(nodes) == 1:
                root = nodes[0]
                return {"count": root["count"], "blocks": root["blocks"], "level": level, "root": root["object"]}
            edges = nodes
            level += 1


def genesis_image() -> Image:
    image = Image()
    image.select(genesis())
    return image


def audit_history_image(count: int, *, one_per_segment: bool = True) -> tuple[Image, list[dict[str, Any]]]:
    """C08-only history; no row-index oracle depends on its own candidate bytes."""
    image = genesis_image()
    old = decode_canonical(image.files["CURRENT"])["generation"]
    capture = image.put_blob(canonical({"format": "fvapi.captures.v1", "version": 1, "captures": {"id": "missing"}}))
    query = image.put_blob(b"spec=spec&revision=1")
    body = image.put_blob(b"\x00\xff")
    scope = image.put_blob(b"scope")
    policy = image.put_blob(b"policy")
    content = image.put_record("request-content", {"caller_id": FOUNDER, "route": "check", "body_mode": "bytes",
                                                    "captures": capture, "query": query, "body": body})
    refs: list[dict[str, Any]] = []
    effects: list[dict[str, Any]] = []
    snapshots: list[dict[str, Any]] = []
    for i in range(1, count + 1):
        p = {"caller_id": FOUNDER, "principal": "principal", "credential_id": "credential", "scope": scope,
             "policy": policy, "route": "check", "received_ms": i, "status": 404, "outcome": "unknown_entry",
             "retention": "retained", "content": content}
        ref = image.put_record("request-record", p)
        refs.append(ref)
        snapshots.append({"record": ref, "payload": p})
        effects.append({"operation": i, "generation": 1, "command": "semantic-failure", "caller_id": FOUNDER, "request": ref})
    p = genesis()
    p.update(number=1, previous=old, last_operation=count, last_request=count,
             authority=image.history({"name": "authority"}, effects, leaf_items=1 if one_per_segment else 1024),
             requests=image.history({"name": "requests"}, refs, leaf_items=1 if one_per_segment else 1024))
    p["views"] = {index: {"covered_operation": 0, "tail_count": count,
                           "tail_bytes": sum(len(canonical(e)) for e in effects)} for index in INDEXES}
    image.select(p)
    return image, snapshots
