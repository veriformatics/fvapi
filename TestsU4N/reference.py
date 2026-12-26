"""Offline serial oracle: TestsU4 decisions → C12 effects → P18–P24 → exact CURRENT.

Bound here: ≤1,024 nonempty groups, ≤1,024 commands per group, one segment per
nonempty stream in a group. The evidence head of an admission is a caller source.
"""
from __future__ import annotations

from copy import deepcopy
from typing import Any

from TestsU4.image import Image
from TestsU4.model import Expected, SerialOracle, World, summary
from TestsU4.oracle import FOUNDER, INDEXES, blob, canonical, current, envelope, genesis, id128, reference
from TestsU4.transport import Session, check, equal
from TestsU4N.binding import J, tape


def snapshot(kind: str, payload: J) -> J:
    return {"record": reference(kind, payload), "payload": payload}


def outcome(exp: Expected) -> J:
    if exp.failure:
        return {"error": exp.failure}
    out = {"tag": exp.tag, **exp.extra}
    if exp.row:
        out["row"] = snapshot("row-revision", exp.row)
    if exp.tag == "replay":
        assert exp.payload
        out["row"] = snapshot("row-revision", exp.payload)
    if exp.tag == "answer":
        assert exp.payload
        out["answer"] = snapshot("answer", exp.payload)
    if exp.tag == "recorded_failure":
        assert exp.audit
        out["audit"] = reference("request-record", exp.audit)
    return {"result": out}


def source_bytes(kind: str, data: Any) -> bytes:
    return data if kind == "blob" else canonical(envelope(kind, data))


class Book(World):
    """A World staged entirely in memory, never passed a driver session."""
    def __init__(self, *, clock: int = 0, ids: list[J] | None = None):
        self.oracle = SerialOracle(ids=tape(1, 1024) if ids is None else ids)
        self.clock = clock
        self.scope = self.stage_blob(b"scope")
        self.policy = self.stage_blob(b"policy")
        self.image = Image()
        self.g = genesis(created_ms=clock)
        self.gref = self.image.select(self.g)
        self.authority: list[J] = []
        self.roots: list[bytes] = [self.selector()]
        self.summaries = [summary(self.state)]
        self.changes: list[J] = []
        self.audits: list[J] = []

    def stage_blob(self, data: bytes) -> J:
        ref = blob(data)
        self.oracle.objects["blob", ref["sha256"]] = data
        return ref

    def stage_record(self, kind: str, p: J) -> J:
        ref = reference(kind, p)
        self.oracle.objects[kind, ref["sha256"]] = deepcopy(p)
        return ref

    def descriptor(self, i: int, *, size: int = 0) -> J:
        b = self.stage_blob(i.to_bytes(4, "little") + b"\xff" * size)
        ref = self.stage_record("challenge", dict(caller_id=FOUNDER, format="challenge", version=1,
            challenge=b, expected_source=b, snapshot_sha256=b["sha256"],
            provenance="founder_provisioned", provisioned_ms=self.clock))
        return dict(type="provision", caller_id=FOUNDER, record=ref)

    def selected(self) -> dict[str, bytes]:
        return {self.image.path({"sha256": h, **({"kind": "record"} if space == "record" else {})}): data
                for (space, h), data in self.image.closure().items()}

    def selector(self) -> bytes:
        return canonical(current(self.gref, self.state.generation))

    def sources(self) -> list[J]:
        # Entire submitted graph, including any extra unreferenced sources: only
        # effect-reachable bytes may become members or inflate the resident set.
        return [dict(kind=k, hex=source_bytes(k, v).hex()) for (k, _), v in self.oracle.objects.items()]

    def stage_in(self, session: Session) -> None:
        for (kind, digest), value in self.oracle.objects.items():
            ref = session.stage(source_bytes(kind, value), None if kind == "blob" else kind)
            equal(ref["sha256"], digest, "fixture has the independent source address")

    def _append(self, name: str, items: list[J]) -> None:
        if not items:
            return
        head = self.g[name]
        old = self.image.record(head["root"])["children"] if head["count"] else []
        check(len(old) < 1024 and len(items) <= 1024, "oracle append bound")
        total = head["count"] + len(items)
        block = dict(first=head["count"] + 1, last=total, count=len(items))
        common = dict(caller_id=FOUNDER, stream={"name": name})
        ref = self.image.put_record("segment", dict(**common, **block, generation=self.state.generation, items=items))
        children = old + [dict(**block, blocks=1, object=ref)]
        root = self.image.put_record("history-node", dict(**common, level=0, first=1, last=total,
                                                 count=total, blocks=len(children), children=children))
        self.g[name] = dict(count=total, blocks=len(children), level=0, root=root)

    def _indexes(self, threshold: int) -> None:
        for index in INDEXES:
            old = self.g["views"][index]
            tail = self.authority[old["covered_operation"]:]
            if len(tail) <= threshold:
                old.update(tail_count=len(tail), tail_bytes=sum(len(canonical(e)) for e in tail))
                continue
            items = self.image.fold(self.authority)[index]
            check(len(items) <= 1024, "oracle one-chunk bound")
            head: J = dict(count=len(items), blocks=int(bool(items)))
            if items:
                ref = self.image.put_record("index-chunk", dict(caller_id=FOUNDER, index=index, items=items))
                edge = dict(first=1, last=len(items), **head)
                head.update(level=0, root=self.image.put_record("history-node", dict(caller_id=FOUNDER,
                    stream=dict(name="checkpoint", index=index), level=0, **edge, children=[dict(**edge, object=ref)])))
            cp = self.image.put_record("index-checkpoint", dict(caller_id=FOUNDER, index=index,
                source=dict(operation=self.state.operation, authority=self.g["authority"]), chunks=head))
            self.g["views"][index] = dict(checkpoint=cp, covered_operation=self.state.operation, tail_count=0, tail_bytes=0)

    def commit(self, commands: list[J], *, threshold: int = 1024) -> J:
        # Complete E-A80 omissions at the serial prestate, not at enqueue.
        before = self.state.operation
        results: list[J] = []
        effects: list[J] = []
        for submitted in commands:
            c = deepcopy(submitted)
            if c["type"] == "semantic-failure":
                c.setdefault("basis", self.state.basis(staged=self.state.operation > before))
            elif "basis" in c:
                c["basis"].setdefault("decision_operation", self.state.operation)
            saved = deepcopy(self.state)
            exp = self.oracle.decide(c, batch_generation=self.state.generation+1)
            results.append(outcome(exp))
            if exp.failure:
                self.oracle.state = saved
            if not exp.effect_tag:
                continue
            e = dict(self.state.effects[-1])
            if exp.audit:
                e["request"] = self.image.put_record("request-record", exp.audit)
                self.audits.append(snapshot("request-record", exp.audit))
            if exp.row:
                e["row"] = self.image.put_record("row-revision", exp.row)
                self.changes.append(snapshot("row-revision", exp.row))
                if exp.row["revision"] == 1:
                    origin = self.state.origins[exp.row["caller_id"], exp.row["id"]]
                    e["origin"] = self.image.put_record("row-origin", origin)
            if exp.tag == "answer":
                assert exp.payload
                e["answer"] = self.image.put_record("answer", exp.payload)
            if exp.tag == "admitted":
                e["entry"] = c["entry"]
            if "receipt" in c or "issuance" in c:
                e["receipt"] = c.get("receipt", c.get("issuance"))
            effects.append(e)
        if effects:
            for (kind, _), data in self.oracle.objects.items():
                if isinstance(data, bytes):
                    self.image.put_blob(data)
                else:
                    self.image.put_record(kind, data)
            self.authority.extend(effects)
            self.state.generation += 1
            counters = summary(self.state)
            self.g.update({k: v for k, v in counters.items() if k != "generation"}, number=self.state.generation,
                          created_ms=self.clock, previous=self.gref)
            self._append("authority", effects)
            for field, key in (("requests", "request"), ("answers", "answer"), ("changes", "row")):
                self._append(field, [e[key] for e in effects if key in e])
            self._indexes(threshold)
            self.gref = self.image.select(self.g)
            self.roots.append(self.selector())
            self.summaries.append(counters)
        return dict(results=results, snapshot=summary(self.state), effects=effects)

    def rows(self) -> list[J]:
        return [snapshot("row-revision", p) for (caller, _), p in sorted(self.state.rows.items()) if caller == FOUNDER]

    def proves(self, observed: Image) -> None:
        equal(observed.files["CURRENT"], self.selector(), "CURRENT = independent P24 selection")
        equal(observed.validate()["effects"], self.authority, "authority = complete independent C12 prefix")
        equal(observed.closure(), self.image.closure(), "every selected byte = independent serial graph")

    def served(self, s: Session) -> None:
        pin = id128(882 + len(s.requests))
        got = s.send(dict(op="pin", pin=pin)).ok()
        equal(got["snapshot"], summary(self.state), "adopted pin summary")
        for name, items in (("requests", self.audits), ("rows", self.rows())):
            page = s.send(dict(op="page", pin=pin, collection=name, filter={}, caller=FOUNDER,
                               limit=1000, byte_budget=1<<22)).ok()
            equal(page["items"], items, "all retained " + name)
            equal(page["total"], len(items), name + " total")
        reply = s.send(dict(op="read-object", pin=pin, reference=self.gref))
        equal(reply.bodies[reply.ok()["data"]], self.image.read(self.gref), "the selected generation itself")
        s.send(dict(op="release", pin=pin)).ok()
