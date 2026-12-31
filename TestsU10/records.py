"""Only Driver-v1 opens a store. Compare its selected authority stream with HTTP."""
from __future__ import annotations

import json
import os
from dataclasses import dataclass
from pathlib import Path

from TestsU4.image import Image
from TestsU4.model import World
from TestsU4.oracle import FOUNDER, TERMS, blob, configure, envelope
from TestsU4N.binding import Trial
from TestsU8.cases_c import CALLER, STORE, TOKEN, BundleCandidates, Founder, _keyfile, put_piece
from TestsU10.common import FAILED, KERNEL, MAX_INT, Context, J, canon, require, same, sha
from TestsU10.fixture import SPEC, Bundle, chunks, manifest

OTHER = "d" * 32
FOREIGN_EXPORT = b"a certificate issued to a different principal\n"


def descriptor(digest: str) -> bytes:
    return canon({"export_sha256": digest, "format": "fvapi.certificate.v1"})


class People(Founder):
    def stage_record(self, kind: str, p: J) -> J:
        if p.get("caller_id") == FOUNDER:
            p = dict(p, caller_id=CALLER)
        return World.stage_record(self, kind, p)


def foreign_answer(w: People, facts: BundleCandidates, entry: J) -> None:
    data = b"foreign request"
    ctx = w.context("check", data, caller=OTHER, query=b"spec=shape&revision=1", route_captures={"id": entry["id"]})
    cert = w.stage_blob(descriptor(sha(FOREIGN_EXPORT)))
    w.batch([{"type": "check-answer", "context": ctx, "entry": {"id": entry["id"], "revision": 1},
              "spec_id": SPEC, "input": w.stage_blob(data), "output": facts.typed("fvapi.check-output.v1", b"null"),
              "verdict": "accept", "coverage": "full", "verification": {"status": KERNEL, "certificate": cert},
              "basis": w.state.basis(), "expected_catalog_revision": w.state.catalog,
              "issuance": facts.issuance(ctx, entry, outcome="accept", certificate=cert)}])


@dataclass(frozen=True)
class Expected:
    path: str
    data: bytes
    status: int
    result: J

    @property
    def outcome(self) -> str:
        if self.status != 200:
            return self.result["error"]
        return "verification_failed" if self.result["verification"]["status"] == FAILED else self.result["verdict"]


def stored_result(wire: J, data: bytes) -> J:
    verification: J = {"status": wire["verification"]["status"]}
    if verification["status"] == KERNEL:
        verification["certificate"] = blob(descriptor(wire["verification"]["certificate"]["export_sha256"]))
    return {"operation": "check", "entry": {"id": wire["entry"], "revision": wire["revision"]}, "spec_id": SPEC,
            "input": blob(data), "output": {"format": "fvapi.check-output.v1", "version": 1,
            "blob": blob(canon(wire["output"]))}, "verdict": wire["verdict"], "coverage": wire["coverage"],
            "verification": verification}


def offers(wire: J) -> list[J]:
    archive = wire["bundle"]
    out = [{"sha256": archive["sha256"], "bytes": archive["packed_bytes"]}]
    if wire["verification"]["status"] == KERNEL:
        out.append(blob(descriptor(wire["verification"]["certificate"]["export_sha256"])))
    return out


class State:
    def __init__(self, ctx: Context, bundles: list[Bundle] | None = None, *, foreign: bool = False):
        self.ctx = ctx
        self.root = ctx.home / "state"
        self.root.mkdir(mode=0o700)
        # Independent of the cold-start case: supply the worker scratch directory.
        (self.root / "runs").mkdir(mode=0o700)
        self.driver = Trial(ctx.fvapi, ctx.home, ctx.home / "unused", ctx.home, timeout=90)
        if not bundles:
            export = b"synthetic test export"
            bundles = [Bundle.make(manifest(export, *args), export) for args in
                       [("echo", 1, "Synthetic.echo", "full"), ("echo", 2, "Synthetic.echo", "partial"), ("plain", 1, None, "full")]]
        self.bundles = bundles
        self.wanted: list[Expected] = []
        with self.driver.session(self.root / STORE, record=False) as session:
            w = People(session, store_id=STORE, founder=CALLER)
            facts = BundleCandidates(w)
            self.profile, challenge = facts.descriptors()
            w.batch([{"type": "provision", "caller_id": CALLER, "record": r} for r in (self.profile, challenge)])
            for b in bundles:
                e = b.doc["entry"]
                draft = facts.draft_archive(e["id"], e["revision"], b.archive, b.ref["unpacked_bytes"], targets=e["targets"])
                if "checker" in e:
                    draft.entry.update(entry_kind="checker", checker=e["checker"])
                    draft.record = w.stage_record("entry-revision", draft.entry)
                w.batch([facts.admit(draft)])
                dest = self.root / "programs" / b.ref["sha256"]
                dest.mkdir(parents=True)
                (dest / "export").write_bytes(b.export)
                (dest / "export").chmod(0o444)
                for piece in chunks(b.export):
                    put_piece(self.root, sha(piece), piece)
                if foreign:
                    foreign_answer(w, facts, draft.entry)
            self.initial = w.state.operation
            w.close()
        (self.root / "keys.json").write_bytes(_keyfile(TOKEN))
        (self.root / "keys.json").chmod(0o600)

    def program(self, source: bytes | Path | None, i: int = 0) -> None:
        dest = self.root / "programs" / self.bundles[i].ref["sha256"] / "program"
        if source is None:
            dest.unlink(missing_ok=True)
            return
        tmp = dest.with_name("stage")
        tmp.write_bytes(source.read_bytes() if isinstance(source, Path) else source)
        tmp.chmod(0o555)
        os.replace(tmp, dest)

    def expect(self, path: str, data: bytes, result: J, status: int = 200) -> None:
        self.wanted.append(Expected(path, data, status, result))

    def inspect(self) -> None:
        with self.driver.session(self.root / STORE, record=False) as session:
            session.send(configure()).ok()
            session.send({"op": "open"}).ok()
            image = Image.from_export(session.send({"op": "export"}))
            session.send({"op": "close"}).ok()
        summary = image.selected()[1]
        effects = image.stream(summary["authority"], {"name": "authority"})[self.initial:]
        same(len(effects), len(self.wanted), "C00 no hidden or missing effect")
        pending = list(self.wanted)
        for e in effects:
            audit = image.record(e["request"])
            content = image.record(audit["content"])
            data = image.read(content["body"])
            # Concurrent responses need not arrive in commit order.
            matches = [x for x in pending if x.data == data and x.status == audit["status"]
                       and x.outcome == audit["outcome"] and x.path.partition("?")[2].encode() == image.read(content["query"])
                       and image.read(content["captures"]) == canon({"format": "fvapi.captures.v1",
                            "id": x.path.partition("?")[0].rsplit("/", 1)[-1]})]
            require(matches, f"C00/P10 audit mismatch at operation {e['operation']}: {audit['status']} {audit['outcome']}")
            item = matches[0]
            pending.remove(item)
            same((content["caller_id"], content["route"], content["body_mode"]), (CALLER, "check", "bytes"), "P10 content")
            same((audit["caller_id"], audit["principal"], audit["credential_id"], audit["route"], audit["retention"]),
                 (CALLER, CALLER, TOKEN[6:18].decode(), "check", "retained"), "P11 actor and retention")
            same(image.read(audit["scope"]), b'{"format":"fvapi.scope.v1","role":"founder"}', "U7 A6 scope")
            same(image.read(audit["policy"]), b'{"feeds_library":true,"format":"fvapi.policy.v1","retained":true}', "U7 A6 policy")
            if item.status != 200:
                same(e["command"], "semantic-failure", "C08 audit only")
                require(not ({"row", "answer", "receipt"} & set(e)), "C08 invented a domain effect")
                continue
            same(e["command"], "check-answer", "C04 one check event")
            ans = image.record(e["answer"])
            # TestsU4.oracle predates E-A87: its local P17 rule requires answer for two offers.
            same(e["receipt"]["kind"], "delivery-receipt", "C04 receipt kind")
            payload = image.read(e["receipt"])
            receipt = json.loads(payload)["payload"]
            same(payload, canon(envelope("delivery-receipt", receipt)), "P17 canonical envelope")
            same(set(receipt) - {"answer"}, {"event", "request", "entry", "offered", "terms", "profile", "caller_id",
                 "principal", "credential_id", "scope", "policy", "at_ms"}, "P17 required members")
            require(type(receipt["at_ms"]) is int and 0 <= receipt["at_ms"] <= MAX_INT, "P17 timestamp")
            same(ans["request"], e["request"], "answer belongs to this audit")
            prior = e["operation"] - 1
            same(ans["basis"], {"operation": prior, "decision_operation": prior, "generation": e["generation"] - 1,
                 "catalog_revision": len(self.bundles), "store_id": STORE}, "E3 whole prestate")
            result = ans["result"]
            same(result, stored_result(item.result, data), "C04/P12 answer and named blobs")
            same(image.read(result["input"]), data, "C04 input")
            same(image.read(result["output"]["blob"]), canon(item.result["output"]), "C04 J4 output")
            same(receipt["offered"], offers(item.result), "P17 archive first, descriptor second iff certified")
            if len(receipt["offered"]) == 2:
                same(image.read(receipt["offered"][1]), descriptor(item.result["verification"]["certificate"]["export_sha256"]),
                     "E-A88 descriptor not export")
            same(receipt.get("answer", e["answer"]), e["answer"], "E-A87 optional answer identity")
            for k in ("caller_id", "principal", "credential_id", "scope", "policy"):
                same(receipt[k], audit[k], "P17 " + k)
            same((receipt["request"], receipt["entry"], receipt["event"], receipt["terms"], receipt["profile"]),
                 (e["request"], result["entry"], "reference_issued", TERMS, self.profile), "P17 receipt binding")
