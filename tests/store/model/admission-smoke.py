#!/usr/bin/env python3
"""E-A35 C06 precedence through real canonical evidence, public decision and model publication."""

from __future__ import annotations

import runpy
from pathlib import Path

HELPERS = runpy.run_path(str(Path(__file__).with_name("handoff-smoke.py")))
Session = HELPERS["Session"]
canonical = HELPERS["canonical"]
stage_profile = HELPERS["stage_profile"]
FOUNDER = runpy.run_path(str(Path(__file__).with_name("founder-smoke.py")))
configure = runpy.run_path(str(Path(__file__).with_name("open-smoke.py")))["configure"]
TERMS = "provisional: internal evaluation only"


def record(session, kind: str, payload: dict) -> dict:
    return session.stage(canonical({"format": "fvapi.store.v1", "version": 1,
        "requires": [], "kind": kind, "payload": {"caller_id": "founder", **payload}}), kind)


def typed(format_name: str, blob: dict) -> dict:
    return {"format": format_name, "version": 1, "blob": blob}


def candidate(session, profile: dict, challenge: dict, revision: int, generation: int) -> dict:
    identity = {"id": "entry.synthetic", "revision": revision}
    target = {"spec_id": "spec.synthetic", "statement_digest": "sd1:" + "0" * 64,
              "module": "Synthetic", "declaration": "Synthetic.claim"}
    archive = session.stage(b"synthetic archive")
    empty = session.stage(b"")
    subject = {"name": "Synthetic", "artifact_sha256": archive["sha256"]}
    evidence = record(session, "evidence", {"entry": identity, "target": target,
        "profile": profile, "challenge": challenge, "challenge_export": empty,
        "solution_export": empty, "config": typed("fvapi.comparator-config.v1", empty),
        "allowlist": typed("fvapi.axiom-allowlist.v1", empty),
        "report": typed("fvapi.replay-report.v1", empty), "kernels": [
            {"name": "leanchecker", "status": "accept", "wall_ms": 0, "rc": 0}], "at_ms": 0})
    stream = {"name": "evidence", "entry": identity}
    segment = record(session, "segment", {"stream": stream, "generation": generation,
        "first": 1, "last": 1, "count": 1, "items": [evidence]})
    directory = record(session, "history-node", {"stream": stream, "level": 0,
        "first": 1, "last": 1, "count": 1, "blocks": 1, "children": [
            {"first": 1, "last": 1, "count": 1, "blocks": 1, "object": segment}]})
    receipt = record(session, "admission-receipt", {"entry": identity,
        "binding": {"subject": subject, "targets": [target], "archive": archive,
                    "unpacked_bytes": archive["bytes"]},
        "challenge": challenge, "profile": profile,
        "evidence": {"count": 1, "blocks": 1, "root": directory, "level": 0}, "at_ms": 0})
    payload = {"id": identity["id"], "revision": revision, "title": "Synthetic",
        "entry_kind": "theorem", "claim": "synthetic claim", "subject": subject,
        "targets": [target], "toolchain": "lean-4.35.0", "licence_spdx": "Apache-2.0",
        "terms": TERMS, "archive": archive, "unpacked_bytes": archive["bytes"],
        "admission": receipt, "admitted_ms": 0}
    entry = record(session, "entry-revision", payload)
    content = record(session, "request-content", {"route": "admit", "body_mode": "json",
        "captures": empty, "query": empty, "body": empty})
    actor = {"caller_id": "founder", "principal": "principal", "credential_id": "key",
             "scope": empty, "policy": empty}
    command = {"type": "admit", "context": {"actor": actor, "received_ms": 0,
        "content": content}, "entry": entry, "receipt": receipt, "expected_revision": revision - 1}
    return {"command": command, "payload": payload}


def batch(session, command: dict) -> dict:
    reply, _ = session.send({"op": "batch", "commands": [command]})
    assert reply["decision"] == "ok", reply
    return reply["result"]


def run_fixture(export: bool = False) -> tuple[dict, dict] | None:
    session = Session()
    try:
        request = session.setup()
        profile = stage_profile(session, "founder", ["leanchecker"])
        challenge = FOUNDER["descriptor"](session, "challenge", "founder")
        provisioned, _ = session.send({"op": "batch", "commands": [
            {"type": "provision", "caller_id": "founder", "record": profile},
            {"type": "provision", "caller_id": "founder", "record": challenge}]})
        assert all("result" in item for item in provisioned["result"]["results"]), provisioned
        requested = batch(session, request)
        row = requested["results"][0]["result"]["row"]["payload"]
        first = candidate(session, profile, challenge, 1, 3)
        admitted = batch(session, first["command"])
        assert admitted["results"][0].get("result", {}).get("tag") == "admitted", admitted
        base = admitted["snapshot"]
        checks = 1

        def rejected(command: dict, tag: str) -> None:
            nonlocal checks
            actual = batch(session, command)
            assert actual["results"] == [{"error": {"tag": tag}}], actual
            assert actual["snapshot"] == base and actual["effects"] == [], actual
            checks += 1

        command = {**first["command"], "expected_revision": 1}
        rejected(command, "duplicate")
        rejected({**command, "expected_revision": 0}, "revision_conflict")
        rejected({**command, "row": {"id": row["id"], "expected_revision": row["revision"] + 1}},
                 "revision_conflict")
        changed = record(session, "entry-revision", {**first["payload"], "title": "Changed bytes"})
        rejected({**command, "entry": changed}, "duplicate")
        skipped = candidate(session, profile, challenge, 3, 4)
        rejected({**skipped["command"], "expected_revision": 1}, "revision_conflict")
        successor, _ = session.send({"op": "batch", "commands": [command, request]})
        serial = successor["result"]
        assert serial["results"][0] == {"error": {"tag": "duplicate"}}, serial
        assert serial["results"][1]["result"]["row"]["payload"]["id"] == f"{2:032x}", serial
        assert serial["snapshot"]["generation"] == 4, serial
        checks += 2
        following = candidate(session, profile, challenge, 2, 5)
        result = batch(session, {**following["command"], "row": {
            "id": row["id"], "expected_revision": row["revision"]}})
        assert result["results"][0].get("result", {}).get("tag") == "admitted", result
        assert result["snapshot"]["generation"] == 5 and result["snapshot"]["catalog_revision"] == 2
        assert result["results"][0]["result"]["row"]["payload"]["state"] == "added", result
        session.send({"op": "close"})
        configure(session)
        opened, _ = session.send({"op": "open"})
        assert opened["decision"] == "ok" and opened["result"] == result["snapshot"], opened
        captured = None
        if export:
            exported, blobs = session.send({"op": "export"})
            captured = exported["result"]["fixture"], blobs
        session.send({"op": "close"})
        frames = session.finish()
        print(f"store admission: {checks + 1} decisions, {frames} frames PASS")
        return captured
    finally:
        if session.process.poll() is None:
            session.process.kill()
            session.process.wait()


if __name__ == "__main__":
    run_fixture()
