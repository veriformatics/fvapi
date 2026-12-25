#!/usr/bin/env python3
"""C07 exact retained-entry guard at each serial prefix, with an already-retained audit."""

from __future__ import annotations

import json
import runpy
from pathlib import Path

FIXTURE = runpy.run_path(str(Path(__file__).with_name("admission-smoke.py")))
Session = FIXTURE["Session"]
record = FIXTURE["record"]
candidate = FIXTURE["candidate"]
configure = FIXTURE["configure"]


def batch(session, commands: list[dict]) -> dict:
    reply, _ = session.send({"op": "batch", "commands": commands})
    assert reply["decision"] == "ok", reply
    return reply["result"]


def setup(session) -> tuple[dict, dict, dict, dict, dict]:
    original = session.setup()
    profile = FIXTURE["stage_profile"](session, "founder", ["leanchecker"])
    challenge = FIXTURE["FOUNDER"]["descriptor"](session, "challenge", "founder")
    provisioned = batch(session, [{"type": "provision", "caller_id": "founder", "record": value}
                                  for value in (profile, challenge)])
    empty = session.stage(b"")
    content = record(session, "request-content", {"route": "check", "body_mode": "bytes",
                     "captures": empty, "query": empty, "body": empty})
    context = {"actor": original["context"]["actor"], "received_ms": 0, "content": content}
    summary = provisioned["snapshot"]
    basis = {"store_id": summary["store_id"], "generation": summary["generation"],
             "operation": summary["last_operation"], "decision_operation": summary["last_operation"],
             "catalog_revision": summary["catalog_revision"]}
    retained = batch(session, [{"type": "semantic-failure", "context": context,
                              "route": "check", "status": 404, "outcome": "unknown_entry",
                              "basis": basis}])
    assert retained["results"][0]["result"]["tag"] == "recorded_failure", retained
    draft = candidate(session, profile, challenge, 1, retained["snapshot"]["generation"] + 1)
    payload = {"event": "reference_issued", "request": retained["effects"][0]["request"],
               "entry": {"id": "entry.synthetic", "revision": 1},
               "offered": [draft["payload"]["archive"]], "terms": FIXTURE["TERMS"],
               "profile": profile, "at_ms": 0,
               **{key: value for key, value in context["actor"].items() if key != "caller_id"}}
    receipt = record(session, "delivery-receipt", payload)
    return original, draft, payload, receipt, retained["snapshot"]


def run(reverse: bool) -> int:
    session = Session()
    try:
        original, draft, payload, receipt, base = setup(session)
        issue = {"type": "issue-reference", "caller_id": "founder", "receipt": receipt}
        assert session.send({"op": "close"})[0]["decision"] == "ok"
        configure(session, owner_allow=False)
        assert session.send({"op": "open"})[0]["result"] == base
        denied = batch(session, [issue])
        assert denied == {"results": [{"error": {"tag": "caller_reference"}}],
                          "snapshot": base, "effects": []}, ("missing before owner", denied)
        malformed = batch(session, [{**issue, "caller_id": "different-caller"}])
        assert malformed["results"] == [{"error": {"tag": "invalid"}}], malformed
        assert malformed["snapshot"] == base and malformed["effects"] == [], malformed
        assert session.send({"op": "close"})[0]["decision"] == "ok"
        configure(session)
        assert session.send({"op": "open"})[0]["result"] == base
        failed_admit = {**draft["command"], "expected_revision": 9}
        refused = batch(session, [failed_admit, issue])
        assert refused["results"] == [{"error": {"tag": "revision_conflict"}},
                                      {"error": {"tag": "caller_reference"}}], refused
        assert refused["snapshot"] == base and refused["effects"] == [], refused
        commands = [draft["command"], issue] if reverse else [issue, draft["command"]]
        result = batch(session, commands)
        if reverse:
            assert [value.get("result", {}).get("tag") for value in result["results"]] == ["admitted", "issued"], result
            assert [effect["command"] for effect in result["effects"]] == ["admit", "issue-reference"], result
        else:
            assert result["results"][0] == {"error": {"tag": "caller_reference"}}, result
            assert result["results"][1]["result"]["tag"] == "admitted", result
            assert [effect["command"] for effect in result["effects"]] == ["admit"], result
            issued = batch(session, [issue])
            assert issued["results"][0]["result"]["tag"] == "issued", issued
            result = issued
        assert result["snapshot"]["last_request"] == base["last_request"] + 1, result
        assert result["snapshot"]["catalog_revision"] == 1, result
        duplicate = batch(session, [issue])
        assert duplicate["results"] == [{"error": {"tag": "duplicate"}}], duplicate
        assert duplicate["snapshot"] == result["snapshot"] and duplicate["effects"] == [], duplicate
        after = result["snapshot"]
        assert session.send({"op": "close"})[0]["decision"] == "ok"
        configure(session, owner_allow=False)
        assert session.send({"op": "open"})[0]["result"] == after
        assert batch(session, [issue])["results"] == [{"error": {"tag": "duplicate"}}]
        later_payload = {**payload, "at_ms": 1}
        later = {**issue, "receipt": record(session, "delivery-receipt", later_payload)}
        assert batch(session, [later])["results"] == [{"error": {"tag": "owner_rejected"}}]
        absent_payload = {**later_payload, "entry": {"id": "entry.synthetic", "revision": 2}}
        absent = {**issue, "receipt": record(session, "delivery-receipt", absent_payload)}
        assert batch(session, [absent])["results"] == [{"error": {"tag": "caller_reference"}}]
        assert session.send({"op": "close"})[0]["decision"] == "ok"
        configure(session)
        assert session.send({"op": "open"})[0]["result"] == after
        created = batch(session, [original])
        assert created["results"][0]["result"]["row"]["payload"]["id"] == f"{1:032x}", created
        # A retained older tuple remains eligible after a newer revision is admitted.
        snapshot = created["snapshot"]
        profile = payload["profile"]
        challenge = draft["payload"]["admission"]
        # Candidate metadata owns its challenge through the retained receipt; use its staged bytes.
        pin = "e" * 32
        assert session.send({"op": "pin", "pin": pin})[0]["decision"] == "ok"
        answer, bodies = session.send({"op": "read-object", "pin": pin, "reference": challenge})
        admission = json.loads(bodies[answer["result"]["data"]])["payload"]
        session.send({"op": "release", "pin": pin})
        newer = candidate(session, profile, admission["challenge"], 2, snapshot["generation"] + 1)
        admitted = batch(session, [newer["command"]])
        assert admitted["results"][0]["result"]["tag"] == "admitted", admitted
        old = batch(session, [later])
        assert old["results"][0]["result"]["tag"] == "issued", old
        assert old["snapshot"]["catalog_revision"] == 2, old
        assert session.send({"op": "close"})[0]["decision"] == "ok"
        configure(session)
        assert session.send({"op": "open"})[0]["result"] == old["snapshot"]
        assert session.send({"op": "close"})[0]["decision"] == "ok"
        return session.finish()
    finally:
        if session.process.poll() is None:
            session.process.kill()
            session.process.wait(timeout=30)


def main() -> None:
    counts = [run(False), run(True)]
    print(f"store issue entry: {len(counts)} sessions, {sum(counts)} frames PASS")


if __name__ == "__main__":
    main()
