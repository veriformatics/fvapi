#!/usr/bin/env python3
"""C09's command + descriptor attribution must use the immutable store founder."""

from __future__ import annotations

import runpy
from pathlib import Path

HELPERS = runpy.run_path(str(Path(__file__).with_name("handoff-smoke.py")))
Session = HELPERS["Session"]
canonical = HELPERS["canonical"]
stage_profile = HELPERS["stage_profile"]
configure = runpy.run_path(str(Path(__file__).with_name("open-smoke.py")))["configure"]


def descriptor(session, kind: str, caller: str) -> dict:
    if kind == "verification-profile":
        return stage_profile(session, caller)
    source = session.stage(b"synthetic independent challenge")
    return session.stage(canonical({"format": "fvapi.store.v1", "kind": "challenge",
        "version": 1, "requires": [], "payload": {"caller_id": caller,
            "format": "fvapi.synthetic-challenge.v1", "version": 1, "challenge": source,
            "expected_source": source, "snapshot_sha256": source["sha256"],
            "provenance": "founder_provisioned", "provisioned_ms": 0}}), "challenge")


def run(kind: str, caller: str, outer: str, allow: bool = True) -> int:
    session = Session()
    try:
        session.setup()
        if not allow:
            session.send({"op": "close"})
            configure(session, False)
            opened, _ = session.send({"op": "open"})
            assert opened["decision"] == "ok", opened
        reference = descriptor(session, kind, outer)
        command = {"type": "provision", "caller_id": caller, "record": reference}
        reply, _ = session.send({"op": "batch", "commands": [command]})
        assert reply["decision"] == "ok", reply
        result = reply["result"]
        if caller != "founder" or outer != "founder":
            tag = "owner_rejected" if caller == "founder" and not allow else "caller_reference"
            assert result["results"] == [{"error": {"tag": tag}}], (kind, caller, outer, result)
            assert result["snapshot"]["generation"] == 0 and result["effects"] == [], result
        else:
            assert result["results"][0]["result"]["tag"] == "provisioned", result
            assert result["snapshot"]["generation"] == 1, result
            repeated, _ = session.send({"op": "batch", "commands": [command]})
            assert repeated["result"]["snapshot"] == result["snapshot"]
            assert repeated["result"]["effects"] == []
            wrong, _ = session.send({"op": "batch", "commands": [{**command, "caller_id": "other"}]})
            assert wrong["result"]["results"] == [{"error": {"tag": "caller_reference"}}], wrong
            session.send({"op": "close"})
            configure(session)
            opened, _ = session.send({"op": "open"})
            assert opened["decision"] == "ok" and opened["result"] == result["snapshot"], opened
            repeated, _ = session.send({"op": "batch", "commands": [command]})
            assert repeated["result"]["snapshot"] == result["snapshot"], repeated
        session.send({"op": "close"})
        return session.finish()
    finally:
        if session.process.poll() is None:
            session.process.kill()
            session.process.wait()


def main() -> None:
    counts = []
    failures: list[tuple[str, str, str, bool, str]] = []
    for kind in ["challenge", "verification-profile"]:
        for caller, outer in [("other", "founder"), ("founder", "other"), ("other", "other"),
                              ("founder", "founder")]:
            try:
                counts.append(run(kind, caller, outer))
            except AssertionError as error:
                failures.append((kind, caller, outer, True, str(error)))
        for caller, outer in [("other", "founder"), ("founder", "other")]:
            try:
                counts.append(run(kind, caller, outer, False))
            except AssertionError as error:
                failures.append((kind, caller, outer, False, str(error)))
    assert not failures, failures
    print(f"store founder: {len(counts)} sessions, {sum(counts)} frames PASS")


if __name__ == "__main__":
    main()
