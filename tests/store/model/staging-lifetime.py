#!/usr/bin/env python3
"""Driver-run staged sources survive orderly reopen, not modeled process crash."""

from __future__ import annotations

import runpy
from pathlib import Path

HELPERS = runpy.run_path(str(Path(__file__).with_name("handoff-smoke.py")))
Session = HELPERS["Session"]
choice = HELPERS["choice"]
configure = runpy.run_path(str(Path(__file__).with_name("open-smoke.py")))["configure"]


def orderly() -> int:
    session = Session()
    try:
        command = session.setup()
        orphan = session.stage(b"private unselected source\x00\xff")
        assert session.send({"op": "pin", "pin": "a" * 32})[0]["decision"] == "ok"
        assert session.send({"op": "close"})[0]["decision"] == "ok"
        closed, _ = session.send({"op": "stage", "class": "blob", "id": "f" * 32},
                                  {"f" * 32: b"closed stage"})
        assert closed.get("error") == {"tag": "closed"}, closed
        assert session.send({"op": "batch", "commands": [command]})[0].get("error") == {"tag": "closed"}
        configure(session, owner_allow=False)
        assert session.send({"op": "open"})[0]["decision"] == "ok"
        old, _ = session.send({"op": "read", "pin": "a" * 32, "caller": "founder",
                               "collection": "rows_index", "filter": {}})
        assert old.get("error") == {"tag": "invalid"}, old
        assert session.send({"op": "pin", "pin": "b" * 32})[0]["decision"] == "ok"
        absent, _ = session.send({"op": "read-object", "pin": "b" * 32, "reference": orphan})
        assert absent.get("error") == {"tag": "caller_reference"}, absent
        assert session.send({"op": "release", "pin": "b" * 32})[0]["decision"] == "ok"
        # Request has no owner-policy predicate; its still-private content must really decode.
        created, _ = session.send({"op": "batch", "commands": [command]})
        assert created["result"]["results"][0].get("result", {}).get("tag") == "created", created
        assert created["result"]["snapshot"]["generation"] == 1, created
        assert session.send({"op": "close"})[0]["decision"] == "ok"
        configure(session)
        assert session.send({"op": "open"})[0]["result"]["generation"] == 1
        assert session.send({"op": "close"})[0]["decision"] == "ok"
        return session.finish()
    finally:
        if session.process.poll() is None:
            session.process.kill()
            session.process.wait(timeout=30)


def crashed() -> int:
    session = Session()
    try:
        command = session.setup()
        orphan = session.stage(b"process-only candidate\x00\xff")
        assert session.send({"op": "cut", "hook": "dependencies.durable", "occurrence": 1})[0]["decision"] == "ok"
        stopped, _ = session.send({"op": "batch", "commands": [command]})
        assert stopped["decision"] == "pending", stopped
        stop = stopped["stopped"]["stop_id"]
        sequence = stopped["observation"]["sequence"]
        assert session.send({"op": "crash", "stop_id": stop,
                             "persistence": choice(stopped["observation"], "old")})[0]["decision"] == "ok"
        configure(session)
        recovered, _ = session.send({"op": "recover"})
        assert recovered["result"]["generation"] == 0, recovered
        observed, _ = session.send({"op": "observe"})
        assert observed["result"]["sequence"] > sequence, observed
        rejected, _ = session.send({"op": "batch", "commands": [command]})
        assert rejected["result"]["results"] == [{"error": {"tag": "corrupt", "stage": "node"}}], rejected
        assert rejected["result"]["snapshot"]["generation"] == 0, rejected
        assert session.send({"op": "pin", "pin": "c" * 32})[0]["decision"] == "ok"
        absent, _ = session.send({"op": "read-object", "pin": "c" * 32, "reference": orphan})
        assert absent.get("error") == {"tag": "caller_reference"}, absent
        assert session.send({"op": "release", "pin": "c" * 32})[0]["decision"] == "ok"
        assert session.send({"op": "close"})[0]["decision"] == "ok"
        return session.finish()
    finally:
        if session.process.poll() is None:
            session.process.kill()
            session.process.wait(timeout=30)


def main() -> None:
    counts = [orderly(), crashed()]
    print(f"store staging lifetime: {len(counts)} sessions, {sum(counts)} frames PASS")


if __name__ == "__main__":
    main()
