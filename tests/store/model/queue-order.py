#!/usr/bin/env python3
"""E-A34: accepted FIFO work serializes direct mutations before any evaluation or reservation."""

from __future__ import annotations

import runpy
from pathlib import Path

HELPERS = runpy.run_path(str(Path(__file__).with_name("handoff-smoke.py")))
Session = HELPERS["Session"]
TICKET = "a" * 32
BUSY = {"tag": "busy", "resource": "queue_pending"}


def run(backend: str) -> int:
    session = Session(backend)
    try:
        command = session.setup()
        enqueued, _ = session.send({"op": "enqueue", "ticket": TICKET,
                                   "command": {"type": "noop", "caller_id": "founder"}})
        assert enqueued["decision"] == "pending", enqueued
        before, _ = session.send({"op": "observe"})
        blocked, _ = session.send({"op": "batch", "commands": [command]})
        assert blocked.get("error") == BUSY, blocked
        semantic, _ = session.send({"op": "batch", "commands": [
            {"type": "noop", "caller_id": ""}]})
        assert semantic["error"] == BUSY, semantic
        if backend == "pure":
            blocked, _ = session.send({"op": "apply", "command": command})
            assert blocked.get("error") == BUSY, blocked
        after, _ = session.send({"op": "observe"})
        assert before["result"] == after["result"], (before, after)
        pending, _ = session.send({"op": "completion", "ticket": TICKET})
        assert pending["decision"] == "pending", pending
        cancelled, _ = session.send({"op": "cancel", "ticket": TICKET})
        assert cancelled["result"]["state"] == "detached_accepted", cancelled
        detached, _ = session.send({"op": "batch", "commands": [command]})
        assert detached["error"] == BUSY, detached
        drained, _ = session.send({"op": "drain"})
        assert drained["result"]["snapshot"]["generation"] == 0, drained
        resumed, _ = session.send({"op": "batch", "commands": [command]})
        created = resumed["result"]["results"][0]["result"]
        assert created["tag"] == "created" and created["row"]["payload"]["id"] == f"{1:032x}", resumed
        retained, _ = session.send({"op": "completion", "ticket": TICKET})
        assert retained["result"]["result"] == {"result": {"tag": "noop"}}, retained
        session.send({"op": "close"})
        return session.finish()
    finally:
        if session.process.poll() is None:
            session.process.kill()
            session.process.wait()


def terminal_control(operation: str, backend: str) -> int:
    session = Session(backend)
    try:
        command = session.setup()
        session.send({"op": "enqueue", "ticket": TICKET,
                      "command": {"type": "noop", "caller_id": "founder"}})
        request = {"op": "apply", "command": command} if operation == "apply" else {
            "op": "batch", "commands": []}
        code, diagnostic = (70, "apply_requires_pure") if operation == "apply" else (2, "invalid_transport")
        try:
            session.send(request)
        except AssertionError as error:
            assert diagnostic in str(error), error
        else:
            raise AssertionError("queue guard changed an existing transport/capability outcome")
        assert session.process.wait(timeout=30) == code
        return session.total
    finally:
        if session.process.poll() is None:
            session.process.kill()
            session.process.wait()


def main() -> None:
    counts = [run("pure"), run("model"), terminal_control("apply", "model"),
              terminal_control("batch", "pure")]
    print(f"store queue order: {len(counts)} sessions, {sum(counts)} frames PASS")


if __name__ == "__main__":
    main()
