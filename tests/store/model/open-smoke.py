#!/usr/bin/env python3
"""Acquire model bytes through the real open/recover path, including fault/cut boundaries."""

from __future__ import annotations

import runpy
from pathlib import Path

HELPERS = runpy.run_path(str(Path(__file__).with_name("handoff-smoke.py")))
Session = HELPERS["Session"]
choice = HELPERS["choice"]
canonical = HELPERS["canonical"]


def configure(session, owner_allow: bool = True,
              instances: list[dict[str, str]] | None = None) -> None:
    reply, _ = session.send({"op": "configure", "clock_ms": 0, "monotonic_ms": 0,
        "entropy": {"ids": [{"bytes": f"{n:032x}"} for n in range(1, 65)],
            "cursors": [{"bytes": f"{n:032x}"} for n in range(1, 9)],
            "temporaries": [{"bytes": f"{n:032x}"} for n in range(1, 257)],
            "instances": instances if instances is not None else
                [{"bytes": "2" * 32}, {"bytes": "3" * 32}]},
        "owner_policy": {"kind": "structural-test-v1", "allow": owner_allow},
        "limits": {"queue_commands": 16, "queue_retained_bytes": 16777216,
            "queue_reply_bytes": 16777216, "batch_commands": 8,
            "batch_retained_bytes": 16777216, "cursor_handles": 8, "cursor_bytes": 16777216,
            "pinned_bytes": 16777216, "reply_bytes": 16777216,
            "tail_operations": 8, "tail_bytes": 16777216, "cursor_lifetime_ms": 1000},
        "filesystem": "rename-noreplace",
        "observation_limits": {"events": 65536, "bytes": 16777216, "windows": 65536}})
    assert reply["decision"] == "ok", reply


def close_open(populated: bool) -> int:
    session = Session()
    try:
        command = session.setup()
        expected = {"store_id": "0" * 32, "generation": 0, "last_operation": 0,
            "last_request": 0, "last_answer": 0, "last_change_seq": 0, "catalog_revision": 0}
        if populated:
            reply, _ = session.send({"op": "batch", "commands": [command]})
            assert reply["decision"] == "ok", reply
            expected = reply["result"]["snapshot"]
        session.send({"op": "close"})
        configure(session)
        reply, _ = session.send({"op": "open"})
        assert reply["decision"] == "ok" and reply["result"] == expected, reply
        pin, _ = session.send({"op": "pin", "pin": "a" * 32})
        assert pin["result"]["instance_id"] == "2" * 32
        page, _ = session.send({"op": "read", "pin": "a" * 32, "caller": "founder",
            "collection": "rows_index", "filter": {}})
        assert page["result"]["total"] == int(populated), page
        observed, _ = session.send({"op": "observe"})
        events = observed["result"]["events"]
        validated = next(i for i, event in enumerate(events)
                         if event.get("hook") == "open.validated")
        adopted = next(i for i, event in enumerate(events) if event.get("hook") == "open.adopted")
        assert validated < adopted
        assert any(event.get("call") == "sync_directory" and event.get("role") == "root"
                   and event["kind"] == "call_after" for event in events[validated:adopted])
        session.send({"op": "close"})
        return session.finish()
    finally:
        if session.process.poll() is None:
            session.process.kill()
            session.process.wait()


def crash_recover() -> int:
    session = Session()
    try:
        command = session.setup()
        session.send({"op": "cut", "hook": "root.synced", "occurrence": 1})
        stopped, _ = session.send({"op": "batch", "commands": [command]})
        stop = stopped["stopped"]["stop_id"]
        session.send({"op": "crash", "stop_id": stop,
                      "persistence": choice(stopped["observation"], "new")})
        configure(session)
        recovered, _ = session.send({"op": "recover"})
        assert recovered["decision"] == "ok" and recovered["result"]["generation"] == 1, recovered
        session.send({"op": "close"})
        return session.finish()
    finally:
        if session.process.poll() is None:
            session.process.kill()
            session.process.wait()


def open_cut() -> int:
    session = Session()
    try:
        session.setup()
        session.send({"op": "close"})
        configure(session)
        session.send({"op": "cut", "hook": "open.validated", "occurrence": 1})
        stopped, _ = session.send({"op": "open"})
        assert stopped["decision"] == "pending", stopped
        stop = stopped["stopped"]["stop_id"]
        assert stopped["stopped"]["pending"] == {"op": "open", "accepted": []}
        continued, _ = session.send({"op": "continue", "stop_id": stop})
        response = continued["result"]["response"]
        assert response["decision"] == "ok" and response["result"]["generation"] == 0, continued
        session.send({"op": "close"})
        return session.finish()
    finally:
        if session.process.poll() is None:
            session.process.kill()
            session.process.wait()


def selected_read_error() -> int:
    session = Session()
    try:
        session.setup()
        session.send({"op": "close"})
        configure(session)
        before, _ = session.send({"op": "observe"})
        attempts = sum(count["attempts"] for count in before["result"]["counts"]
                       if count["call"] == "read")
        session.send({"op": "faults", "script": [{"call": "read", "occurrence": attempts + 1,
            "result": {"errno": 5}}]})
        reply, _ = session.send({"op": "open"})
        assert reply["error"] == {"tag": "io", "operation": "read", "cause": "errno", "errno": 5}
        after, _ = session.send({"op": "observe"})
        assert not any(event.get("hook") == "open.adopted" for event in after["result"]["events"])
        return session.finish()
    finally:
        if session.process.poll() is None:
            session.process.kill()
            session.process.wait()


def main() -> None:
    counts = [close_open(False), close_open(True), crash_recover(), open_cut(), selected_read_error()]
    print(f"store open: {len(counts)} sessions, {sum(counts)} frames PASS")


if __name__ == "__main__":
    main()
