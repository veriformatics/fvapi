#!/usr/bin/env python3
"""S16 instance acquisition: real model attempts, source reuse and constructive pauses."""

from __future__ import annotations

import runpy
from pathlib import Path

HELPERS = runpy.run_path(str(Path(__file__).with_name("handoff-smoke.py")))
Session = HELPERS["Session"]
configure = runpy.run_path(str(Path(__file__).with_name("open-smoke.py")))["configure"]
INIT = {"op": "init", "store_id": "0" * 32, "founder": "founder"}


def first_acquisition(events: list[dict]) -> list[dict]:
    result = []
    for event in events:
        if event.get("kind") == "call_before" and event.get("call") != "entropy":
            break
        if event.get("call") == "entropy":
            result.append(event)
    return result


def run_fault(result: dict, failure: bool) -> int:
    session = Session()
    try:
        configure(session)
        installed, _ = session.send({"op": "faults", "script": [
            {"call": "entropy", "occurrence": 1, "result": result}]})
        assert installed["result"] == {"installed": 1}, installed
        reply, _ = session.send(INIT)
        if failure:
            assert reply["error"] == {"tag": "entropy_unavailable"}, reply
            again, _ = session.send(INIT)
            assert again["decision"] == "ok", again
        else:
            assert reply["decision"] == "ok", reply
        pin, _ = session.send({"op": "pin", "pin": "a" * 32})
        assert pin["result"]["instance_id"] == ("3" if failure else "2") * 32, pin
        observed, _ = session.send({"op": "observe"})
        acquisition = first_acquisition(observed["result"]["events"])
        before = [event for event in acquisition if event["kind"] == "call_before"]
        after = [event for event in acquisition if event["kind"] == "call_after"]
        if "short" in result:
            assert [event["operands"]["requested"] for event in before] == [16, 11]
            assert [event["result"]["value"] for event in after] == [5, 11]
        elif result.get("eintr") == 64:
            assert len(before) == len(after) == 65
            assert all(event["result"] == {"ok": False, "errno": 4} for event in after[:64])
            assert after[-1]["result"] == {"ok": True, "value": 16}
        elif result.get("eintr") == 65:
            assert len(before) == len(after) == 66  # The next init uses the next source event.
            assert all(event["result"] == {"ok": False, "errno": 4} for event in after[:65])
        else:
            assert len(before) == len(after) == 2
            assert after[0]["result"] == {"ok": False, "errno": result["errno"]}
        session.send({"op": "close"})
        return session.finish()
    finally:
        if session.process.poll() is None:
            session.process.kill()
            session.process.wait()


def before_cut() -> int:
    session = Session()
    try:
        configure(session)
        session.send({"op": "cut", "hook": "before.entropy", "occurrence": 1})
        stopped, _ = session.send(INIT)
        assert stopped["decision"] == "pending", stopped
        assert not any(count["call"] == "entropy" for count in stopped["observation"]["counts"])
        continued, _ = session.send({"op": "continue", "stop_id": stopped["stopped"]["stop_id"]})
        assert continued["result"]["response"]["decision"] == "ok", continued
        pin, _ = session.send({"op": "pin", "pin": "a" * 32})
        assert pin["result"]["instance_id"] == "2" * 32, pin
        session.send({"op": "close"})
        opened, _ = session.send({"op": "open"})
        assert opened["decision"] == "ok", opened
        pin, _ = session.send({"op": "pin", "pin": "b" * 32})
        assert pin["result"]["instance_id"] == "3" * 32, pin
        session.send({"op": "close"})
        return session.finish()
    finally:
        if session.process.poll() is None:
            session.process.kill()
            session.process.wait()


def source_failure(zero: bool) -> int:
    session = Session()
    try:
        configure(session, instances=[{"error": "entropy_unavailable"}])
        if zero:
            session.send({"op": "faults", "script": [
                {"call": "entropy", "occurrence": 1, "result": {"zero": True}}]})
        failed, _ = session.send(INIT)
        assert failed["error"] == {"tag": "entropy_unavailable"}, failed
        observed, _ = session.send({"op": "observe"})
        events = first_acquisition(observed["result"]["events"])
        after = [event for event in events if event["kind"] == "call_after"]
        expected = {"ok": True, "value": 0} if zero else {"ok": False, "errno": 5}
        assert len(after) == 1 and after[0]["result"] == expected, after
        assert len(observed["result"]["model"]["live"]["inodes"]) == 1
        return session.finish()
    finally:
        if session.process.poll() is None:
            session.process.kill()
            session.process.wait()


def positive_without_source() -> int:
    session = Session()
    try:
        configure(session, instances=[])
        session.send({"op": "faults", "script": [
            {"call": "entropy", "occurrence": 1, "result": {"short": 1}}]})
        try:
            session.send(INIT)
        except AssertionError as error:
            assert "invalid_transport" in str(error), error
        else:
            raise AssertionError("positive injected entropy fabricated source bytes")
        assert session.process.wait(timeout=30) == 2
        return session.total
    finally:
        if session.process.poll() is None:
            session.process.kill()
            session.process.wait()


def main() -> None:
    counts = [run_fault({"errno": 28}, True), run_fault({"short": 5}, False),
              run_fault({"eintr": 64}, False), run_fault({"eintr": 65}, True), before_cut(),
              source_failure(False), source_failure(True), positive_without_source()]
    print(f"store entropy instances: {len(counts)} sessions, {sum(counts)} frames PASS")


if __name__ == "__main__":
    main()
