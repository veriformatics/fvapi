#!/usr/bin/env python3
"""E-A50: a forecast predicting a driver-usage continuation (no normal header) never preempts the
live run. Real before-cut first; continue reaches the genuine usage exit; a crash chosen at the pause
ends the operation without the unexecuted usage; the normal-header branch keeps E-A41's exact H."""

from __future__ import annotations

import runpy
import sys
from pathlib import Path

helpers = runpy.run_path(str(Path(__file__).resolve().parent / "handoff-smoke.py"))
Session = helpers["Session"]
choice = helpers["choice"]


class Forecast(Session):
    """Configure frame carries ids=[] (every allocation draws real entropy) + optional reply_bytes."""

    def __init__(self, reply_bytes: int | None = None) -> None:
        super().__init__()
        self.reply_bytes = reply_bytes

    def send(self, value: dict, attachments: dict[str, bytes] | None = None) -> tuple[dict, dict]:
        if value.get("op") == "configure":
            value = {**value, "entropy": {**value["entropy"], "ids": []}}
            if self.reply_bytes is not None:
                value = {**value, "limits": {**value["limits"], "reply_bytes": self.reply_bytes}}
        return super().send(value, attachments)

    def close(self) -> None:
        if self.process.poll() is None:
            self.process.kill()
            self.process.wait(timeout=30)


def attempts(observation: dict) -> int:
    return sum(item["attempts"] for item in observation["counts"] if item["call"] == "entropy")


def arm(session: Forecast, short: bool) -> int:
    """Cut before the next entropy attempt; `short` adds an inconsistent short1 at that attempt."""
    observed, _ = session.send({"op": "observe"})
    first = attempts(observed["result"]) + 1
    if short:
        reply, _ = session.send({"op": "faults", "script": [{"call": "entropy", "role": "store",
            "occurrence": first, "result": {"short": 1}}]})
        assert reply["decision"] == "ok", reply
    reply, _ = session.send({"op": "cut", "hook": "before.entropy", "role": "store",
                             "occurrence": first})
    assert reply["decision"] == "ok", reply
    return first


def pause(session: Forecast, command: dict, first: int) -> tuple[dict, dict]:
    """Control 1: the genuine paused frame, nothing acquired, frozen under observe + wrong stop."""
    stopped, _ = session.send({"op": "batch", "commands": [command]})
    assert stopped["decision"] == "pending", ("no-normal forecast preempted the live cut", stopped)
    stop = stopped["stopped"]
    assert (stop["hook"], stop["role"], stop["occurrence"]) == ("before.entropy", "store", first), stop
    observation = stopped["observation"]
    assert attempts(observation) == first - 1, ("before cut acquired entropy", observation["counts"])
    again, _ = session.send({"op": "observe"})
    assert again["result"] == observation
    wrong, _ = session.send({"op": "continue", "stop_id": stop["stop_id"] + 1})
    assert wrong["error"] == {"tag": "invalid"}, wrong
    same, _ = session.send({"op": "observe"})
    assert same["result"] == observation
    return stop, observation


def usage_after_continue() -> None:
    """Controls 1 + 2: pause, then continue once → the dynamic inconsistency's usage exit."""
    session = Forecast()
    try:
        command = session.setup()
        stop, _ = pause(session, command, arm(session, short=True))
        try:
            reply = session.send({"op": "continue", "stop_id": stop["stop_id"]})
        except AssertionError as error:
            message = str(error)
        else:
            raise AssertionError(("continue emitted a frame instead of the usage exit", reply))
        code = session.process.wait(timeout=30)
        assert code == 2 and "store: invalid_transport" in message, (code, message)
        print("no-normal-forecast: pause → continue → usage exit 2: PASS", flush=True)
    finally:
        session.close()


def crash_at_pause() -> None:
    """Control 3: crash at the pause follows its image; the predicted usage never surfaces."""
    session = Forecast()
    try:
        command = session.setup()
        stop, observation = pause(session, command, arm(session, short=True))
        crashed, _ = session.send({"op": "crash", "stop_id": stop["stop_id"],
                                   "persistence": choice(observation, "old")})
        assert crashed["result"]["state"] == "crashed", crashed
        after, _ = session.send({"op": "observe"})
        assert after["result"]["model"]["selector"]["durable"]["number"] == 0, after["result"]
        session.finish()
        print("no-normal-forecast: pause → crash, no usage exit: PASS", flush=True)
    finally:
        session.close()


def tiny_arena() -> None:
    """Control 4a: a 1-byte reply arena cannot refuse a run that has no normal header."""
    session = Forecast(reply_bytes=1)
    try:
        command = session.setup()
        pause(session, command, arm(session, short=True))
        print("no-normal-forecast: 1-byte reply arena still reaches the real cut: PASS", flush=True)
    finally:
        session.close()


def drain_pause() -> None:
    """Control 5b: an accepted ticket whose run has no normal header keeps its place in the drain:
    the drain pauses at the real cut (no prefix dropping, no fabricated settlement)."""
    session = Forecast()
    try:
        command = session.setup()
        ticket = "a" * 32
        enqueued, _ = session.send({"op": "enqueue", "ticket": ticket, "command": command})
        assert enqueued["decision"] == "pending", enqueued
        first = arm(session, short=True)
        stopped, _ = session.send({"op": "drain"})
        assert stopped["decision"] == "pending" and stopped["op"] == "drain", stopped
        assert stopped["stopped"]["hook"] == "before.entropy", stopped
        assert stopped["stopped"]["occurrence"] == first, stopped
        accepted = stopped["stopped"]["pending"]
        # V16 item 1: the pause is inside command 0's own allocator ⇒ its index + owning ticket.
        assert accepted == {"op": "drain", "ticket": ticket, "command_index": 0,
                            "accepted": [ticket]}, ("ticket left the prefix", accepted)
        print("no-normal-forecast: drain keeps the accepted ticket + pauses at the cut: PASS",
              flush=True)
    finally:
        session.close()


def normal_continue() -> None:
    """A normal-header run continued past its cut returns its normal entropy_unavailable reply
    (the runtime's forecast-soundness guard stays silent on a sound normal prediction)."""
    session = Forecast()
    try:
        command = session.setup()
        stop, _ = pause(session, command, arm(session, short=False))
        continued, _ = session.send({"op": "continue", "stop_id": stop["stop_id"]})
        response = continued["result"]["response"]
        assert response["decision"] == "ok", response
        error = response["result"]["results"][0]["error"]
        assert error["tag"] == "entropy_unavailable", response
        print("no-normal-forecast: normal run continues to its entropy_unavailable reply: PASS",
              flush=True)
    finally:
        session.close()


def normal_batch(reply_bytes: int) -> tuple[dict, int, int]:
    """ids=[] without the inconsistent short: a normal entropy_unavailable header (cut armed)."""
    session = Forecast(reply_bytes=reply_bytes)
    try:
        command = session.setup()
        first = arm(session, short=False)
        reply, _ = session.send({"op": "batch", "commands": [command]})
        observed, _ = session.send({"op": "observe"})
        return reply, first, attempts(observed["result"])
    finally:
        session.close()


def normal_threshold() -> None:
    """Control 4b: exact H passes the reply guard; H-1 = busy(driver_reply), cut + source untouched."""
    big = 16777216
    reply, _, _ = normal_batch(big)
    assert reply["decision"] == "pending", ("normal branch must reach the armed cut", reply)
    low, high = 1, big
    while low < high:
        middle = (low + high) // 2
        reply, _, _ = normal_batch(middle)
        if reply.get("decision") == "pending":
            high = middle
        else:
            assert reply.get("error") == {"tag": "busy", "resource": "driver_reply"}, reply
            low = middle + 1
    h = low
    assert h > 1, ("normal entropy_unavailable header has no positive size", h)
    reply, first, seen = normal_batch(h - 1)
    assert reply.get("error") == {"tag": "busy", "resource": "driver_reply"}, reply
    assert seen == first - 1, ("busy below H acquired entropy", seen, first)
    print(f"no-normal-forecast: normal branch exact H={h}, H-1 busy, cut untouched: PASS", flush=True)


def install_time_usage() -> None:
    """Control 5a: a script invalid at installation keeps its immediate usage rejection."""
    session = Forecast()
    try:
        session.setup()
        try:
            reply = session.send({"op": "faults", "script": [{"call": "entropy", "role": "store",
                "occurrence": 1, "result": {"short": "one"}}]})
        except AssertionError as error:
            message = str(error)
        else:
            raise AssertionError(("invalid script accepted", reply))
        code = session.process.wait(timeout=30)
        assert code == 2 and "store: invalid_transport" in message, (code, message)
        print("no-normal-forecast: invalid install-time script → usage exit 2: PASS", flush=True)
    finally:
        session.close()


class Limited(Session):
    """Configure frame carries reply_bytes + an observation event limit."""

    def __init__(self, reply_bytes: int, events: int) -> None:
        super().__init__()
        self.reply_bytes = reply_bytes
        self.events = events

    def send(self, value: dict, attachments: dict[str, bytes] | None = None) -> tuple[dict, dict]:
        if value.get("op") == "configure":
            value = {**value, "limits": {**value["limits"], "reply_bytes": self.reply_bytes},
                     "observation_limits": {**value["observation_limits"], "events": self.events}}
        return super().send(value, attachments)

    def close(self) -> None:
        if self.process.poll() is None:
            self.process.kill()
            self.process.wait(timeout=30)


def batch_events() -> tuple[int, list[dict]]:
    """Fresh probe run: retained events after setup + the events one successful batch emits."""
    probe = Limited(reply_bytes=16777216, events=65536)
    try:
        command = probe.setup()
        observed, _ = probe.send({"op": "observe"})
        before = len(observed["result"]["events"])
        reply, _ = probe.send({"op": "batch", "commands": [command]})
        assert reply["decision"] == "ok", reply
        observed, _ = probe.send({"op": "observe"})
        emitted = observed["result"]["events"][before:]
    finally:
        probe.close()
    assert len(emitted) >= 3, ("batch emits too few events to place the limit", len(emitted))
    return before, emitted


def cut_at(event: dict) -> dict:
    """The cut frame that pauses right after `event` is emitted."""
    hook = {"phase": lambda: event["hook"], "call_before": lambda: "before." + event["call"],
            "call_after": lambda: "after." + event["call"]}[event["kind"]]()
    return {"op": "cut", "hook": hook, "role": event["role"], "occurrence": event["occurrence"]}


def expect_exit(session: Session, frame: dict, name: str) -> None:
    try:
        reply = session.send(frame)
    except AssertionError as error:
        message = str(error)
    else:
        raise AssertionError((f"{name} run returned a frame", reply))
    code = session.process.wait(timeout=30)
    assert code == 70 and f"store: unavailable {name}" in message, (code, message)


def observation_limit(reply_bytes: int, position: int) -> None:
    """Control 6: a live run whose genuine observation_limit (at batch event `position`, 0 = the
    last) precedes any normal header has no normal header (E-A50): the forecast counts every
    event the run emits, so no arena size refuses it with busy(driver_reply); the real run exits
    with the diagnostic at its own program point."""
    before, emitted = batch_events()
    at = position or len(emitted)
    session = Limited(reply_bytes=reply_bytes, events=before + at - 1)
    try:
        command = session.setup()
        observed, _ = session.send({"op": "observe"})
        assert len(observed["result"]["events"]) == before
        expect_exit(session, {"op": "batch", "commands": [command]}, "observation_limit")
        print(f"no-normal-forecast: reply_bytes={reply_bytes}, limit at batch event "
              f"{at}/{len(emitted)} → live observation_limit exit 70: PASS", flush=True)
    finally:
        session.close()


def observation_limit_after_cut(reply_bytes: int) -> None:
    """Control 6b: a real cut at the batch's first event precedes the genuine limit at its
    second: the forecast neither refuses nor traps ahead of the cut (E-A50 path agreement); the
    paused reply comes first and continue reaches the diagnostic at its own program point."""
    before, emitted = batch_events()
    session = Limited(reply_bytes=reply_bytes, events=before + 1)
    try:
        command = session.setup()
        reply, _ = session.send(cut_at(emitted[0]))
        assert reply["decision"] == "ok", reply
        try:
            stopped, _ = session.send({"op": "batch", "commands": [command]})
        except AssertionError as error:
            raise AssertionError(("forecast trapped ahead of the real cut", str(error))) from error
        assert stopped["decision"] == "pending", ("forecast preempted the real cut", stopped)
        stop = stopped["stopped"]
        assert (stop["hook"], stop["occurrence"]) == (cut_at(emitted[0])["hook"],
                                                      emitted[0]["occurrence"]), stop
        expect_exit(session, {"op": "continue", "stop_id": stop["stop_id"]}, "observation_limit")
        print(f"no-normal-forecast: reply_bytes={reply_bytes}, cut before the limit → pause, "
              "continue → observation_limit exit 70: PASS", flush=True)
    finally:
        session.close()


CONTROLS = {
    "usage-after-continue": usage_after_continue,
    "crash-at-pause": crash_at_pause,
    "tiny-arena": tiny_arena,
    "drain-pause": drain_pause,
    "normal-continue": normal_continue,
    "normal-threshold": normal_threshold,
    "install-time-usage": install_time_usage,
    "limit-second-big": lambda: observation_limit(16777216, 2),
    "limit-second-tiny": lambda: observation_limit(1, 2),
    "limit-last-tiny": lambda: observation_limit(1, 0),
    "limit-after-cut-big": lambda: observation_limit_after_cut(16777216),
    "limit-after-cut-tiny": lambda: observation_limit_after_cut(1),
}


def main() -> int:
    """No arguments = every control in order; else the named controls (red-first evidence)."""
    names = sys.argv[1:] or list(CONTROLS)
    for name in names:
        CONTROLS[name]()
    print(f"store no-normal forecast: {len(names)} controls PASS", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
