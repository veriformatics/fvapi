#!/usr/bin/env python3
"""Drive constructive model cuts with crash choices derived from returned windows."""

from __future__ import annotations

import hashlib
import json
import os
import select
import subprocess
import sys
import time
from pathlib import Path

# FVAPI_DRIVER = a driver under test other than the workspace build (a frozen red or green arm).
EXE = Path(os.environ.get("FVAPI_DRIVER") or Path(__file__).resolve().parents[3] / ".lake/build/bin/fvapi")


def canonical(value: object) -> bytes:
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode()


def encode_frame(value: dict, attachments: dict[str, bytes] | None = None) -> bytes:
    attachments = attachments or {}
    metadata = [{"id": key, "bytes": len(data), "sha256": hashlib.sha256(data).hexdigest()}
                for key, data in attachments.items()]
    header = canonical({**value, "blobs": metadata})
    packet = str(len(header)).encode() + b"\n" + header + str(len(metadata)).encode() + b"\n"
    for key, data in attachments.items():
        packet += f"{key} {len(data)}\n".encode() + data
    return packet


class Session:
    def __init__(self, backend: str = "model") -> None:
        self.process = subprocess.Popen([str(EXE), "dev", "store", "run", "--backend", backend],
            stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, bufsize=0)
        self.next_id = 1
        self.total = 0

    def read(self, size: int, deadline: float) -> bytes:
        assert self.process.stdout is not None
        result = bytearray()
        while len(result) < size:
            remaining = deadline - time.monotonic()
            if remaining <= 0 or not select.select([self.process.stdout], [], [], remaining)[0]:
                raise AssertionError("driver response timeout")
            part = os.read(self.process.stdout.fileno(), size - len(result))
            if not part:
                assert self.process.stderr is not None
                raise AssertionError(f"driver EOF: {self.process.stderr.read().decode()}")
            result.extend(part)
        return bytes(result)

    def line(self, deadline: float) -> bytes:
        result = bytearray()
        while True:
            byte = self.read(1, deadline)
            if byte == b"\n":
                return bytes(result)
            result.extend(byte)
            if len(result) > 128:
                raise AssertionError("driver length line")

    def send(self, value: dict, attachments: dict[str, bytes] | None = None) -> tuple[dict, dict]:
        packet = encode_frame(value, attachments)
        assert self.process.stdin is not None
        self.process.stdin.write(packet)
        self.process.stdin.flush()
        deadline = time.monotonic() + 30
        raw = self.read(int(self.line(deadline)), deadline)
        reply = json.loads(raw)
        assert raw == canonical(reply)
        count = int(self.line(deadline))
        assert count == len(reply["blobs"])
        blobs = {}
        for meta in reply["blobs"]:
            key, size = self.line(deadline).decode().split(" ")
            data = self.read(int(size), deadline)
            assert meta == {"id": key, "bytes": len(data), "sha256": hashlib.sha256(data).hexdigest()}
            blobs[key] = data
        self.total += 1
        return reply, blobs

    def stage(self, raw: bytes, kind: str | None = None) -> dict:
        key = f"{self.next_id:032x}"
        self.next_id += 1
        header: dict = {"op": "stage", "class": "record" if kind else "blob", "id": key}
        if kind:
            header["kind"] = kind
        reply, _ = self.send(header, {key: raw})
        assert reply["decision"] == "ok", reply
        return reply["result"]["reference"]

    def setup(self, batch_commands: int = 8, cursor_handles: int = 8,
              cursor_lifetime: int = 1000) -> dict:
        roomy = 2 ** 53 - 1  # no case here grades the memory rule (E-A40)
        limits = {"queue_commands": max(16, batch_commands), "queue_retained_bytes": roomy,
            "queue_reply_bytes": 16777216, "batch_commands": batch_commands,
            "batch_retained_bytes": roomy,
            "cursor_handles": cursor_handles, "cursor_bytes": 16777216, "pinned_bytes": 16777216,
            "reply_bytes": 16777216, "tail_operations": 8, "tail_bytes": 16777216,
            "cursor_lifetime_ms": cursor_lifetime}
        reply, _ = self.send({"op": "configure", "clock_ms": 0, "monotonic_ms": 0,
            "entropy": {"ids": [{"bytes": f"{n:032x}"} for n in range(1, 65)],
                "cursors": [{"bytes": f"{n:032x}"} for n in range(1, 9)],
                "temporaries": [{"bytes": f"{n:032x}"} for n in range(1, 257)],
                "instances": [{"bytes": "1" * 32}]},
            "owner_policy": {"kind": "structural-test-v1", "allow": True}, "limits": limits,
            "filesystem": "rename-noreplace",
            "observation_limits": {"events": 65536, "bytes": 16777216, "windows": 65536}})
        assert reply["result"] == {}
        reply, _ = self.send({"op": "init", "store_id": "0" * 32, "founder": "founder"})
        assert reply["result"]["generation"] == 0
        empty = self.stage(b"")
        captures = self.stage(b"{}")
        body = self.stage(canonical({"statement": "synthetic"}))
        payload = {"caller_id": "founder", "route": "request", "body_mode": "json",
                   "captures": captures, "query": empty, "body": body}
        content = self.stage(canonical({"format": "fvapi.store.v1", "version": 1,
            "kind": "request-content", "requires": [], "payload": payload}), "request-content")
        return {"type": "request", "statement": "synthetic", "context": {
            "actor": {"caller_id": "founder", "principal": "principal", "credential_id": "key",
                      "scope": empty, "policy": empty}, "received_ms": 0, "content": content}}

    def finish(self) -> int:
        assert self.process.stdin is not None
        self.process.stdin.close()
        code = self.process.wait(timeout=30)
        assert self.process.stderr is not None
        diagnostic = self.process.stderr.read().decode()
        assert code == 0, (code, diagnostic)
        return self.total


def choice(observation: dict, current: str, torn: tuple[int, str] | None = None) -> dict:
    model = observation["model"]
    files = []
    for window in model["files"]:
        if torn and window["inode"] == torn[0]:
            files.append({"inode": window["inode"], "persist": "image", "image": torn[1]})
        else:
            files.append({"inode": window["inode"], "persist": "stable"})
    directories = []
    for window in model["directories"]:
        stable = {binding["name"]: binding["inode"] for binding in window["stable"]}
        names = sorted({binding["name"] for version in [window["stable"], *window["pending"]]
                        for binding in version})
        directories.append({"directory": window["directory"], "names": [
            {"name": name, **({"inode": stable[name]} if name in stable else {})} for name in names]})
    return {"files": files, "directories": directories, "current": current}


def run_cut(crash: bool) -> int:
    session = Session()
    try:
        command = session.setup()
        reply, _ = session.send({"op": "cut", "hook": "after.write", "occurrence": 2,
                                 "role": "current_temp"})
        assert reply["result"] == {"installed": True}
        stopped, blobs = session.send({"op": "batch", "commands": [command]})
        assert stopped["decision"] == "pending" and stopped["op"] == "batch", stopped
        stop = stopped["stopped"]
        observation = stopped["observation"]
        assert stop["pending"] == {"op": "batch", "accepted": []}
        observed, _ = session.send({"op": "observe"})
        assert observed["result"] == observation
        blocked, _ = session.send({"op": "counter", "old": 0, "amount": 1})
        assert blocked["error"] == {"tag": "busy", "resource": "model_paused"}
        wrong, _ = session.send({"op": "continue", "stop_id": stop["stop_id"] + 1})
        assert wrong["error"] == {"tag": "invalid"}
        same, _ = session.send({"op": "observe"})
        assert same["result"] == observation
        if crash:
            model = observation["model"]
            temporary = next(binding for binding in model["live"]["bindings"]
                             if binding["parent"] == model["root"] and
                             binding["name"].startswith(".fvapi-tmp-"))
            inode = next(node for node in model["live"]["inodes"] if node["inode"] == temporary["inode"])
            full = blobs[inode["data"]]
            assert len(full) > 1
            image_id = "f" * 32
            selected = choice(observation, "old", (inode["inode"], image_id))
            crashed, _ = session.send({"op": "crash", "stop_id": stop["stop_id"],
                                      "persistence": selected}, {image_id: full[:len(full) // 2]})
            assert crashed["result"]["state"] == "crashed" and crashed["result"]["acknowledged"] == []
            after, _ = session.send({"op": "observe"})
            assert after["result"]["model"]["selector"]["durable"]["number"] == 0
        else:
            continued, _ = session.send({"op": "continue", "stop_id": stop["stop_id"]})
            result = continued["result"]["response"]
            assert result["decision"] == "ok" and result["result"]["snapshot"]["generation"] == 1
            assert result["result"]["results"][0]["result"]["tag"] == "created"
            again, _ = session.send({"op": "continue", "stop_id": stop["stop_id"]})
            assert again["error"] == {"tag": "invalid"}
        return session.finish()
    finally:
        if session.process.poll() is None:
            session.process.kill()
            session.process.wait(timeout=30)


def run_queued(closing: bool) -> int:
    session = Session()
    try:
        command = session.setup()
        tickets = ["a" * 32, "b" * 32]
        for ticket in tickets:
            reply, _ = session.send({"op": "enqueue", "ticket": ticket, "command": command})
            assert reply["decision"] == "pending"
        hook = "dependencies.durable" if closing else "completion.released"
        cut, _ = session.send({"op": "cut", "hook": hook, "occurrence": 1})
        assert cut["result"] == {"installed": True}
        stopped, _ = session.send({"op": "close" if closing else "drain"})
        assert stopped["decision"] == "pending", stopped
        stop = stopped["stopped"]
        assert stop["pending"]["accepted"] == tickets
        if closing:
            assert stopped["op"] == "close" and stop["pending"]["op"] == "close"
            continued, _ = session.send({"op": "continue", "stop_id": stop["stop_id"]})
            assert continued["result"]["response"] == {"decision": "ok", "result": {}}
            closed, _ = session.send({"op": "close"})
            assert closed["error"] == {"tag": "closed"}
        else:
            assert stopped["acknowledged"] == tickets[:1]
            assert stop["pending"]["ticket"] == tickets[0] and stop["pending"]["command_index"] == 0
            crashed, _ = session.send({"op": "crash", "stop_id": stop["stop_id"],
                "persistence": choice(stopped["observation"], "new")})
            assert crashed["result"]["acknowledged"] == tickets[:1]
            after, _ = session.send({"op": "observe"})
            assert after["result"]["model"]["selector"]["durable"]["number"] == 1
        return session.finish()
    finally:
        if session.process.poll() is None:
            session.process.kill()
            session.process.wait(timeout=30)


def fault_baseline() -> tuple[int, int]:
    session = Session()
    try:
        command = session.setup()
        result, _ = session.send({"op": "batch", "commands": [command]})
        assert result["result"]["snapshot"]["generation"] == 1
        observed, _ = session.send({"op": "observe"})
        events = observed["result"]["events"]
        assert any(count["call"] == "write" and count["role"] == "object_temp" and count["ok"] > 0
                   for count in observed["result"]["counts"])
        assert any(count["call"] == "close" and count["role"] == "object_temp" and count["ok"] > 0
                   for count in observed["result"]["counts"])
        replaced = next(index for index, event in enumerate(events)
                        if event.get("hook") == "current.replaced")
        barrier = next(event for event in events[replaced + 1:] if event["kind"] == "call_before" and
                       event["call"] == "sync_directory" and event["role"] == "root")
        closed, _ = session.send({"op": "close"})
        assert closed["result"] == {}
        return session.finish(), barrier["occurrence"]
    finally:
        if session.process.poll() is None:
            session.process.kill()
            session.process.wait(timeout=30)


def run_fault(kind: str, root_barrier: int) -> int:
    session = Session()
    try:
        command = session.setup()
        call, role, occurrence = "write", "object_temp", 1
        result: dict = {"short": 1}
        success = kind in {"short", "eintr64"}
        if kind == "eintr64":
            result = {"eintr": 64}
        elif kind == "eintr65":
            result = {"eintr": 65}
        elif kind == "zero":
            result = {"zero": True}
        elif kind == "io-secondary":
            result = {"errno": 5}
        elif kind == "close-eintr":
            call, result = "close", {"eintr": 3}
        elif kind == "root-barrier":
            call, role, occurrence, result = "sync_directory", "root", root_barrier, {"errno": 5}
        script = [{"call": call, "role": role, "occurrence": occurrence, "result": result}]
        if kind == "io-secondary":
            script.append({"call": "close", "role": "object_temp", "occurrence": 1,
                           "result": {"errno": 9}})
        installed, _ = session.send({"op": "faults", "script": script})
        assert installed["result"] == {"installed": len(script)}
        answered, _ = session.send({"op": "batch", "commands": [command]})
        outcome = answered["result"]["results"][0]
        if success:
            assert outcome["result"]["tag"] == "created" and answered["result"]["snapshot"]["generation"] == 1
        else:
            status = "indeterminate" if kind == "root-barrier" else "known_not_committed"
            assert outcome == {"error": {"tag": "stopped", "status": status}}, (kind, answered)
            assert answered["result"]["snapshot"]["generation"] == 0
        observed, _ = session.send({"op": "observe"})
        observation = observed["result"]
        target = next(count for count in observation["counts"] if count["call"] == call and count["role"] == role)
        if kind.startswith("eintr"):
            assert target["errors"] == (64 if success else 65)
        if kind == "close-eintr":
            assert target["errors"] == 1
        if not success:
            if kind == "root-barrier":
                assert not observation["model"]["selector"]["root_barrier"]
            blocked, _ = session.send({"op": "batch", "commands": [command]})
            assert blocked["error"]["tag"] == "busy"
            if kind != "root-barrier":
                failed_call = next(event for event in observation["events"] if event["kind"] == "call_before" and
                    event["call"] == call and event["role"] == role and event["occurrence"] == occurrence)
                description = failed_call["operands"]["description"]
                closes = [event for event in observation["events"] if event["kind"] == "call_before" and
                          event["call"] == "close" and event["operands"]["description"] == description]
                assert len(closes) == 1, (kind, "writer close count", len(closes))
        closed, _ = session.send({"op": "close"})
        assert closed["result"] == {}
        return session.finish()
    finally:
        if session.process.poll() is None:
            session.process.kill()
            session.process.wait(timeout=30)


def run_cursor_expiry_priority() -> int:
    session = Session()
    try:
        maximum = 9007199254740991
        command = session.setup(cursor_handles=1, cursor_lifetime=maximum)
        session.send({"op": "batch", "commands": [command, command]})
        pin = "e" * 32
        pinned, _ = session.send({"op": "pin", "pin": pin})
        assert pinned["decision"] == "ok"
        page = {"op": "page", "pin": pin, "collection": "rows", "caller": "founder",
                "filter": {}, "limit": 1, "byte_budget": 1048576}
        first, _ = session.send(page)
        assert "next_cursor" in first["result"]
        clock, _ = session.send({"op": "clock", "clock_ms": 0, "monotonic_ms": maximum - 1})
        assert clock["result"]["expired_cursors"] == 0
        refused, _ = session.send(page)
        assert refused["error"] == {"tag": "overflow", "field": "cursor_expiry"}, refused
        session.send({"op": "close"})
        return session.finish()
    finally:
        if session.process.poll() is None:
            session.process.kill()
            session.process.wait(timeout=30)


def run_next_root_failure() -> int:
    session = Session()
    try:
        command = session.setup()
        base, _ = session.send({"op": "batch", "commands": [command]})
        snapshot = base["result"]["snapshot"]
        observation, _ = session.send({"op": "observe"})
        attempts = next(count["attempts"] for count in observation["result"]["counts"]
                        if count["call"] == "sync_directory" and count["role"] == "root")
        ticket = "a" * 32
        accepted, _ = session.send({"op": "enqueue", "ticket": ticket, "command": command})
        assert accepted["decision"] == "pending"
        installed, _ = session.send({"op": "faults", "script": [{"call": "sync_directory",
            "role": "root", "occurrence": attempts + 1, "result": {"errno": 5}}]})
        assert installed["result"] == {"installed": 1}
        drained, _ = session.send({"op": "drain"})
        assert drained["result"] == {"settled": [{"ticket": ticket,
            "result": {"error": {"tag": "stopped", "status": "indeterminate"}}}],
            "snapshot": snapshot}, drained
        closed, _ = session.send({"op": "close"})
        assert closed["result"] == {}
        return session.finish()
    finally:
        if session.process.poll() is None:
            session.process.kill()
            session.process.wait(timeout=30)


def run_unkeyed_completion() -> int:
    session = Session()
    try:
        command = session.setup()
        cut, _ = session.send({"op": "cut", "hook": "completion.released", "occurrence": 1})
        assert cut["result"] == {"installed": True}
        stopped, _ = session.send({"op": "batch", "commands": [command]})
        assert stopped["decision"] == "pending", stopped
        pending = stopped["stopped"]["pending"]
        assert pending == {"op": "batch", "accepted": [], "command_index": 0}
        continued, _ = session.send({"op": "continue", "stop_id": stopped["stopped"]["stop_id"]})
        assert continued["result"]["response"]["result"]["snapshot"]["generation"] == 1
        closed, _ = session.send({"op": "close"})
        assert closed["result"] == {}
        return session.finish()
    finally:
        if session.process.poll() is None:
            session.process.kill()
            session.process.wait(timeout=30)


def run_failed_drain() -> int:
    session = Session()
    try:
        command = session.setup(batch_commands=2)
        tickets = [digit * 32 for digit in "abc"]
        commands = [command, {**command, "statement": " "}, command]
        for ticket, current in zip(tickets, commands, strict=True):
            accepted, _ = session.send({"op": "enqueue", "ticket": ticket, "command": current})
            assert accepted["decision"] == "pending"
        installed, _ = session.send({"op": "faults", "script": [
            {"call": "write", "role": "object_temp", "occurrence": 1, "result": {"errno": 5}}]})
        assert installed["result"] == {"installed": 1}
        drained, _ = session.send({"op": "drain"})
        stopped = {"error": {"tag": "stopped", "status": "known_not_committed"}}
        invalid = {"error": {"tag": "invalid"}}
        assert drained["decision"] == "ok"
        assert drained["result"]["settled"] == [
            {"ticket": tickets[0], "result": stopped}, {"ticket": tickets[1], "result": invalid}]
        assert drained["result"]["snapshot"]["generation"] == 0
        assert drained["result"]["snapshot"]["last_operation"] == 0
        for ticket, expected in zip(tickets[:2], [stopped, invalid], strict=True):
            completion, _ = session.send({"op": "completion", "ticket": ticket})
            assert completion["result"] == {"ticket": ticket, "result": expected}
        waiting, _ = session.send({"op": "completion", "ticket": tickets[2]})
        assert waiting["decision"] == "pending"
        refused, _ = session.send({"op": "drain"})
        assert refused["result"]["settled"] == [{"ticket": tickets[2],
            "result": {"error": {"tag": "unavailable"}}}]
        closed, _ = session.send({"op": "close"})
        assert closed["result"] == {}
        return session.finish()
    finally:
        if session.process.poll() is None:
            session.process.kill()
            session.process.wait(timeout=30)


def main() -> None:
    started = time.monotonic()
    frames = run_cut(False) + run_cut(True) + run_queued(False) + run_queued(True)
    frames += run_unkeyed_completion() + run_next_root_failure() + run_failed_drain()
    frames += run_cursor_expiry_priority()
    baseline_frames, barrier = fault_baseline()
    frames += baseline_frames
    for kind in ["short", "eintr64", "eintr65", "zero", "io-secondary", "close-eintr", "root-barrier"]:
        frames += run_fault(kind, barrier)
    print(f"store-handoff: sessions=16 frames={frames} failures=0 wall={time.monotonic() - started:.3f}s")


def reopen_one(resolved_mode: str, assert_updated: bool, next_state: str = "queued") -> dict:
    session = Session()
    try:
        session.setup()
        snapshot = {"store_id": "0" * 32, "generation": 0, "last_operation": 0,
                    "catalog_revision": 0}
        def context(route: str, body: dict) -> dict:
            empty = session.stage(b"")
            captures = session.stage(b"{}")
            body_ref = session.stage(canonical(body))
            content = session.stage(canonical({"format": "fvapi.store.v1", "version": 1,
                "requires": [], "kind": "request-content", "payload": {"caller_id": "founder",
                "route": route, "body_mode": "json", "captures": captures, "query": empty,
                "body": body_ref}}), "request-content")
            return {"actor": {"caller_id": "founder", "principal": "principal",
                "credential_id": "key", "scope": empty, "policy": empty},
                "received_ms": 0, "content": content}
        def apply(command: dict) -> dict:
            nonlocal snapshot
            response, _ = session.send({"op": "batch", "commands": [command]})
            snapshot = response["result"]["snapshot"]
            return response["result"]["results"][0]
        def miss(key: str) -> dict:
            basis = {"store_id": snapshot["store_id"], "generation": snapshot["generation"],
                "operation": snapshot["last_operation"], "decision_operation": snapshot["last_operation"],
                "catalog_revision": snapshot["catalog_revision"]}
            return apply({"type": "lookup-miss", "keys": {"spec_id": key}, "basis": basis,
                "expected_catalog_revision": 0, "context": context("lookup", {"spec_id": key})})
        first = miss("a")["result"]["row"]["payload"]
        old = miss("a")["result"]["row"]["payload"]
        action = "decline" if resolved_mode == "none" else "resolve"
        ctx = context(action, {"row": old["id"]})
        close = {"type": "row-update", "context": ctx, "row": old["id"],
            "expected_revision": old["revision"], "action": action, "state": "declined", "reason": "closed"}
        if resolved_mode != "none":
            audit = {**ctx["actor"], "route": action, "received_ms": 0, "status": 200,
                "outcome": "row_updated", "retention": "retained", "content": ctx["content"]}
            raw = canonical({"format": "fvapi.store.v1", "version": 1, "requires": [],
                             "kind": "request-record", "payload": audit})
            close["resolved"] = {"statement": "independent", "request": {"kind": "request-record",
                "sha256": hashlib.sha256(raw).hexdigest(), "bytes": len(raw)}}
        closed = apply(close)
        if "error" in closed:
            session.finish()
            return {"mode": resolved_mode, "close": closed}
        closed_row = closed["result"]["row"]["payload"]
        miss("b")
        miss("b")
        before = snapshot
        reopen = {"type": "row-update", "context": context("claim", {"row": first["id"]}),
            "row": first["id"], "expected_revision": closed_row["revision"],
            "action": "claim", "state": next_state}
        if resolved_mode == "retained":
            reopen["resolved"] = closed_row["resolved"]
        outcome = apply(reopen)
        if assert_updated:
            assert outcome.get("result", {}).get("tag") == "updated", (resolved_mode, outcome)
            assert snapshot["generation"] == before["generation"] + 1
            assert snapshot["last_operation"] == before["last_operation"] + 1
        result = {"mode": resolved_mode, "state": next_state, "before": before,
                  "outcome": outcome, "after": snapshot}
        session.send({"op": "close"})
        session.finish()
        return result
    finally:
        if session.process.poll() is None:
            session.process.kill()
            session.process.wait(timeout=30)


def reopen_probe(assert_updated: bool = False) -> None:
    results = [reopen_one(mode, assert_updated, state)
               for mode in ["none", "retained", "omitted"] for state in ["queued", "being_proved"]]
    print(canonical(results).decode())


def stage_profile(session: Session, caller: str, kernels: list[str] | None = None) -> dict:
    build, runtime, executable, source = (session.stage(bytes([n])) for n in range(1, 5))
    targets = ["A", "B"]
    raw_base = {"version": 2, "runtime": {"sha256": runtime["sha256"]},
        "kernels": [{"name": name} for name in (kernels or [])],
        "comparator": {"sha256": executable["sha256"], "source_sha256": source["sha256"],
                       "targets": targets}}
    profile_id = "sha256:" + hashlib.sha256(canonical(raw_base)).hexdigest()
    raw = session.stage(canonical({**raw_base, "id": profile_id}))
    target_bytes = session.stage(canonical({"format": "fvapi.comparator-targets.v1",
                                           "version": 1, "targets": targets}))
    execution = session.stage(canonical({"format": "fvapi.execution-identity.v1", "version": 1,
        "profile_id": profile_id, "build": {"label": "build", "binary": build},
        "runtime": runtime, "comparator": {"label": "comparator", "executable": executable,
                                            "source": source, "targets": targets}}))
    def typed(format_name: str, blob: dict) -> dict:
        return {"format": format_name, "version": 1, "blob": blob}
    payload = {"caller_id": caller, "profile_id": profile_id,
        "profile": typed("fvapi.verification-profile", raw),
        "execution": typed("fvapi.execution-identity.v1", execution),
        "build": {"label": "build", "binary": build, "runtime": runtime},
        "comparator": {"label": "comparator", "executable": executable, "source": source,
            "targets": typed("fvapi.comparator-targets.v1", target_bytes)}, "recorded_ms": 0}
    return session.stage(canonical({"format": "fvapi.store.v1", "version": 1,
        "requires": [], "kind": "verification-profile", "payload": payload}), "verification-profile")


def founder_probe() -> None:
    session = Session()
    try:
        session.setup()
        reference = stage_profile(session, "other")
        response, _ = session.send({"op": "batch", "commands": [
            {"type": "provision", "caller_id": "founder", "record": reference}]})
        observation: dict = {"outcome": response["result"]["results"][0]}
        exported, blobs = session.send({"op": "export"})
        for node in exported["result"]["fixture"]["nodes"]:
            if node["kind"] == "regular" and node["path"].startswith("records/"):
                envelope = json.loads(blobs[node["data"]])
                if envelope["kind"] == "generation":
                    observation["generation_caller"] = envelope["payload"]["caller_id"]
                elif envelope["kind"] == "verification-profile":
                    observation["profile_caller"] = envelope["payload"]["caller_id"]
        print(canonical(observation).decode())
        session.send({"op": "close"})
        session.finish()
    finally:
        if session.process.poll() is None:
            session.process.kill()
            session.process.wait(timeout=30)


if __name__ == "__main__":
    if sys.argv[1:] == ["--probe-founder"]:
        founder_probe()
    elif sys.argv[1:] == ["--probe-reopen"]:
        reopen_probe()
    elif sys.argv[1:] == ["--reopen-regression"]:
        reopen_probe(True)
    else:
        main()
