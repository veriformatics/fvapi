#!/usr/bin/env python3
"""Package-boundary codec/counter checks; store-runtime capabilities are not graded here."""

from __future__ import annotations

import hashlib
import json
import subprocess
import sys
import time
from pathlib import Path

MAX = 9007199254740991
ROOT = Path(__file__).resolve().parents[3]
EXE = ROOT / ".lake/build/bin/fvapi"


def canonical(value: object) -> bytes:
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode()


def frame(value: dict[str, object]) -> bytes:
    header = canonical(value)
    return str(len(header)).encode() + b"\n" + header + b"0\n"


def frames(data: bytes) -> list[dict[str, object]]:
    result: list[dict[str, object]] = []
    position = 0
    while position < len(data):
        line_end = data.index(b"\n", position)
        size = int(data[position:line_end])
        position = line_end + 1
        raw = data[position:position + size]
        position += size
        value = json.loads(raw)
        if not isinstance(value, dict) or raw != canonical(value):
            raise AssertionError("response header is not a canonical object")
        line_end = data.index(b"\n", position)
        count = int(data[position:line_end])
        position = line_end + 1
        metadata = value.get("blobs")
        if not isinstance(metadata, list) or len(metadata) != count:
            raise AssertionError("response attachment count")
        for meta in metadata:
            line_end = data.index(b"\n", position)
            attachment_id, length = data[position:line_end].decode().split(" ")
            position = line_end + 1
            size = int(length)
            raw = data[position:position + size]
            position += size
            if len(raw) != size or meta != {"id": attachment_id, "bytes": size,
                    "sha256": hashlib.sha256(raw).hexdigest()}:
                raise AssertionError("response attachment bytes or identity")
        result.append(value)
    return result


class Checks:
    def __init__(self) -> None:
        self.total = 0
        self.failures = 0
        self.timings: list[tuple[float, str]] = []

    def run(self, name: str, args: list[str], body: bytes, code: int,
            expected: object | None = None, framed: bool = False) -> None:
        self.total += 1
        started = time.monotonic()
        result = subprocess.run([str(EXE), "dev", "store", *args], input=body,
                                capture_output=True, timeout=30, check=False)
        self.timings.append((time.monotonic() - started, name))
        problem = ""
        if result.returncode != code:
            problem = f"exit {result.returncode}, expected {code}"
        elif expected is not None:
            try:
                actual = frames(result.stdout) if framed else json.loads(result.stdout)
                if actual != expected:
                    problem = f"output {actual!r}, expected {expected!r}"
            except (ValueError, AssertionError) as error:
                problem = str(error)
        elif code != 0 and result.stdout:
            problem = "misuse emitted a fabricated decided outcome"
        if problem:
            self.failures += 1
            print(f"store-driver: {name}: FAIL {problem}", file=sys.stderr)


def runtime_session(checks: Checks, backend: str = "pure") -> None:
    packets: list[bytes] = []
    labels: list[str] = []
    sequence = 1
    stage_expectations: dict[int, dict[str, object]] = {}

    def send(label: str, value: dict[str, object], raw: bytes | None = None,
             kind: str | None = None) -> None:
        nonlocal sequence
        if raw is None:
            packets.append(frame(value))
        else:
            attachment_id = f"{sequence:032x}"
            sequence += 1
            meta = {"id": attachment_id, "bytes": len(raw),
                    "sha256": hashlib.sha256(raw).hexdigest()}
            value = {**value, "id": attachment_id, "blobs": [meta]}
            encoded = canonical(value)
            packets.append(str(len(encoded)).encode() + b"\n" + encoded + b"1\n" +
                           f"{attachment_id} {len(raw)}\n".encode() + raw)
            reference: dict[str, object] = {"bytes": len(raw), "sha256": meta["sha256"]}
            if kind is not None:
                reference["kind"] = kind
            stage_expectations[len(labels)] = reference
        labels.append(label)

    def blob(raw: bytes) -> dict[str, object]:
        send("stage_blob", {"op": "stage", "class": "blob", "blobs": []}, raw)
        return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest()}

    def record(kind: str, payload: dict[str, object]) -> dict[str, object]:
        raw = canonical({"format": "fvapi.store.v1", "kind": kind, "version": 1,
                         "requires": [], "payload": payload})
        send("stage_record", {"op": "stage", "class": "record", "kind": kind, "blobs": []},
             raw, kind)
        return {"kind": kind, "bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest()}

    limits: dict[str, object] = {"queue_commands": 32, "queue_retained_bytes": 4194304,
        "queue_reply_bytes": 4194304, "batch_commands": 8, "batch_retained_bytes": 4194304,
        "cursor_handles": 8, "cursor_bytes": 4194304, "pinned_bytes": 4194304,
        "reply_bytes": 4194304, "tail_operations": 4, "tail_bytes": 4194304,
        "cursor_lifetime_ms": 1000}
    send("mandatory_configure", {"op": "init", "store_id": "0" * 32,
                                "founder": "founder", "blobs": []})
    send("configure", {"op": "configure", "clock_ms": 0, "monotonic_ms": 0,
        "entropy": {"ids": [{"bytes": digit * 32} for digit in
                            ("abcdef" if backend == "pure" else "bcdef")],
                    "cursors": [{"bytes": digit * 32} for digit in "2" * 9 + "3456789"],
                    "temporaries": [{"bytes": f"{number:032x}"} for number in range(1, 257)],
                    "instances": [{"bytes": "1" * 32}]},
        "owner_policy": {"kind": "structural-test-v1", "allow": True}, "limits": limits,
        "filesystem": "rename-noreplace",
        "observation_limits": {"events": 65536, "bytes": 16777216, "windows": 65536},
        "blobs": []})
    send("init", {"op": "init", "store_id": "0" * 32, "founder": "founder", "blobs": []})
    empty = blob(b"")
    captures = blob(b"{}")
    actor = {"caller_id": "founder", "principal": "principal", "credential_id": "credential",
             "scope": empty, "policy": empty}

    def context(route: str, body: dict[str, object]) -> dict[str, object]:
        body_ref = blob(canonical(body))
        content = record("request-content", {"caller_id": "founder", "route": route,
            "body_mode": "json", "captures": captures, "query": empty, "body": body_ref})
        return {"actor": actor, "received_ms": 0, "content": content}

    request_context = context("request", {"statement": "synthetic", "idempotency_key": "key"})
    request: dict[str, object] = {"type": "request", "statement": "synthetic",
        "idempotency_key": "key", "context": request_context}
    if backend == "pure":
        send("apply_inert", {"op": "apply", "command": request, "blobs": []})
    send("create_replay", {"op": "batch", "commands": [request, request], "blobs": []})
    old_pin = "0" * 31 + "1"
    new_pin = "0" * 31 + "2"
    send("pin_old", {"op": "pin", "pin": old_pin, "blobs": []})
    mismatch = {**request, "statement": "other", "context": context("request", {
        "statement": "other", "idempotency_key": "key"})}
    send("mismatch_no_generation", {"op": "batch", "commands": [mismatch,
        {"type": "noop", "caller_id": "founder"}], "blobs": []})
    keys: dict[str, object] = {"artifact_sha256": "a" * 64}
    miss: dict[str, object] = {"type": "lookup-miss", "keys": keys,
        "context": context("lookup", keys), "expected_catalog_revision": 0,
        "basis": {"store_id": "0" * 32, "generation": 1, "operation": 2,
                  "decision_operation": 2, "catalog_revision": 0}}
    send("miss_new", {"op": "batch", "commands": [miss], "blobs": []})
    coalesce = {**miss, "basis": {"store_id": "0" * 32, "generation": 2, "operation": 3,
                                  "decision_operation": 3, "catalog_revision": 0}}
    send("miss_coalesce", {"op": "batch", "commands": [coalesce], "blobs": []})
    send("old_rows", {"op": "read", "pin": old_pin, "collection": "rows",
                      "caller": "founder", "filter": {}, "blobs": []})
    send("pin_new", {"op": "pin", "pin": new_pin, "blobs": []})
    first_rows: dict[str, object] = {"op": "page", "pin": new_pin, "collection": "rows",
        "caller": "founder", "filter": {}, "limit": 1, "byte_budget": 1048576, "blobs": []}
    send("new_rows", first_rows)
    send("cursor_collision", first_rows)
    send("cursor_after_failure", first_rows)
    send("release_new", {"op": "release", "pin": new_pin, "blobs": []})
    continuation: dict[str, object] = {"op": "page", "cursor": "2" * 32,
        "collection": "rows", "caller": "founder", "filter": {}, "limit": 100,
        "byte_budget": 1048576, "blobs": []}
    send("cursor_foreign", {**continuation, "caller": "another"})
    send("cursor_survives_release", continuation)
    send("cursor_retry", continuation)
    send("pin_released", {"op": "read", "pin": new_pin, "collection": "rows",
        "caller": "founder", "filter": {}, "blobs": []})
    send("selected_object", {"op": "read-object", "pin": old_pin,
                              "reference": request_context["content"], "blobs": []})
    orphan = blob(b"orphan not selected by an authority effect")
    send("orphan_object", {"op": "read-object", "pin": old_pin,
                            "reference": orphan, "blobs": []})
    send("expire", {"op": "clock", "clock_ms": 0, "monotonic_ms": 1000, "blobs": []})
    send("cursor_expired", continuation)
    send("observe", {"op": "observe", "blobs": []})
    send("export", {"op": "export", "blobs": []})
    send("close", {"op": "close", "blobs": []})
    send("closed", {"op": "close", "blobs": []})
    started = time.monotonic()
    result = subprocess.run([str(EXE), "dev", "store", "run", "--backend", backend],
        input=b"".join(packets), capture_output=True, timeout=60, check=False)
    checks.timings.append((time.monotonic() - started, f"{backend}_session"))

    def check(name: str, condition: bool) -> None:
        checks.total += 1
        if not condition:
            checks.failures += 1
            print(f"store-driver: {name}: FAIL", file=sys.stderr)

    check(f"{backend}_session_exit", result.returncode == 0)
    if result.returncode != 0:
        print(f"store-driver: {backend}: exit={result.returncode} "
              f"stderr={result.stderr.decode(errors='replace')}", file=sys.stderr)
    try:
        responses = frames(result.stdout)
    except (ValueError, AssertionError) as error:
        check(f"pure_session_frames {error}", False)
        return
    check("pure_session_frame_count", len(responses) == len(labels))
    if len(responses) != len(labels):
        return
    by_label = {label: response for label, response in zip(labels, responses, strict=True)}
    check("mandatory_configure", by_label["mandatory_configure"].get("error") == {"tag": "invalid"})
    check("configure_result", by_label["configure"].get("result") == {})
    expected_init = {"store_id": "0" * 32, "generation": 0, "last_operation": 0,
        "last_request": 0, "last_answer": 0, "last_change_seq": 0, "catalog_revision": 0}
    check("init_summary", by_label["init"].get("result") == expected_init)
    for index, expected in stage_expectations.items():
        check(f"stage_reference_{index}", responses[index].get("result") == {"reference": expected})
    # These assertions deliberately follow the public response, not implementation traces/indexes.
    actual = json.loads(canonical(by_label))
    if backend == "pure":
        applied = actual["apply_inert"]["result"]
        check("apply_proposal", applied["outcome"]["result"]["row"]["payload"]["id"] == "a" * 32 and
              applied["snapshot"]["generation"] == 0 and applied["snapshot"]["last_operation"] == 1)
    created = actual["create_replay"]["result"]
    check("created_replay_identity", created["results"][0]["result"]["tag"] == "created" and
          created["results"][1]["result"]["tag"] == "replay" and
          all(row["result"]["row"]["payload"]["id"] == "b" * 32 for row in created["results"]))
    check("created_replay_counters", created["snapshot"] == {**expected_init, "generation": 1,
          "last_operation": 2, "last_request": 2, "last_change_seq": 1})
    rejected = actual["mismatch_no_generation"]["result"]
    check("mismatch_identity", rejected["results"][0] == {"error": {"tag": "idempotency_mismatch"}}
          and rejected["results"][1] == {"result": {"tag": "noop"}} and
          rejected["snapshot"] == created["snapshot"] and rejected["effects"] == [])
    first_miss = actual["miss_new"]["result"]
    first_row = first_miss["results"][0]["result"]["row"]["payload"]
    first_answer = first_miss["results"][0]["result"]["answer"]["payload"]
    check("miss_allocation_order", first_row["id"] == "c" * 32 and first_answer["id"] == "d" * 32)
    next_miss = actual["miss_coalesce"]["result"]
    next_row = next_miss["results"][0]["result"]["row"]["payload"]
    check("miss_coalesced_revision", next_row["id"] == first_row["id"] and
          next_row["count"] == 2 and next_row["revision"] == 2 and next_row["seq"] == 3 and
          next_row["origin"] == first_row["origin"])
    check("miss_coalesced_counters", next_miss["snapshot"] == {**expected_init, "generation": 3,
          "last_operation": 4, "last_request": 4, "last_answer": 2, "last_change_seq": 3})
    old_rows = actual["old_rows"]["result"]
    new_rows = actual["new_rows"]["result"]
    check("pin_fixes_generation", old_rows["total"] == 1 and
          old_rows["snapshot"]["generation"] == 1 and new_rows["total"] == 2 and
          new_rows["snapshot"]["generation"] == 3)
    check("collection_sequence_no_entropy", old_rows["collection_id"] == f"{1:032x}" and
          new_rows["collection_id"] == f"{2:032x}" and new_rows["next_cursor"] == "2" * 32)
    continued = actual["cursor_survives_release"]["result"]
    check("cursor_independent_pin", continued["total"] == 2 and continued["position"] == 1 and
          continued["collection_id"] == new_rows["collection_id"] and
          continued["items"][0]["payload"]["id"] == "c" * 32 and
          "next_cursor" not in continued)
    check("cursor_retry_immutable", actual["cursor_retry"]["result"] == continued)
    check("cursor_collision_exhausted", actual["cursor_collision"]["error"] ==
          {"tag": "collision_exhausted"})
    recovered_cursor = actual["cursor_after_failure"].get("result", {})
    check("cursor_failure_consumes_fact_prefix", recovered_cursor.get("next_cursor") == "3" * 32 and
          recovered_cursor.get("collection_id") == f"{3:032x}")
    check("cursor_foreign_invalid", actual["cursor_foreign"]["error"] == {"tag": "invalid"})
    check("released_pin_closed", actual["pin_released"]["error"] == {"tag": "closed"})
    check("selected_read_attachment", actual["selected_object"]["decision"] == "ok" and
          len(actual["selected_object"]["blobs"]) == 1)
    check("orphan_read_guard", actual["orphan_object"]["error"] == {"tag": "caller_reference"})
    check("cursor_fixed_expiry", actual["expire"]["result"]["expired_cursors"] == 2 and
          actual["cursor_expired"]["error"] == {"tag": "invalid"})
    observation = actual["observe"]["result"]
    check("observation_backend", ("model" in observation) == (backend == "model"))
    if backend == "model":
        check("observation_native_attempt_controls", any(count["call"] == "replace_current" and
              count["role"] == "current_temp" and count["ok"] == 3
              for count in observation["counts"]))
    fixture = actual["export"]["result"]["fixture"]
    paths = [node["path"] for node in fixture["nodes"]]
    check("export_selected_control", paths.count("CURRENT") == 1 and
          paths.count("LOCK") == 1 and len(paths) == len(set(paths)))
    orphan_hash = str(orphan["sha256"])
    orphan_path = f"blobs/{orphan_hash[:2]}/{orphan_hash[2:]}"
    check("export_excludes_staged_orphan", orphan_path not in paths)
    check("close_settles", actual["close"]["result"] == {} and
          actual["closed"]["error"] == {"tag": "closed"})


def queue_sessions(checks: Checks) -> None:
    limits: dict[str, object] = {"queue_commands": 2, "queue_retained_bytes": 4194304,
        "queue_reply_bytes": 4194304, "batch_commands": 1, "batch_retained_bytes": 4194304,
        "cursor_handles": 8, "cursor_bytes": 4194304, "pinned_bytes": 4194304,
        "reply_bytes": 4194304, "tail_operations": 4, "tail_bytes": 4194304,
        "cursor_lifetime_ms": 1000}
    configure: dict[str, object] = {"op": "configure", "clock_ms": 0, "monotonic_ms": 0,
        "entropy": {"ids": [], "cursors": [], "temporaries": [],
                    "instances": [{"bytes": "1" * 32}]},
        "owner_policy": {"kind": "structural-test-v1", "allow": True}, "limits": limits,
        "filesystem": "rename-noreplace",
        "observation_limits": {"events": 65536, "bytes": 16777216, "windows": 65536},
        "blobs": []}
    init: dict[str, object] = {"op": "init", "store_id": "0" * 32,
                               "founder": "founder", "blobs": []}
    for label, candidate in [("hex", "A" * 32), ("width", "1" * 31)]:
        malformed = {**configure, "entropy": {"ids": [{"bytes": candidate}], "cursors": [],
                     "temporaries": [], "instances": []}}
        checks.run(f"entropy_event_{label}_usage", ["run", "--backend", "model"],
                   frame(malformed), 2)
    malformed_import: dict[str, object] = {"op": "import", "nodes": [
        {"path": "records/aa", "kind": "directory"},
        {"path": "records", "kind": "directory"},
        {"path": "blobs", "kind": "directory"}], "acknowledgments": [], "blobs": []}
    checks.run("import_parent_after_child_usage", ["run", "--backend", "model"],
               frame(malformed_import), 2)
    noop: dict[str, object] = {"type": "noop", "caller_id": "founder"}
    tickets = [f"{number:032x}" for number in range(1, 5)]

    def enqueue(ticket: str, cancelled: bool = False) -> dict[str, object]:
        return {"op": "enqueue", "ticket": ticket, "command": noop,
                "cancelled": cancelled, "blobs": []}

    def ticket_op(op: str, ticket: str) -> dict[str, object]:
        return {"op": op, "ticket": ticket, "blobs": []}

    def run(name: str, profile: dict[str, object], commands: list[dict[str, object]]) -> list:
        started = time.monotonic()
        result = subprocess.run([str(EXE), "dev", "store", "run", "--backend", "pure"],
            input=b"".join(frame(value) for value in [{**configure, "limits": profile}, init,
                                                     *commands]),
            capture_output=True, timeout=30, check=False)
        checks.timings.append((time.monotonic() - started, name))
        checks.total += 1
        if result.returncode != 0:
            checks.failures += 1
            print(f"store-driver: {name}: FAIL exit={result.returncode} "
                  f"stderr={result.stderr.decode(errors='replace')}", file=sys.stderr)
            return []
        return frames(result.stdout)[2:]

    def check(name: str, condition: bool) -> None:
        checks.total += 1
        if not condition:
            checks.failures += 1
            print(f"store-driver: {name}: FAIL", file=sys.stderr)

    commands: list[dict[str, object]] = [enqueue(tickets[3], True), enqueue(tickets[0]),
        enqueue(tickets[1]),
        enqueue(tickets[2]), ticket_op("completion", tickets[0]),
        ticket_op("release-completion", tickets[0]), ticket_op("cancel", tickets[0]),
        {"op": "drain", "blobs": []}, ticket_op("completion", tickets[0]),
        ticket_op("completion", tickets[0]), enqueue(tickets[2]),
        {"op": "drain", "blobs": []}, ticket_op("release-completion", tickets[0]),
        ticket_op("completion", tickets[0]), {"op": "close", "blobs": []}]
    replies = run("queue_session", limits, commands)
    if len(replies) == len(commands):
        check("queue_cancel_before_accept", replies[0].get("result") ==
              {"state": "cancelled_before_accept"})
        check("queue_accept_pending", replies[1].get("decision") == "pending" and
              replies[2].get("decision") == "pending")
        check("queue_count_bound", replies[3].get("error") ==
              {"tag": "busy", "resource": "queue_commands"})
        check("queue_pending_completion", replies[4].get("decision") == "pending")
        check("queue_pending_release_invalid", replies[5].get("error") == {"tag": "invalid"})
        check("queue_cancel_retains_work", replies[6].get("result") ==
              {"state": "detached_accepted"} and
              replies[7]["result"]["settled"] == [{"ticket": tickets[0],
                  "result": {"result": {"tag": "noop"}}}])
        check("queue_completion_repeat", replies[8].get("result") == replies[9].get("result"))
        check("queue_terminal_releases_capacity", replies[10].get("decision") == "pending")
        check("queue_fifo_prefix", replies[11]["result"]["settled"] == [{"ticket": tickets[1],
              "result": {"result": {"tag": "noop"}}}])
        check("queue_completion_release", replies[12].get("result") == {} and
              replies[13].get("error") == {"tag": "invalid"})
        check("queue_close_drains", replies[14].get("result") == {})
    pressure = [
        ("queue_reply_bound", {**limits, "queue_reply_bytes": 1}, "queue_reply_bytes"),
        ("driver_reply_bound", {**limits, "reply_bytes": 1}, "driver_reply"),
        ("batch_retained_bound", {**limits, "batch_retained_bytes": 1}, "batch_retained_bytes")]
    for name, profile, resource in pressure:
        reply = run(name, profile, [enqueue(tickets[0])])
        if reply:
            check(name, reply[0].get("error") == {"tag": "busy", "resource": resource})


def main() -> int:
    checks = Checks()
    binary = b"\x00\xff\n"
    binary_hash = hashlib.sha256(binary).hexdigest()
    checks.run("blob_binary", ["codec", "blob", binary_hash, "3"], binary, 0,
               {"ok": {"bytes": 3, "sha256": binary_hash}})
    empty_hash = hashlib.sha256(b"").hexdigest()
    checks.run("blob_empty", ["codec", "blob", empty_hash, "0"], b"", 0,
               {"ok": {"bytes": 0, "sha256": empty_hash}})
    checks.run("blob_length", ["codec", "blob", binary_hash, "2"], binary, 0,
               {"error": {"tag": "corrupt", "stage": "length"}})
    checks.run("blob_digest", ["codec", "blob", "0" * 64, "3"], binary, 0,
               {"error": {"tag": "corrupt", "stage": "digest"}})
    checks.run("blob_reference_invocation_usage", ["codec", "blob", "g" * 64, "3"], binary, 2)
    checks.run("blob_decimal_usage", ["codec", "blob", binary_hash, "03"], binary, 2)
    checks.run("blob_hash_invocation_usage", ["codec", "blob", "A" * 64, "0"], b"", 2)
    checks.run("blob_size_invocation_usage", ["codec", "blob", "0" * 64, str(MAX + 1)], b"", 2)
    current = {"format": "fvapi.store.current.v1", "number": 0,
               "generation": {"kind": "generation", "bytes": 1, "sha256": "0" * 64}}
    checks.run("current", ["codec", "current"], canonical(current), 0, {"ok": current})
    checks.run("current_noncanonical", ["codec", "current"], canonical(current) + b"\n", 0,
               {"error": {"tag": "corrupt", "stage": "current"}})
    checks.run("current_format", ["codec", "current"], canonical({**current, "format": "new"}),
               0, {"error": {"tag": "corrupt", "stage": "current"}})
    source = b"synthetic independent challenge"
    source_hash = hashlib.sha256(source).hexdigest()
    payload = {"caller_id": "founder", "format": "synthetic.challenge.v1", "version": 1,
               "challenge": {"bytes": 3, "sha256": binary_hash},
               "expected_source": {"bytes": len(source), "sha256": source_hash},
               "snapshot_sha256": source_hash, "provenance": "founder_provisioned",
               "provisioned_ms": 0}
    record = {"format": "fvapi.store.v1", "kind": "challenge", "version": 1,
              "requires": [], "payload": payload}
    encoded = canonical(record)
    checks.run("record", ["codec", "record", "challenge"], encoded, 0, {"ok": payload})
    checks.run("record_ref", ["codec", "record", "challenge", "--ref",
                             hashlib.sha256(encoded).hexdigest(), str(len(encoded))],
               encoded, 0, {"ok": payload})
    checks.run("record_noncanonical", ["codec", "record", "challenge"], encoded + b"\n", 0,
               {"error": {"tag": "corrupt", "stage": "generic_envelope"}})
    checks.run("record_unknown_kind", ["codec", "record", "challenge"],
               canonical({**record, "kind": "future-kind", "payload": {}}), 0,
               {"error": {"tag": "unsupported",
                          "declaration": {"class": "kind", "value": "future-kind"}}})
    checks.run("record_unknown_version", ["codec", "record", "challenge"],
               canonical({**record, "version": 2, "payload": {}}), 0,
               {"error": {"tag": "unsupported",
                          "declaration": {"class": "version", "value": 2}}})
    checks.run("record_generic_before_unsupported", ["codec", "record", "challenge"],
               canonical({**record, "format": "future", "payload": 1}), 0,
               {"error": {"tag": "corrupt", "stage": "generic_envelope"}})
    checks.run("record_payload", ["codec", "record", "challenge"],
               canonical({**record, "payload": {**payload, "extra": True}}), 0,
               {"error": {"tag": "corrupt", "stage": "payload"}})
    checks.run("record_expected_kind", ["codec", "record", "answer"], encoded, 0,
               {"error": {"tag": "corrupt", "stage": "expected_kind"}})
    checks.run("record_kind_usage", ["codec", "record", "future-kind"], encoded, 2)
    first: dict[str, object] = {"op": "counter", "old": MAX - 1, "amount": 1, "blobs": []}
    second: dict[str, object] = {"op": "counter", "old": MAX, "amount": 1, "blobs": []}
    checks.run("counter_frames", ["run", "--backend", "pure"], frame(first) + frame(second), 0,
               [{"op": "counter", "decision": "ok", "result": {"value": MAX}, "blobs": []},
                {"op": "counter", "decision": "error",
                 "error": {"tag": "overflow", "field": "counter"}, "blobs": []}], True)
    checks.run("counter_model_closed", ["run", "--backend", "model"], frame(first), 0,
               [{"op": "counter", "decision": "ok", "result": {"value": MAX}, "blobs": []}],
               True)
    checks.run("counter_extra_usage", ["run", "--backend", "pure"],
               frame({**first, "extra": True}), 2)
    checks.run("frame_short_header", ["run", "--backend", "pure"], b"20\n{}", 2)
    raw = json.dumps(first, sort_keys=True).encode()
    checks.run("frame_noncanonical", ["run", "--backend", "pure"],
               str(len(raw)).encode() + b"\n" + raw + b"0\n", 2)
    checks.run("frame_count", ["run", "--backend", "pure"],
               frame(first)[:-2] + b"1\n", 2)
    checks.run("frame_unknown_op", ["run", "--backend", "pure"],
               frame({"op": "future-op", "blobs": []}), 2)
    checks.run("frame_missing_blobs", ["run", "--backend", "pure"],
               frame({"op": "counter", "old": 0, "amount": 1}), 2)
    checks.run("invocation_root_usage", ["run", "--backend", "pure", "--root", "unused"], b"", 2)
    runtime_session(checks)
    runtime_session(checks, "model")
    queue_sessions(checks)
    elapsed = sum(duration for duration, _ in checks.timings)
    print(f"store-driver: cases={checks.total} failures={checks.failures} wall_sum={elapsed:.3f}s")
    for duration, name in sorted(checks.timings, reverse=True)[:3]:
        print(f"store-driver: slow {name} {duration:.3f}s")
    return int(checks.failures != 0)


if __name__ == "__main__":
    raise SystemExit(main())
