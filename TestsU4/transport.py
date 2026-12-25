"""Driver-v1 byte transport + assertion/evidence plumbing."""

from __future__ import annotations

import contextlib
import os
import select
import shlex
import subprocess
import tempfile
import time
from collections.abc import Callable, Generator
from dataclasses import dataclass, field
from pathlib import Path
from types import TracebackType
from typing import Any, BinaryIO, Literal, Self

from TestsU4.oracle import ID, MAX, canonical, decode_canonical, id128, sha


class Failure(AssertionError):
    pass


class SetupError(Exception):
    pass


class DriverCrash(Exception):
    pass


@contextlib.contextmanager
def diagnostics() -> Generator[BinaryIO, None, None]:
    with tempfile.TemporaryFile() as stream:
        yield stream


def check(condition: Any, message: str) -> None:
    if not condition:
        raise Failure(message)


def same(actual: Any, expected: Any) -> bool:
    if type(actual) is not type(expected):
        return False
    if isinstance(actual, dict):
        return actual.keys() == expected.keys() and all(same(value, expected[key]) for key, value in actual.items())
    if isinstance(actual, (list, tuple)):
        return len(actual) == len(expected) and all(same(a, b) for a, b in zip(actual, expected, strict=True))
    return actual == expected


def equal(actual: Any, expected: Any, label: str = "value") -> None:
    if not same(actual, expected):
        left, right = repr(actual), repr(expected)
        raise Failure(f"{label}: actual={left[:2400]} expected={right[:2400]}")


CALLS = {"open_root", "open_directory", "mkdir", "create_file", "read_file", "stat", "read", "write", "sync_file", "close",
         "publish_rename", "publish_link", "unlink_temp", "replace_current", "sync_directory", "lock", "entropy"}
PLAIN_ERRORS = {"invalid", "caller_reference", "missing_entry", "missing_row", "revision_conflict", "stale_basis",
                "idempotency_mismatch", "duplicate", "owner_rejected", "entropy_unavailable", "collision_exhausted",
                "store_locked", "exists", "closed", "unavailable"}


def str_member(value: Any, choices: set[str]) -> bool:
    return isinstance(value, str) and value in choices


def store_error(value: Any) -> None:
    check(isinstance(value, dict) and isinstance(value.get("tag"), str), "typed Store error record")
    tag = value["tag"]
    keys = {"tag"}
    if tag in PLAIN_ERRORS:
        pass
    elif tag in ("overflow", "busy"):
        field = "field" if tag == "overflow" else "resource"
        keys.add(field)
        check(isinstance(value.get(field), str) and bool(value[field]), "named error discriminator")
    elif tag == "corrupt":
        keys.add("stage")
        check(str_member(value.get("stage"), {"reference", "node", "length", "digest", "generic_envelope", "expected_kind", "payload", "graph", "current"}), "closed corrupt stage")
    elif tag == "unsupported":
        keys.add("declaration")
        d = value.get("declaration")
        check(isinstance(d, dict) and set(d) == {"class", "value"}, "closed unsupported declaration")
        check(str_member(d["class"], {"format", "kind", "version", "feature"}), "unsupported declaration class")
        check((type(d["value"]) is int and 0 <= d["value"] <= MAX) if d["class"] == "version" else isinstance(d["value"], str), "unsupported declaration value type")
    elif tag == "unsupported_filesystem":
        keys.add("profile")
        check(str_member(value.get("profile"), {"rename-noreplace", "link-unlink"}), "qualified filesystem error")
    elif tag == "stopped":
        keys.add("status")
        check(str_member(value.get("status"), {"known_not_committed", "indeterminate"}), "stopped commit identity")
    elif tag == "io":
        keys |= {"operation", "cause"}
        check(str_member(value.get("operation"), CALLS), "logical IO operation")
        check(str_member(value.get("cause"), {"errno", "retryExhausted", "noProgress", "alreadyClosed"}), "IO cause")
        if value["cause"] == "errno":
            keys.add("errno")
            check(type(value.get("errno")) is int and 0 <= value["errno"] <= MAX, "IO errno")
        if "secondary" in value:
            keys.add("secondary")
            secondary = value["secondary"]
            check(isinstance(secondary, dict) and set(secondary) == {"operation", "errno"}, "closed secondary error")
            check(str_member(secondary["operation"], CALLS) and type(secondary["errno"]) is int and 0 <= secondary["errno"] <= MAX, "secondary IO identity")
    else:
        raise Failure(f"undeclared Store error tag {tag!r}")
    equal(set(value), keys, "closed Store error members")


def nested_errors(value: Any) -> None:
    if isinstance(value, dict):
        if "error" in value:
            store_error(value["error"])
        for child in value.values():
            nested_errors(child)
    elif isinstance(value, list):
        for child in value:
            nested_errors(child)


@dataclass
class Reply:
    header: dict[str, Any]
    bodies: dict[str, bytes]

    def ok(self) -> Any:
        equal(self.header.get("decision"), "ok", "decision")
        equal(set(self.header), {"op", "decision", "result", "blobs"}, "ok header members")
        return self.header["result"]

    def err(self, tag: str, **fields: Any) -> dict[str, Any]:
        equal(self.header.get("decision"), "error", "decision")
        equal(set(self.header), {"op", "decision", "error", "blobs"}, "error header members")
        expected = {"tag": tag, **fields}
        equal(self.header["error"], expected, "error")
        return expected


@dataclass
class Evidence:
    invocations: list[dict[str, Any]] = field(default_factory=list)


@dataclass
class Harness:
    driver: Path
    timeout: float = 40.0
    evidence: Evidence = field(default_factory=Evidence)

    def process(self, argv: list[str], data: bytes, *, expected_rc: int = 0) -> bytes:
        command = [str(self.driver), "dev", "store", *argv]
        start = time.monotonic()
        try:
            result = subprocess.run(command, input=data, capture_output=True, timeout=self.timeout, check=False)
        except FileNotFoundError as exc:
            raise SetupError(f"driver not found: {self.driver}") from exc
        except subprocess.TimeoutExpired as exc:
            self.evidence.invocations.append({"command": shlex.join(command), "rc": "timeout", "stdin_sha256": sha(data)})
            raise DriverCrash(f"driver timed out after {self.timeout}s") from exc
        self.evidence.invocations.append({
            "command": shlex.join(command), "rc": result.returncode, "stdin_bytes": len(data), "stdin_sha256": sha(data),
            "stdout_bytes": len(result.stdout), "stdout_sha256": sha(result.stdout),
            "stdout": result.stdout[:500].decode("utf-8", "backslashreplace"),
            "stderr": result.stderr[:1000].decode("utf-8", "backslashreplace"),
            "seconds": round(time.monotonic() - start, 6),
        })
        if result.returncode < 0:
            raise DriverCrash(f"driver signal {-result.returncode}")
        if result.returncode == 70 and expected_rc != 70:
            raise SetupError(f"driver rc70: {result.stderr[:500]!r}")
        equal(result.returncode, expected_rc, "process rc")
        return result.stdout

    def codec(self, argv: list[str], data: bytes) -> dict[str, Any]:
        out = self.process(["codec", *argv], data)
        check(out.endswith(b"\n") and out.count(b"\n") == 1, "codec emits exactly one JSON line")
        try:
            value = decode_canonical(out[:-1])
        except (ValueError, RecursionError) as exc:
            raise Failure(f"codec output is not canonical J1 JSON: {out[:300]!r}") from exc
        check(isinstance(value, dict), "codec result object")
        nested_errors(value)
        return value

    def session(self, backend: str = "model") -> Session:
        return Session(self, backend)


def attachment(ident: str, data: bytes) -> dict[str, Any]:
    return {"id": ident, "bytes": len(data), "sha256": sha(data)}


def frame(header: dict[str, Any], bodies: list[tuple[str, bytes]] | None = None) -> bytes:
    attachments = bodies or []
    header = {**header, "blobs": [attachment(ident, data) for ident, data in attachments]}
    data = canonical(header)
    result = str(len(data)).encode() + b"\n" + data + str(len(attachments)).encode() + b"\n"
    for ident, body in attachments:
        result += ident.encode() + b" " + str(len(body)).encode() + b"\n" + body
    return result


class Session:
    def __init__(self, harness: Harness, backend: str):
        self.harness = harness
        self.command = [str(harness.driver), "dev", "store", "run", "--backend", backend]
        self.resources = contextlib.ExitStack()
        self.stderr = self.resources.enter_context(diagnostics())
        try:
            self.process = subprocess.Popen(self.command, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                            stderr=self.stderr, bufsize=0)
        except FileNotFoundError as exc:
            self.resources.close()
            raise SetupError(f"driver not found: {harness.driver}") from exc
        self.backend = backend
        self.closed = False
        self.input_hash = __import__("hashlib").sha256()
        self.output_hash = __import__("hashlib").sha256()
        self.input_bytes = 0
        self.output_bytes = 0
        self.requests: list[str] = []
        self.responses: list[str] = []
        self.response_frames: list[dict[str, Any]] = []
        self.measurements: dict[str, Any] = {}
        self.start = time.monotonic()
        self.deadline = self.start + harness.timeout
        self.buffer = bytearray()
        self.next_attachment = 900001
        self.last_stop_id = 0
        self.instance_epoch = 0

    def __enter__(self) -> Self:
        return self

    def __exit__(self, exc_type: type[BaseException] | None, _exc: BaseException | None, _tb: TracebackType | None) -> Literal[False]:
        self.finish(assert_rc=exc_type is None)
        return False

    def _read(self, amount: int) -> bytes:
        check(amount >= 0, "nonnegative read")
        while len(self.buffer) < amount:
            remaining = self.deadline - time.monotonic()
            if remaining <= 0:
                raise DriverCrash(f"driver frame timed out after {self.harness.timeout}s")
            assert self.process.stdout is not None
            readable, _, _ = select.select([self.process.stdout], [], [], remaining)
            if not readable:
                raise DriverCrash(f"driver frame timed out after {self.harness.timeout}s")
            data = os.read(self.process.stdout.fileno(), max(4096, min(amount - len(self.buffer), 1048576)))
            if not data:
                rc = self.process.wait(timeout=2)
                if rc < 0:
                    raise DriverCrash(f"driver signal {-rc} before frame")
                if rc == 70:
                    raise SetupError("driver rc70 before complete frame")
                raise Failure(f"driver ended rc={rc} before complete frame; op={self.requests[-1:]}")
            self.buffer.extend(data)
            self.output_hash.update(data)
            self.output_bytes += len(data)
        result = bytes(self.buffer[:amount])
        del self.buffer[:amount]
        return result

    def _line(self, cap: int = 128) -> bytes:
        data = bytearray()
        while True:
            char = self._read(1)
            if char == b"\n":
                return bytes(data)
            data.extend(char)
            check(len(data) <= cap, "framing line bound")

    def _decimal(self, data: bytes, cap: int) -> int:
        check(bool(data) and (data == b"0" or (data[:1] in b"123456789" and data.isdigit())), "canonical frame decimal")
        number = int(data)
        check(number <= cap, f"framing bound {number} <= {cap}")
        return number

    def receive(self) -> Reply:
        size = self._decimal(self._line(), 16777216)
        raw = self._read(size)
        try:
            header = decode_canonical(raw)
        except (ValueError, RecursionError) as exc:
            raise Failure(f"noncanonical response header {raw[:300]!r}") from exc
        check(isinstance(header, dict) and isinstance(header.get("op"), str), "response header object/op")
        decision = header.get("decision")
        if decision == "ok":
            equal(set(header), {"op", "decision", "result", "blobs"}, "closed ok response header")
            check(isinstance(header["result"], dict), "run-op result is an object, never null")
            if header["op"] in {"configure", "close", "release", "release-completion"}:
                equal(header["result"], {}, "exact empty control result")
        elif decision == "error":
            equal(set(header), {"op", "decision", "error", "blobs"}, "closed error response header")
        elif decision == "pending":
            if "stopped" in header:
                paged = isinstance(header.get("observation"), dict) and "transfer" in header["observation"]
                equal(set(header), {"op", "decision", "stopped", "observation", "blobs"}
                      | {"acknowledged_count" if paged else "acknowledged"}, "closed stopped response header")
                if paged:
                    check(type(header["acknowledged_count"]) is int and 0 <= header["acknowledged_count"] <= MAX,
                          "paged stopped acknowledgment count")
                    equal(header["blobs"], [], "paged stopped descriptor carries no raw image bodies")
                stop = header["stopped"]
                check(isinstance(stop, dict), "stopped metadata object")
                equal(set(stop), {"stop_id", "hook", "role", "occurrence", "pending"}, "closed stopped metadata")
                check(type(stop["stop_id"]) is int and 1 <= stop["stop_id"] <= MAX, "positive bounded stop id")
                equal(stop["stop_id"], self.last_stop_id + 1, "run-local stop ids increase from one without reuse")
                self.last_stop_id = stop["stop_id"]
                pending = stop["pending"]
                accepted_field = "accepted_count" if paged else "accepted"
                check(isinstance(pending, dict) and {"op", accepted_field} <= pending.keys()
                      and pending.keys() <= {"op", accepted_field, "ticket", "command_index"}, "closed pending operation metadata")
                equal(pending["op"], header["op"], "pending operation belongs to its triggering frame")
                if paged:
                    check(type(pending["accepted_count"]) is int and 0 <= pending["accepted_count"] <= MAX, "paged accepted count")
                else:
                    check(isinstance(pending["accepted"], list) and all(ID.accepts(ticket) for ticket in pending["accepted"]), "accepted ticket id128 list")
                if "ticket" in pending:
                    check(ID.accepts(pending["ticket"]), "pending ticket id128")
                if "command_index" in pending:
                    check(type(pending["command_index"]) is int and 0 <= pending["command_index"] <= MAX, "zero-based command index")
            else:
                equal(set(header), {"op", "decision", "ticket", "blobs"}, "closed pending response header")
                check(ID.accepts(header["ticket"]), "pending ticket id128")
        else:
            raise Failure("response decision must be ok/error/pending")
        nested_errors(header)
        count = self._decimal(self._line(), 1024)
        metadata = header.get("blobs")
        check(isinstance(metadata, list), "response blobs metadata list")
        equal(len(metadata), count, "attachment count")
        if decision == "error" or ("stopped" not in header and header["op"] not in {"read-object", "observe", "export", "continue", "diagnostic-page"}):
            equal(metadata, [], "non-attachment response has no raw bodies")
        bodies: dict[str, bytes] = {}
        for item in metadata:
            check(isinstance(item, dict), "attachment metadata object")
            equal(set(item), {"id", "bytes", "sha256"}, "attachment metadata fields")
            check(ID.accepts(item["id"]), "attachment id128")
            check(type(item["bytes"]) is int and 0 <= item["bytes"] <= MAX, "attachment natural byte length")
            check(isinstance(item["sha256"], str) and len(item["sha256"]) == 64 and all(char in "0123456789abcdef" for char in item["sha256"]), "attachment sha256")
            line = self._line().split(b" ")
            check(len(line) == 2, "attachment framing fields")
            ident = line[0].decode("ascii")
            equal(ident, item["id"], "attachment identity/order")
            equal(self._decimal(line[1], 9007199254740991), item["bytes"], "attachment length")
            check(ident not in bodies, "distinct attachment ids")
            data = self._read(item["bytes"])
            equal(sha(data), item["sha256"], "attachment digest")
            bodies[ident] = data
        body_bytes = sum(len(data) for data in bodies.values())
        if header["op"] == "diagnostic-page":
            check(size + body_bytes <= 16777216, "complete diagnostic page header + bodies stays within 16MiB")
        self.response_frames.append({"op": header["op"], "header_bytes": size, "attachments": count, "body_bytes": body_bytes})
        self.responses.append(str(header.get("decision")))
        return Reply(header, bodies)

    def send(self, request: dict[str, Any], bodies: list[tuple[str, bytes]] | None = None) -> Reply:
        self.deadline = time.monotonic() + self.harness.timeout
        data = frame(request, bodies)
        self.input_hash.update(data)
        self.input_bytes += len(data)
        self.requests.append(request["op"])
        assert self.process.stdin is not None
        try:
            offset = 0
            while offset < len(data):
                written = self.process.stdin.write(data[offset:])
                check(written is not None and written > 0, "driver stdin progress")
                offset += written
            self.process.stdin.flush()
        except (BrokenPipeError, OSError) as exc:
            rc = self.process.wait(timeout=2)
            if rc < 0:
                raise DriverCrash(f"driver signal {-rc}") from exc
            if rc == 70:
                raise SetupError("driver rc70 before request") from exc
            raise Failure(f"driver refused request {request['op']} rc={rc}") from exc
        reply = self.receive()
        equal(reply.header.get("op"), request["op"], "response op")
        if request["op"] in {"init", "open", "recover"} and reply.header["decision"] == "ok":
            self.instance_epoch += 1
        if request["op"] == "read-object" and reply.header["decision"] == "ok":
            result = reply.header["result"]
            equal(set(result), {"reference", "data"}, "closed read-object result")
            equal(result["reference"], request["reference"], "read-object reference identity")
            check(ID.accepts(result["data"]), "read-object data id128")
            equal(set(reply.bodies), {result["data"]}, "one referenced exact-byte body")
        return reply

    def misuse(self, data: bytes) -> None:
        self.input_hash.update(data)
        self.input_bytes += len(data)
        self.requests.append("<misuse>")
        assert self.process.stdin is not None
        try:
            offset = 0
            while offset < len(data):
                written = self.process.stdin.write(data[offset:])
                check(written is not None and written > 0, "misuse input write progress")
                offset += written
            self.process.stdin.flush()
        except BrokenPipeError:
            pass
        self.process.stdin.close()
        self.process.stdin = None
        rc = self.process.wait(timeout=self.harness.timeout)
        equal(rc, 2, "misuse exits usage2")
        assert self.process.stdout is not None
        extra = self.process.stdout.read() or b""
        self.output_hash.update(extra)
        self.output_bytes += len(extra)
        equal(bytes(self.buffer) + extra, b"", "misuse emits no fabricated decision")
        self.buffer.clear()
        self.stderr.seek(0)
        check(bool(self.stderr.read(1)), "usage stderr diagnostic")

    def stage(self, data: bytes, kind: str | None = None) -> dict[str, Any]:
        ident = id128(self.next_attachment)
        self.next_attachment += 1
        request: dict[str, Any] = {"op": "stage", "class": "record" if kind else "blob", "id": ident}
        if kind:
            request["kind"] = kind
        result = self.send(request, [(ident, data)]).ok()
        expected = {"bytes": len(data), "sha256": sha(data)}
        if kind:
            expected["kind"] = kind
        equal(result, {"reference": expected}, "staged exact-byte reference")
        return expected

    def finish(self, *, assert_rc: bool = True) -> None:
        if self.closed:
            return
        self.closed = True
        if self.process.stdin:
            with contextlib.suppress(BrokenPipeError, OSError):
                self.process.stdin.close()
        timed_out = False
        try:
            rc = self.process.wait(timeout=3)
        except subprocess.TimeoutExpired:
            timed_out = True
            self.process.kill()
            rc = self.process.wait(timeout=3)
        if self.process.stdout:
            tail = self.process.stdout.read() or b""
            self.output_hash.update(tail)
            self.output_bytes += len(tail)
            self.process.stdout.close()
            self.buffer.extend(tail)
        self.stderr.seek(0)
        diagnostic = self.stderr.read()
        self.resources.close()
        self.harness.evidence.invocations.append({
            "command": shlex.join(self.command), "rc": rc, "stdin_bytes": self.input_bytes,
            "stdin_sha256": self.input_hash.hexdigest(), "stdout_bytes": self.output_bytes,
            "stdout_sha256": self.output_hash.hexdigest(), "requests": self.requests[:24],
            "request_count": len(self.requests), "responses": self.responses[:24], "frames": self.response_frames, "measurements": self.measurements,
            "stderr": diagnostic[:1000].decode("utf-8", "backslashreplace"),
            "seconds": round(time.monotonic() - self.start, 6),
        })
        if assert_rc:
            if timed_out or rc < 0:
                raise DriverCrash("driver failed to terminate between frames" if timed_out else f"driver signal {-rc}")
            equal(rc, 0, "driver final rc")
            equal(bytes(self.buffer), b"", "no unsolicited response/trailing protocol bytes")


@dataclass(frozen=True)
class Case:
    ident: str
    row: str
    source: str
    run: Callable[[Harness], None]
    slow: bool = False
