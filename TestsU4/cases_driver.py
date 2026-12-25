"""V00–V16 invocation/framing/schema/error/exit controls."""

from __future__ import annotations

from typing import Any

from TestsU4.model import World
from TestsU4.oracle import (
    FOUNDER,
    MAX,
    RAW,
    canonical,
    configure,
    decode_canonical,
    id128,
    sha,
)
from TestsU4.transport import Case, Harness, check, equal, frame


def parse_frames(data: bytes) -> list[dict[str, Any]]:
    offset = 0
    headers: list[dict[str, Any]] = []
    def line() -> bytes:
        nonlocal offset
        end = data.index(b"\n", offset)
        result = data[offset:end]
        offset = end + 1
        return result
    while offset < len(data):
        size = int(line())
        header = decode_canonical(data[offset:offset + size])
        offset += size
        count = int(line())
        equal(count, len(header["blobs"]), "output frame metadata count")
        for blob in header["blobs"]:
            ident, length = line().split(b" ")
            equal(ident.decode(), blob["id"], "output body identity")
            equal(int(length), blob["bytes"], "output body length")
            body = data[offset:offset + int(length)]
            equal(sha(body), blob["sha256"], "output body exact digest")
            offset += int(length)
        headers.append(header)
    equal(offset, len(data), "no partial trailing frame")
    return headers


def capability(h: Harness) -> None:
    expected = [{"op": "counter", "decision": "ok", "result": {"value": 1}, "blobs": []}]
    output = h.process(["run", "--backend", "model"], frame({"op": "counter", "old": 0, "amount": 1}))
    equal(parse_frames(output), expected, "positive Store-driver control before usage/error assertions")


def cases() -> list[Case]:
    out: list[Case] = []
    valid_counter = frame({"op": "counter", "old": 0, "amount": 1})
    malformed: list[tuple[str, bytes]] = [
        ("short-length", b"1"), ("empty-length", b"\n"), ("leading-zero-length", b"01\nx"),
        ("signed-length", b"+2\n{}0\n"), ("negative-length", b"-1\n"),
        ("length-space", b"2 \n{}0\n"), ("overcap-header", b"16777217\n"),
        ("short-header", b"10\n{}"), ("nonobject-header", b"2\n[]0\n"),
        ("no-blob-count", b"2\n{}"), ("blob-count-leading-zero", b"2\n{}00\n"),
        ("overcap-blob-count", b"2\n{}1025\n"),
    ]
    for change in ({"extra": 1}, {"op": "future-op"}, {"old": None}, {"old": True}, {"old": -1}, {"amount": "1"}):
        label = "-".join(f"{key}-{value}" for key, value in change.items())
        malformed.append((f"header-{label}", frame({"op": "counter", "old": 0, "amount": 1, **change})))
    for key in ("op", "old", "amount", "blobs"):
        header = {"op": "counter", "old": 0, "amount": 1, "blobs": []}
        del header[key]
        data = canonical(header)
        malformed.append((f"header-missing-{key}", str(len(data)).encode() + b"\n" + data + b"0\n"))
    header = canonical({"op": "counter", "old": 0, "amount": 1, "blobs": []})
    duplicate = header[:-1] + b',"old":0}'
    malformed.append(("header-duplicate-key", str(len(duplicate)).encode() + b"\n" + duplicate + b"0\n"))
    noncanonical = header + b" "
    malformed.append(("header-noncanonical", str(len(noncanonical)).encode() + b"\n" + noncanonical + b"0\n"))
    ident = id128(1)
    body_header = {"op": "stage", "class": "blob", "id": ident,
                   "blobs": [{"id": ident, "bytes": 3, "sha256": sha(RAW)}]}
    encoded = canonical(body_header)
    prefix = str(len(encoded)).encode() + b"\n" + encoded
    malformed += [
        ("body-count-mismatch", prefix + b"0\n"),
        ("body-short", prefix + b"1\n" + ident.encode() + b" 3\n" + RAW[:2]),
        ("body-framing-id", prefix + b"1\n" + id128(2).encode() + b" 3\n" + RAW),
        ("body-framing-length", prefix + b"1\n" + ident.encode() + b" 2\n" + RAW[:2]),
        ("body-digest", prefix + b"1\n" + ident.encode() + b" 3\nabc"),
        ("unreferenced-body", frame({"op": "counter", "old": 0, "amount": 1}, [(ident, RAW)])),
    ]
    duplicate_metadata = {**body_header, "blobs": body_header["blobs"] * 2}
    duplicate_bytes = canonical(duplicate_metadata)
    malformed.append(("duplicate-attachment-id", str(len(duplicate_bytes)).encode() + b"\n" + duplicate_bytes + b"2\n"
                      + (ident.encode() + b" 3\n" + RAW) * 2))
    for label, bad in malformed:
        def misuse(h: Harness, bad: bytes = bad) -> None:
            output = h.process(["run", "--backend", "model"], valid_counter + bad, expected_rc=2)
            frames = parse_frames(output)
            equal(frames, [{"op": "counter", "decision": "ok", "result": {"value": 1}, "blobs": []}], "prior decided frame preserved; malformed frame has no fake decision")
            check(bool(h.evidence.invocations[-1]["stderr"]), "usage prints a diagnostic")
        out.append(Case(f"V-framing-{label}", "T5", "V01/V09/V11", misuse))

    invocations = [
        [], ["codec"], ["codec", "record"], ["codec", "record", "unknown-kind"],
        ["codec", "current", "extra"], ["codec", "blob", "0" * 64],
        ["codec", "blob", "A" * 64, "0"], ["codec", "blob", "0" * 64, "00"],
        ["codec", "blob", "0" * 64, "-1"], ["codec", "blob", "0" * 64, str(MAX + 1)],
        ["codec", "record", "generation", "--ref", "0" * 64],
        ["run"], ["run", "--backend"], ["run", "--backend", "unknown"],
        ["run", "--backend", "native"], ["run", "--backend", "model", "--extra"],
    ]
    for number, argv in enumerate(invocations):
        def usage(h: Harness, argv: list[str] = argv) -> None:
            equal(h.process(argv, b"", expected_rc=2), b"", "invocation misuse stdout empty")
            check(bool(h.evidence.invocations[-1]["stderr"]), "invocation usage diagnostic")
        out.append(Case(f"V-invocation-{number:02d}", "T5", "V00/V01/V09", usage))

    def adjacent(h: Harness) -> None:
        with h.session() as s:
            w = World(s)
            equal(s.stage(b""), {"bytes": 0, "sha256": sha(b"")}, "zero-length binary body")
            equal(s.stage(RAW), {"bytes": 3, "sha256": sha(RAW)}, "raw non-UTF8 attachment")
            equal(s.send({"op": "counter", "old": 1, "amount": 1}).ok(), {"value": 2}, "next frame immediately follows exact prior bytes")
            w.close()
    out.append(Case("V-adjacent-frames-zero-and-binary-bodies", "T5", "V01/V11", adjacent))

    def eof(h: Harness) -> None:
        equal(h.process(["run", "--backend", "model"], b""), b"", "EOF between frames is legal")
    out.append(Case("V-empty-run-EOF-between-frames", "T5", "V01/V09", eof))

    for resource in configure()["limits"]:
        def bad_profile(h: Harness, resource: str = resource) -> None:
            c = configure()
            c["limits"][resource] = 0
            with h.session() as s:
                s.send(c).err("invalid")
        out.append(Case(f"V-profile-positive-{resource}", "T5", "C20/V02", bad_profile))
    for field in ("batch_commands", "batch_retained_bytes"):
        def larger_batch(h: Harness, field: str = field) -> None:
            c = configure()
            c["limits"][field] = c["limits"][field.replace("batch", "queue")] + 1
            with h.session() as s:
                s.send(c).err("invalid")
        out.append(Case(f"V-profile-batch-not-over-queue-{field}", "T5", "C20/V02", larger_batch))

    entropy_invalid = ["0" * 32, {"bytes": "0" * 31}, {"bytes": "A" * 32}, {"bytes": "0" * 32, "extra": 1},
                       {"error": "other"}, {"bytes": "0" * 32, "error": "entropy_unavailable"}]
    for index, event in enumerate(entropy_invalid):
        def invalid_entropy(h: Harness, event: Any = event) -> None:
            c = configure(ids=[event])
            output = h.process(["run", "--backend", "model"], frame(c), expected_rc=2)
            equal(output, b"", "invalid fact spelling is usage, never an admissible tape")
        out.append(Case(f"V-entropy-event-schema-{index}", "T5", "C21/V02/D06", invalid_entropy))

    invalid_faults = [
        {"call": "unknown", "occurrence": 1, "result": {"errno": 5}},
        {"call": "close", "occurrence": 1, "result": {"short": 1}},
        {"call": "stat", "occurrence": 1, "result": {"zero": True}},
        {"call": "write", "occurrence": 0, "result": {"errno": 5}},
        {"call": "write", "occurrence": 1, "result": {"errno": 0}},
        {"call": "write", "occurrence": 1, "result": {"errno": 5, "short": 1}},
        {"call": "write", "role": "stdout", "occurrence": 1, "result": {"errno": 5}},
    ]
    for index, fault in enumerate(invalid_faults):
        def bad_fault(h: Harness, fault: dict[str, Any] = fault) -> None:
            data = frame(configure()) + frame({"op": "faults", "script": [fault]})
            output = h.process(["run", "--backend", "model"], data, expected_rc=2)
            equal(len(parse_frames(output)), 1, "bad fault script only preserves configure decision")
        out.append(Case(f"V-fault-script-domain-{index}", "T5", "V06/V14/S", bad_fault))

    malformed_commands = [
        {"type": "unknown"}, {"type": "noop"}, {"type": "noop", "caller_id": FOUNDER, "extra": 1},
        {"type": "noop", "caller_id": 1}, {"type": "request", "statement": "x"},
        {"type": "issue-reference", "caller_id": FOUNDER, "receipt": {"kind": "challenge", "bytes": 1, "sha256": "0" * 64}},
    ]
    for index, command in enumerate(malformed_commands):
        def command_usage(h: Harness, command: dict[str, Any] = command) -> None:
            data = frame(configure()) + frame({"op": "init", "store_id": "0" * 32, "founder": FOUNDER})
            data += frame({"op": "batch", "commands": [command]})
            output = h.process(["run", "--backend", "model"], data, expected_rc=2)
            equal(len(parse_frames(output)), 2, "malformed command transport has no domain outcome")
        out.append(Case(f"V-command-transport-schema-{index}", "T5", "V04a/V11", command_usage))

    def observation_limit(h: Harness) -> None:
        c = configure()
        c["observation_limits"]["events"] = 1
        output = h.process(["run", "--backend", "model"], frame(c) + frame({"op": "init", "store_id": "0" * 32, "founder": FOUNDER}), expected_rc=70)
        equal(len(parse_frames(output)), 1, "capture exhaustion never truncates into passing init")
        check("observation_limit" in h.evidence.invocations[-1]["stderr"], "named capture-limit diagnostic")
    out.append(Case("V-observation-limit-rc70-not-green-truncation", "T5", "V09/V15", observation_limit))

    def lifecycle(h: Harness) -> None:
        with h.session() as s:
            w = World(s)
            s.send({"op": "init", "store_id": "1" * 32, "founder": FOUNDER}).err("exists")
            s.send(configure()).err("invalid")
            w.close()
            s.send({"op": "close"}).err("closed")
            s.send({"op": "pin", "pin": id128(999)}).err("closed")
            s.send(configure()).ok()
            equal(s.send({"op": "open"}).ok()["store_id"], "0" * 32, "closed configure never initializes/rewrites existing root")
            s.send({"op": "close"}).ok()
    out.append(Case("V-lifecycle-init-exists-configure-closed", "T5", "V02/V03/C25/K09", lifecycle))

    def capable(h: Harness, run: Any) -> None:
        capability(h)
        run(h)
    return [Case(case.ident, case.row, case.source, lambda h, fn=case.run: capable(h, fn)) for case in out]


def oracle_controls() -> None:
    from TestsU4.transport import Failure, Session, same, store_error

    class BeforeBinding(Exception):
        pass

    class ExitProbe(Session):
        def __init__(self) -> None:
            self.finishes: list[bool] = []

        def finish(self, *, assert_rc: bool = True) -> None:
            self.finishes.append(assert_rc)

    failed = ExitProbe()
    try:
        with failed:
            raise BeforeBinding("normal-header names are not bound on this path")
    except BeforeBinding:
        pass
    else:
        raise Failure("session suppressed an exception and exposed an unbound post-with path")
    equal(failed.finishes, [False], "failed body propagates before post-with uses; cleanup does not assert rc0")
    successful = ExitProbe()
    with successful:
        binding = "assigned before normal context exit"
    equal(binding, "assigned before normal context exit", "post-with path requires completed assignments")
    equal(successful.finishes, [True], "normal context exit still checks process completion")

    for actual, expected in ((True, 1), ({"n": True}, {"n": 1}), ([False], [0]), ((True,), (1,))):
        check(not same(actual, expected), "JSON constructor equality never aliases Boolean/integer")
    for value in ({"tag": "invalid"}, {"tag": "overflow", "field": "counter"}, {"tag": "busy", "resource": "model_paused"},
                  {"tag": "corrupt", "stage": "graph"}, {"tag": "unsupported", "declaration": {"class": "version", "value": 2}},
                  {"tag": "io", "operation": "write", "cause": "errno", "errno": 5, "secondary": {"operation": "close", "errno": 9}},
                  {"tag": "stopped", "status": "indeterminate"}):
        store_error(value)
    for value in ({"tag": "corrupt", "stage": []}, {"tag": "invalid", "extra": 0}, {"tag": "busy"},
                  {"tag": "unsupported", "declaration": {"class": [], "value": "x"}},
                  {"tag": "io", "operation": "read", "cause": "errno", "errno": True}):
        try:
            store_error(value)
        except Failure:
            pass
        else:
            raise Failure("oracle accepted malformed Store error")
    data = frame({"op": "counter", "decision": "ok", "result": {"value": 1}})
    equal(parse_frames(data)[0]["result"], {"value": 1}, "framing oracle")
    ident = id128(1)
    data = frame({"op": "read-object", "decision": "ok", "result": {"data": ident}}, [(ident, RAW)])
    equal(len(parse_frames(data)), 1, "binary frame oracle")
