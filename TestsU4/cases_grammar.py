"""Closed op-field registry, fixture containment and complete header cap boundaries."""

from __future__ import annotations

import copy
from typing import Any

from TestsU4.cases_driver import capability, parse_frames
from TestsU4.model import World
from TestsU4.oracle import FOUNDER, canonical, configure, id128, sha, valid_json
from TestsU4.transport import Case, Harness, check, equal, frame


def headers() -> list[dict[str, Any]]:
    ident = id128(1)
    noop = {"type": "noop", "caller_id": FOUNDER}
    return [
        configure(), {"op": "clock", "clock_ms": 0, "monotonic_ms": 0},
        {"op": "init", "store_id": "0" * 32, "founder": FOUNDER}, {"op": "open"}, {"op": "recover"}, {"op": "close"},
        {"op": "stage", "class": "blob", "id": ident},
        {"op": "stage", "class": "record", "id": ident, "kind": "challenge"},
        {"op": "apply", "command": noop}, {"op": "batch", "commands": [noop]},
        {"op": "enqueue", "ticket": ident, "command": noop}, {"op": "drain"},
        *[{"op": op, "ticket": ident} for op in ("cancel", "completion", "release-completion")],
        {"op": "pin", "pin": ident}, {"op": "release", "pin": ident},
        {"op": "read", "pin": ident, "collection": "entries", "caller": FOUNDER, "filter": {}},
        {"op": "page", "pin": ident, "collection": "entries", "caller": FOUNDER, "filter": {}, "limit": 1, "byte_budget": 1000},
        {"op": "read-object", "pin": ident, "reference": {"sha256": sha(b""), "bytes": 0}},
        {"op": "faults", "script": []}, {"op": "cut", "hook": "batch.staged", "occurrence": 1},
        {"op": "crash", "stop_id": 1, "persistence": {"files": [], "directories": [], "current": "old"}},
        {"op": "continue", "stop_id": 1}, {"op": "observe"}, {"op": "export"},
        {"op": "import", "nodes": [], "acknowledgments": []}, {"op": "counter", "old": 0, "amount": 0},
    ]


def header_at_cap(over: bool) -> bytes:
    empty = {"bytes": 0, "sha256": sha(b"")}
    context = {"actor": {"caller_id": FOUNDER, "principal": "p", "credential_id": "c", "scope": empty, "policy": empty},
               "received_ms": 0, "content": {"kind": "request-content", "bytes": 1, "sha256": "0" * 64}}
    command = {"type": "request", "context": context, "statement": "x" * 65536, "note": "x" * 65536}
    value: dict[str, Any] = {"op": "batch", "commands": [copy.deepcopy(command) for _ in range(128)], "blobs": []}
    cap = 16777216
    excess = len(canonical(value)) - cap
    check(excess > 0, "positive complete-message over-cap control")
    for candidate in value["commands"]:
        drop = min(excess, len(candidate["note"]))
        candidate["note"] = candidate["note"][: len(candidate["note"]) - drop]
        excess -= drop
        if excess == 0:
            break
    equal(excess, 0, "exact cap constructible without exceeding any scalar cap")
    if over:
        value["commands"][0]["note"] += "x"
    check(valid_json(value), "complete cap fixture satisfies J1, not merely a bad giant string")
    raw = canonical(value)
    equal(len(raw), cap + int(over), "complete header exact boundary")
    return str(len(raw)).encode() + b"\n" + raw + b"0\n"


def cases() -> list[Case]:
    out: list[Case] = []
    for index, header in enumerate(headers()):
        label = header["op"] + ("-record" if header.get("class") == "record" else "")
        mutations = [("extra", {**header, "unexpected": 0})]
        mutations.extend(("missing-" + member, {key: value for key, value in header.items() if key != member}) for member in header if member != "op")
        for defect, request in mutations:
            def bad_header(h: Harness, request: dict[str, Any] = request, original: dict[str, Any] = header) -> None:
                bodies = [(id128(1), b"")] if original["op"] == "stage" else []
                output = h.process(["run", "--backend", "model"], frame(request, bodies), expected_rc=2)
                equal(output, b"", "closed transport schema rejects before backend state/side effects")
            out.append(Case(f"V-op-{index:02d}-{label}-{defect}", "T5", "V01/V04a/V11", bad_header))

    for header in headers():
        if header["op"] in {"configure", "counter"}:
            continue
        label = header["op"] + ("-record" if header.get("class") == "record" else "")
        def unconfigured(h: Harness, request: dict[str, Any] = header) -> None:
            with h.session() as session:
                bodies = [(id128(1), b"")] if request["op"] == "stage" else []
                session.send(request, bodies).err("invalid")
                equal(session.send({"op": "counter", "old": 0, "amount": 1}).ok(), {"value": 1},
                      "unconfigured rejection leaves the stateless allocator available")
        out.append(Case(f"V-configure-required-{label}", "T5", "E-M2/V02/V03/V11", unconfigured))

    for over in (False, True):
        def cap(h: Harness, over: bool = over) -> None:
            data = frame(configure()) + frame({"op": "init", "store_id": "0" * 32, "founder": FOUNDER}) + header_at_cap(over)
            output = h.process(["run", "--backend", "model"], data, expected_rc=2 if over else 0)
            result = parse_frames(output)
            equal(len(result), 2 if over else 3, "cap rejects only the over-cap header, retaining prior decisions")
            if not over:
                equal(result[-1]["op"], "batch", "exact-cap well-formed header reaches domain decision")
                check(result[-1]["decision"] in {"ok", "error"}, "exact-cap body is decided, not framing misuse")
        out.append(Case(f"V-header-complete-{'over' if over else 'at'}-16777216", "T5", "V01/J1/V09", cap, slow=True))

    ident = id128(1)
    leaf = "records/00/" + "0" * 62
    fixture_nodes = [
        ("missing-all-parents", [{"path": leaf, "kind": "regular", "data": ident}]),
        ("missing-shard", [{"path": "records", "kind": "directory"}, {"path": leaf, "kind": "regular", "data": ident}]),
        ("parent-after-child", [{"path": leaf, "kind": "regular", "data": ident}, {"path": "records", "kind": "directory"}, {"path": "records/00", "kind": "directory"}]),
        ("symlink-parent", [{"path": "records", "kind": "directory"}, {"path": "records/00", "kind": "symlink", "target": "../tmp"}, {"path": leaf, "kind": "regular", "data": ident}]),
        ("duplicate-path", [{"path": "LOCK", "kind": "regular", "data": ident}] * 2),
    ]
    for label, path in (("absolute", "/tmp/outside"), ("traversal", "../CURRENT"), ("double-separator", "records//00"),
                        ("uppercase-shard", "records/AA/" + "a" * 62), ("invalid-temp", ".fvapi-tmp-" + "0" * 33)):
        fixture_nodes.append((label, [{"path": path, "kind": "regular", "data": ident}]))
    for label, nodes in fixture_nodes:
        def import_misuse(h: Harness, nodes: list[dict[str, Any]] = nodes) -> None:
            data = frame(configure()) + frame({"op": "import", "nodes": nodes, "acknowledgments": []}, [(ident, b"")])
            output = h.process(["run", "--backend", "model"], data, expected_rc=2)
            equal(len(parse_frames(output)), 1, "bad fixture grammar never partially decides an import")
        out.append(Case(f"V-import-path-parent-{label}", "T5", "V08a/E-A5", import_misuse))

    def duplicate_ticket(h: Harness) -> None:
        with h.session() as session:
            w = World(session)
            request = {"op": "enqueue", "ticket": id128(641000), "command": w.request(statement="one accepted command")}
            equal(session.send(request).header["decision"], "pending", "first live ticket accepted")
            session.misuse(frame(request))
            session.finish(assert_rc=False)
    out.append(Case("V-duplicate-live-ticket-is-usage", "T5", "V04/V09", duplicate_ticket))

    def capable(h: Harness, fn: Any) -> None:
        capability(h)
        fn(h)
    return [Case(case.ident, case.row, case.source, lambda h, fn=case.run: capable(h, fn), slow=case.slow) for case in out]


def oracle_controls() -> None:
    values = headers()
    equal(len({header["op"] for header in values}), 27, "closed op registry with two stage variants")
    check(all(valid_json(header) for header in values), "transport fixture J1 validity")
    for over in (False, True):
        data = header_at_cap(over)
        size, rest = data.split(b"\n", 1)
        equal(int(size), 16777216 + int(over), "complete-header size control")
        equal(len(rest), int(size) + 2, "exact bytes followed by zero-attachment count line")
