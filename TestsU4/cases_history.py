"""E-A25b full model1025 writer/capture witness; separate retained pure witness."""

from __future__ import annotations

import copy
from collections import Counter
from typing import Any

from TestsU4.cases_diagnostic import paused_reply, profile
from TestsU4.cases_epochs import acknowledgment, capture, with_ack
from TestsU4.cases_resources import batch_header
from TestsU4.crash_oracle import choose
from TestsU4.diagnostic import Transfer, export
from TestsU4.image import Image
from TestsU4.model import World, summary
from TestsU4.oracle import MAX, configure, id128, reference
from TestsU4.transport import Case, Harness, Reply, check, equal


def deep_pure(h: Harness) -> None:
    with h.session("pure") as session:
        w = World(session, configuration=configure(tail_operations=4096, tail_bytes=MAX,
                  queue_retained_bytes=MAX, batch_retained_bytes=MAX, queue_reply_bytes=MAX, reply_bytes=MAX))
        original = w.request(statement="pure history boundary", idempotency_key="deep-history")
        for ordinal in range(1, 1026):
            session.send({"op": "clock", "clock_ms": ordinal, "monotonic_ms": ordinal}).ok()
            command: dict[str, Any] = {**original, "context": {**original["context"], "received_ms": ordinal}}
            result = w.batch([command])[0]["result"]
            equal(result["tag"], "created" if ordinal == 1 else "replay", "one creation +1024 exact-key replays")
            equal(result["row"]["payload"]["id"], id128(1), "deep append consumes only one generated row id")
            if ordinal in (1, 1023, 1024, 1025):
                pin = w.pin()
                for position in sorted({0, max(0, ordinal - 2), ordinal - 1, ordinal}):
                    page = w.page(pin, "requests", position=position, limit=2)
                    equal(page["items"], w.actual_audits[position:position + 2], "deep seek intersects exact distinct sealed-directory blocks")
                    equal(page["total"], ordinal, "fixed retained ordinal count")
                    equal(page["position"], position, "deep seek keeps exact position")
                    if position + len(page["items"]) < ordinal:
                        equal(page["next_position"], position + len(page["items"]), "deep-page next position")
                session.send({"op": "release", "pin": pin}).ok()
        equal((w.state.generation, w.state.operation, w.state.request, w.state.change, w.oracle.position),
              (1025, 1025, 1025, 1, 1), "pure1025 installed batches retain one row/change/id")
        w.close()


def refill(w: World, ordinal: int, ack: dict[str, Any] | None = None) -> dict[str, Any]:
    result = copy.deepcopy(w.configuration)
    result["clock_ms"] = ordinal
    result["monotonic_ms"] = ordinal
    for index, purpose in enumerate(("ids", "cursors", "temporaries", "instances"), 1):
        base = index * 10000000 + ordinal * 4096
        result["entropy"][purpose] = [{"bytes": id128(base + offset)} for offset in range(1024 if purpose != "instances" else 32)]
    if ack is not None:
        result["capture_ack"] = ack
    return result


def record_epoch(w: World, view: Transfer, observed: Reply, ordinal: int, acknowledgments: list[dict[str, Any]]) -> None:
    obs = observed.ok()
    model = obs["model"]
    events = obs["events"]
    previous_counts = {(item["call"], item["role"]): item for item in w.session.measurements.get("last_cumulative_counts", [])}
    before_counts = Counter((event["call"], event["role"]) for event in events if event["kind"] == "call_before")
    ok_counts = Counter((event["call"], event["role"]) for event in events if event["kind"] == "call_after" and event["result"]["ok"])
    error_counts = Counter((event["call"], event["role"]) for event in events if event["kind"] == "call_after" and not event["result"]["ok"])
    check(set(previous_counts) | set(before_counts) <= {(item["call"], item["role"]) for item in obs["counts"]}, "cumulative native counter families never disappear at an epoch boundary")
    for item in obs["counts"]:
        key = item["call"], item["role"]
        previous = previous_counts.get(key, {"attempts": 0, "ok": 0, "errors": 0})
        equal(tuple(item[field] - previous[field] for field in ("attempts", "ok", "errors")),
              (before_counts[key], ok_counts[key], error_counts[key]), "complete epoch retains every native attempt/result, not a suffix or reset")
    w.session.measurements["last_cumulative_counts"] = copy.deepcopy(obs["counts"])
    check(len(events) <= w.configuration["observation_limits"]["events"], "entire retained epoch fits event maximum, not each page alone")
    windows = len(model["files"]) + len(model["directories"])
    check(windows <= w.configuration["observation_limits"]["windows"], "cumulative model windows, including all old windows, fit actual maximum")
    equal(view.observation()[1], acknowledgments, "complete cumulative original-order success acknowledgment log")
    adopted = next((index + 1 for index, event in enumerate(events) if event["kind"] == "phase" and event.get("hook") == "open.adopted"), 0)
    open_calls = sum(event["kind"] == "call_before" for event in events[:adopted]) if adopted else 0
    metric = {"batch": ordinal, "epoch": view.start["epoch"], "after_sequence": view.start["after_sequence"],
              "sequence": view.start["sequence"], "events": len(events), "file_windows": len(model["files"]),
              "directory_windows": len(model["directories"]), "windows": windows, "open_events": adopted,
              "open_calls": open_calls, "calls_cumulative": sum(item["attempts"] for item in obs["counts"]),
              "live_inodes": len(model["live"]["inodes"]), "acknowledgments": len(acknowledgments)}
    w.session.measurements.setdefault("epochs", []).append(metric)
    w.session.measurements["largest_epoch_events"] = max(w.session.measurements.get("largest_epoch_events", 0), len(events))
    w.session.measurements["largest_open_events"] = max(w.session.measurements.get("largest_open_events", 0), adopted)
    w.session.measurements["largest_open_calls"] = max(w.session.measurements.get("largest_open_calls", 0), open_calls)
    w.session.measurements["cumulative_window_high_water"] = max(w.session.measurements.get("cumulative_window_high_water", 0), windows)


def boundary(image: Image, previous: Image) -> None:
    g = image.selected()[1]
    old = previous.selected()[1]
    for name in ("authority", "requests"):
        head = g[name]
        equal((head["count"], head["blocks"], head["level"]), (1025, 1025, 1), "1025 real batches require minimal level1 directory")
        root = image.record(head["root"])
        equal(len(root["children"]), 2, "minimal root has exactly full left + one-descriptor right")
        left, right = root["children"]
        equal((left["first"], left["last"], left["count"], left["blocks"], left["object"]),
              (1, 1024, 1024, 1024, old[name]["root"]), "1024-descriptor left root retained byte-for-byte")
        equal(image.read(left["object"]), previous.read(old[name]["root"]), "old pinned history directory remains immutable")
        equal((right["first"], right["last"], right["count"], right["blocks"]), (1025, 1025, 1, 1), "minimal right child has one real segment descriptor")
        node = image.record(right["object"])
        equal((node["level"], len(node["children"]), node["blocks"], node["count"]), (0, 1, 1, 1), "one-descriptor right nonroot unary node")


def deep_model(h: Harness) -> None:
    with h.session() as session:
        config = profile(tail_operations=4096)
        config["capture_mode"] = "epoch-paged"
        w = World(session, configuration=config)
        original = w.request(statement="model history boundary", idempotency_key="deep-history")
        acknowledgments: list[dict[str, Any]] = []
        previous = None
        previous_sequence = 0
        last_call_id = 0
        final_image = None
        for ordinal in range(1, 1026):
            pin = w.pin() if ordinal == 1025 else None
            session.send({"op": "clock", "clock_ms": ordinal, "monotonic_ms": ordinal}).ok()
            command: dict[str, Any] = {**original, "context": {**original["context"], "received_ms": ordinal}}
            ticket = id128(2001026 - ordinal)
            header, trial = batch_header(w.oracle, [command])
            equal(session.send({"op": "enqueue", "ticket": ticket, "command": command}).header,
                  {"op": "enqueue", "decision": "pending", "ticket": ticket, "blobs": []}, "one fresh real accepted ticket per writer generation")
            settled = {"ticket": ticket, "result": header["result"]["results"][0]}
            equal(session.send({"op": "drain"}).ok(), {"settled": [settled], "snapshot": header["result"]["snapshot"]}, "one real committed one-command batch per generation")
            equal(session.send({"op": "completion", "ticket": ticket}).ok(), settled, "writer success really acknowledged")
            equal(session.send({"op": "completion", "ticket": ticket}).ok(), settled, "terminal completion immutable")
            session.send({"op": "release-completion", "ticket": ticket}).ok()
            session.send({"op": "completion", "ticket": ticket}).err("invalid")
            result = settled["result"]["result"]
            equal(result["tag"], "created" if ordinal == 1 else "replay", "model one creation +1024 equal-intent replays")
            row = result["row"]
            equal((row["payload"]["id"], row["payload"]["revision"], row["payload"]["count"]), (id128(1), 1, 1), "one original row/id/rev/count through every replay")
            w.oracle = trial
            w.effect_records.extend(header["result"]["effects"])
            audit = w.state.audits[-1]
            w.actual_audits.append({"record": reference("request-record", audit), "payload": audit})
            acknowledgments.append({"ticket": ticket, "generation": ordinal})
            equal(summary(w.state), {"store_id": w.state.store_id, "generation": ordinal, "last_operation": ordinal,
                                     "last_request": ordinal, "last_answer": 0, "last_change_seq": 1, "catalog_revision": 0}, "full model counter witness")
            if pin is not None:
                page = w.page(pin, "requests", position=1023, limit=2)
                equal(page["items"], w.actual_audits[1023:1024], "pre-boundary pin retains generation1024 after generation1025 installs")
                equal((page["snapshot"]["generation"], page["total"]), (1024, 1024), "old pin never substitutes the new root")
                session.send({"op": "release", "pin": pin}).ok()
            if ordinal in (1024, 1025):
                image, snapshot = export(session)
                equal(snapshot, summary(w.state), "complete paged selected export at both history boundaries")
                equal(image.validate()["effects"], w.effect_records, "boundary bytes encode every independently submitted serial effect")
                if ordinal == 1024:
                    previous = image
                else:
                    assert previous is not None
                    boundary(image, previous)
                    final_image = image
            if ordinal == 1025:
                break
            w.close()
            view, captured = capture(w)
            equal(view.start["epoch"], ordinal, "one explicitly acknowledged closed epoch per real writer batch")
            equal(view.start["after_sequence"], previous_sequence, "closed capture begins exactly after prior externally acknowledged prefix")
            events = captured.ok()["events"]
            calls = [event["call_id"] for event in events if "call_id" in event]
            check(bool(calls) and min(calls) > last_call_id, "call identities never restart across1024 close/configure/open boundaries")
            last_call_id = max(calls)
            previous_sequence = view.start["sequence"]
            record_epoch(w, view, captured, ordinal, acknowledgments)
            next_config = refill(w, ordinal + 1, acknowledgment(view))
            session.send(next_config).ok()
            w.configuration = {key: value for key, value in next_config.items() if key != "capture_ack"}
            w.oracle.ids = copy.deepcopy(next_config["entropy"]["ids"])
            w.oracle.position = 0
            session.send(view.request("events", 0)).err("invalid")
            equal(session.send({"op": "open"}).ok(), summary(w.state), "every reopen verifies the actual growing closure through ordinary startup")
        assert final_image is not None
        equal(len(acknowledgments), 1025, "1025 true writer-ticket success acknowledgments")
        session.send({"op": "cut", "hook": "close.quiescent", "occurrence": 1025}).ok()
        original_stop = session.send({"op": "close"})
        equal(original_stop.header["stopped"]["stop_id"], 1, "epoch/configure boundaries never silently allocate/reset stop ids")
        final_view = Transfer.from_reply(original_stop, session)
        final_view.collect()
        expanded = paused_reply(original_stop, final_view)
        rebuilt, _, _ = final_view.observation()
        record_epoch(w, final_view, rebuilt, 1025, acknowledgments)
        choice = choose(expanded, current="old", names="stable", after_sequence=final_view.start["after_sequence"])
        equal(choice.image.validate()["generation"]["number"], 1025, "weakest healthy crash cannot lose any acknowledged generation")
        session.send({"op": "crash", "stop_id": 1, "persistence": choice.persistence}, choice.attachments).ok()
        session.send(final_view.request("events", 0)).err("invalid")
        # Externalize the complete final closed epoch before the independent final startup.
        closed, crash_capture = capture(w)
        equal(closed.observation()[1], acknowledgments, "model crash retains all1025 cumulative success acknowledgments")
        equal(crash_capture.ok()["counts"], rebuilt.ok()["counts"], "healthy persistence choice makes no target call")
        final_config = with_ack(w, closed)
        session.send(final_config).ok()
        w.configuration = {key: value for key, value in final_config.items() if key != "capture_ack"}
        equal(session.send({"op": "recover"}).ok(), summary(w.state), "real final recovery validates all1025 generations' selected operational bytes")
        recovered, _ = export(session)
        equal(recovered.closure(), final_image.closure(), "final recovery preserves every exact selected byte/address")
        equal(recovered.acknowledgments, acknowledgments, "final recovery/export never drops released-completion acknowledgments")
        final_capture, observed = capture(w)
        equal(final_capture.observation()[1], acknowledgments, "complete final paged model capture")
        check(all(item["attempts"] >= 0 for item in observed.ok()["counts"]), "complete cumulative final native counter domains")
        final_capture.release()
        pin = w.pin()
        page = w.page(pin, "rows", limit=1000)
        equal(len(page["items"]), 1, "real final recovered row collection has exactly one row")
        equal((page["items"][0]["payload"]["id"], page["items"][0]["payload"]["revision"], page["items"][0]["payload"]["count"]),
              (id128(1), 1, 1), "real recovery retains original row/rev/count")
        session.send({"op": "release", "pin": pin}).ok()
        session.measurements["generations"] = 1025
        session.measurements["acknowledgments"] = len(acknowledgments)
        session.measurements["diagnostic_retained_high_water"] = "Driver-v1 exposes no ownership measurement; builder instrumentation required"
        session.measurements["frame_count"] = len(session.response_frames)
        session.measurements["maximum_frame_header_bytes"] = max(item["header_bytes"] for item in session.response_frames)
        session.measurements["maximum_frame_header_plus_body_bytes"] = max(item["header_bytes"] + item["body_bytes"] for item in session.response_frames)
        w.close()


def cases() -> list[Case]:
    return [Case("I3-history-1024-to-1025-sealed-blocks-deep-seek", "T3", "P18–P20/I3/C21/V12/E-A25b", deep_model, slow=True),
            Case("I3-history-1024-to-1025-pure-sealed-blocks-deep-seek", "T3", "P18–P20/I3/C21/V12/E-A25b", deep_pure, slow=True)]
