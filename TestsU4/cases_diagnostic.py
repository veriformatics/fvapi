"""E-A24b immutable complete transfer: scope, strict frames, retry/frontier/lifetime."""

from __future__ import annotations

import copy
import random
from typing import Any

from TestsU4.cases_driver import capability, parse_frames
from TestsU4.cases_resources import batch_header
from TestsU4.crash_oracle import choose, count, observation
from TestsU4.diagnostic import CAP, EXPORT, OBSERVATION, Transfer, export, normalized_observation, object_keys, unique_order
from TestsU4.image import Image, genesis_image
from TestsU4.model import World, summary
from TestsU4.oracle import FOUNDER, ID, MAX, STORE_ID, blob, canonical, configure, decode_canonical, id128, reference, sha
from TestsU4.request_fixture import request_image
from TestsU4.transport import Case, Failure, Harness, Reply, SetupError, attachment, check, equal, frame

NOOP = {"type": "noop", "caller_id": FOUNDER}


def profile(**limits: int) -> dict[str, Any]:
    result = configure()
    result["limits"].update({name: MAX for name in ("queue_retained_bytes", "batch_retained_bytes", "queue_reply_bytes", "reply_bytes", "tail_bytes", "pinned_bytes")})
    result["limits"].update(limits)
    return result


def namespace(image: Image) -> tuple[dict[str, bytes], dict[str, dict[str, Any]]]:
    nodes, _ = image.nodes()
    return image.files, {item["path"]: {key: value for key, value in item.items() if key != "path"}
                         for item in nodes if item["kind"] != "regular"}


def selected_scope(image: Image) -> Image:
    refs = image.closure()
    paths = {f"{'records' if kind == 'record' else 'blobs'}/{digest[:2]}/{digest[2:]}" for kind, digest in refs}
    return Image({path: data for path, data in image.files.items() if path in paths | {"CURRENT", "LOCK"}},
                 acknowledgments=copy.deepcopy(image.acknowledgments))


def observation_transfer(w: World) -> tuple[Transfer, Reply]:
    reply = w.session.send({"op": "observe", "paged": True})
    transfer = Transfer.from_reply(reply, w.session)
    transfer.collect()
    rebuilt, _, _ = transfer.observation()
    return transfer, rebuilt


def paused_reply(original: Reply, transfer: Transfer) -> Reply:
    rebuilt, acks, accepted = transfer.observation()
    stop = copy.deepcopy(original.header["stopped"])
    pending = stop["pending"]
    if "accepted_count" in pending:
        equal(pending.pop("accepted_count"), len(accepted), "compact accepted count denotes the actual complete frozen list")
        pending["accepted"] = accepted
        equal(original.header["acknowledged_count"], len(acks), "compact acknowledgment count denotes the complete log")
    else:
        equal(pending["accepted"], accepted, "paged accepted order equals inline pending metadata")
        equal(original.header["acknowledged"], [item["ticket"] for item in acks], "paged acknowledgment order equals inline stopped metadata")
    return Reply({"op": original.header["op"], "decision": "pending", "stopped": stop,
                  "observation": rebuilt.ok(), "acknowledged": [item["ticket"] for item in acks],
                  "blobs": rebuilt.header["blobs"]}, rebuilt.bodies)


def complete_over_cap(h: Harness) -> None:
    with h.session("pure") as session:
        w = World(session, configuration=profile())
        w.batch([w.request(statement="small export control")])
        small = Image.from_export(session.send({"op": "export"}))
        equal(small.validate()["effects"], w.effect_records, "unchanged complete small inline export")
        w.batch([w.request(statement=f"attachment-bound-{i}") for i in range(256)])
        refs = {(ref["kind"], ref["sha256"]) for row in w.actual_rows.values() for ref in (row["record"], row["payload"]["origin"])}
        refs.update((item["record"]["kind"], item["record"]["sha256"]) for item in w.actual_audits)
        refs.update((item["payload"]["content"]["kind"], item["payload"]["content"]["sha256"]) for item in w.actual_audits)
        check(len(refs) > 1024, "independent selected-record lower bound exceeds one-frame attachment capacity")
        transfer = Transfer.from_reply(session.send({"op": "export"}), session)
        equal(transfer.kind, "export", "over-cap ordinary export falls back to paging, never rc70")
        transfer.collect()
        image = transfer.image()
        check(len({data for data in image.files.values()}) > 1024, "more than1024 distinct required exact file contents delivered")
        equal(image.validate()["effects"], w.effect_records, "complete exported authority, not a partial fixture")
        equal(set(refs) - {(kind, digest) for (space, digest), data in image.closure().items()
                                for kind in ([decode_canonical(data)["kind"]] if space == "record" else [])}, set(),
              "every independently expected selected record is present")
        transfer.release()
        w.close()


def small(h: Harness, backend: str) -> None:
    with h.session(backend) as session:
        w = World(session, configuration=profile())
        command = w.request(statement="byte-complete small export", raw_body=b"\x00\xff\n\x00")
        ticket = id128(684001)
        predicted, trial = batch_header(w.oracle, [command])
        session.send({"op": "enqueue", "ticket": ticket, "command": command})
        equal(session.send({"op": "drain"}).ok(), {"settled": [{"ticket": ticket, "result": predicted["result"]["results"][0]}],
                                                    "snapshot": predicted["result"]["snapshot"]}, "one true success acknowledgment")
        w.oracle = trial
        session.send({"op": "release-completion", "ticket": ticket}).ok()
        inline = Image.from_export(session.send({"op": "export"}))
        before = session.send({"op": "observe"})
        actual, snapshot = export(session)
        equal(namespace(actual), namespace(inline), "forced paged export preserves all inline nodes and exact binary bytes")
        equal(actual.acknowledgments, [{"ticket": ticket, "generation": 1}], "release-completion never erases export acknowledgment")
        equal(snapshot, summary(w.state), "paged export preserves installed summary")
        view, rebuilt = observation_transfer(w)
        equal(normalized_observation(rebuilt), normalized_observation(before), "forced paged observation preserves every inline counter/event/window/byte")
        _, acknowledgments, accepted = view.observation()
        equal(acknowledgments, inline.acknowledgments, "observation includes cumulative original-order acknowledgments")
        equal(accepted, [], "unpaused capture invents no stopped accepted list")
        view.release()
        after = session.send({"op": "observe"})
        equal(normalized_observation(after), normalized_observation(before), "paging makes no target call/event/time/namespace progress and preserves every raw inline image byte")
        w.close()
    # Keep ordinary small export→one-frame import→real startup coverage.
    with h.session() as session:
        session.send(profile()).ok()
        actual.import_into(session)
        equal(session.send({"op": "open"}).ok(), snapshot, "reassembled small export remains a normal exact import fixture")
        restored, _ = export(session)
        equal(restored.closure(), actual.closure(), "normal startup preserves the complete selected closure")
        session.send({"op": "close"}).ok()


def scoped(h: Harness, include: bool) -> None:
    image, _, _ = request_image()
    image.put_blob(b"unselected\x00\xff")
    image.files["tmp/.fvapi-tmp-" + id128(99)] = b"unpublished\x00\xff"
    image.special[".fvapi-tmp-" + id128(100)] = {"kind": "symlink", "target": "/never-traverse-this-target"}
    expected = image if include else selected_scope(image)
    with h.session() as session:
        session.send(profile()).ok()
        image.import_into(session)
        session.send({"op": "open"}).ok()
        actual, _ = export(session, include_unselected=include)
        equal(namespace(actual), namespace(expected), "export scope contains every exact node/path/parent and no outside bytes")
        equal(actual.acknowledgments, image.acknowledgments, "scope never filters/reorders acknowledgment history")
        equal(actual.closure(), image.closure(), "unselected image never grants selected membership")
        if not include:
            previous = image.selected()[1]["previous"]
            check(image.path(previous) not in actual.files, "generation.previous is provenance only")
        session.send({"op": "close"}).ok()


def large_file(h: Harness) -> None:
    data = (b"\x00\xff\x00binary\n" * ((CAP + 257) // 10 + 1))[:CAP + 257]
    with h.session("pure") as session:
        w = World(session, configuration=profile())
        command = w.request(statement="large exact raw request bytes", raw_body=data)
        w.batch([command])
        transfer = Transfer.from_reply(session.send({"op": "export", "paged": True}), session)
        transfer.collect()
        image = transfer.image()
        equal(image.read(blob(data)), data, "file larger than one16MiB page preserves binary00/ff/NUL bytes")
        equal(image.files["LOCK"], b"", "zero-byte LOCK has an exact zero part")
        check(len(data) > CAP and sum(len(raw) for raw in image.files.values()) > CAP, "positive real aggregate-byte paging control")
        check(len([item for item in transfer.items["data"] if item["file"] == next(item["id"] for item in transfer.items["files"] if item["sha256"] == sha(data))]) > 1,
              "large file is actually divided into complete bounded data parts")
        transfer.release()
        w.close()


def large_metadata(h: Harness) -> None:
    with h.session("pure") as session:
        w = World(session, configuration=profile(tail_operations=MAX))
        command = w.request(statement="aggregate metadata boundary", idempotency_key="metadata")
        row = w.batch([command])[0]["result"]["row"]
        refs = [reference("request-record", w.oracle.audit(command, "request", 202, "queued"))]
        ordinal = 1
        # 131072 distinct audit paths alone require >16MiB of node metadata.
        while ordinal < 131072:
            amount = min(1024, 131072 - ordinal)
            commands = [{**command, "context": {**command["context"], "received_ms": ordinal + offset}}
                        for offset in range(amount)]
            result = session.send({"op": "batch", "commands": commands}).ok()
            ordinal += amount
            equal(result["results"], [{"result": {"tag": "replay", "row": row}}] * amount, "bulk witness uses ordinary equal-key serial replays")
            equal(result["snapshot"], {**summary(w.state), "generation": 1 + (ordinal - 1 + 1023) // 1024,
                                        "last_operation": ordinal, "last_request": ordinal}, "bulk replay counters stay exact")
            for item in commands:
                refs.append(reference("request-record", w.oracle.audit(item, "request", 202, "replay")))
        transfer = Transfer.from_reply(session.send({"op": "export"}), session)
        transfer.collect(retry=False)
        image = transfer.image()
        # Summation never encodes an inadmissible whole-manifest J1 value.
        metadata_bytes = sum(len(canonical(node)) + 1 for node in transfer.items["nodes"])
        check(metadata_bytes > CAP, "complete aggregate namespace metadata actually exceeds16MiB")
        check(len([key for key in transfer.pages if key[0] == "nodes"]) > 1, "metadata uses multiple bounded real frames")
        equal(len({ref["sha256"] for ref in refs}), 131072, "independent audit contents all distinct")
        for ref in refs:
            data = image.read(ref)
            equal(sha(data), ref["sha256"], "every expected audit byte string delivered, not summary-only success")
        verified = image.validate()
        equal(len(verified["effects"]), ordinal, "over-cap metadata artifact has complete selected authority/history/index relations")
        equal(verified["generation"]["last_request"], ordinal, "all real replay audits remain in the complete selected closure")
        transfer.release()
        w.close()


def lifecycle(h: Harness, kind: str, action: str) -> None:
    with h.session() as session:
        w = World(session, configuration=profile())
        w.batch([w.request(statement="frozen diagnostic source")])
        baseline = session.send({"op": "observe"})
        origin = {"op": kind, "paged": True}
        transfer = Transfer.from_reply(session.send(origin), session)
        equal(transfer.ident, id128(1), "run-local diagnostic sequence begins1 without entropy")
        section = "nodes" if kind == "export" else "events"
        check(transfer.totals[section] > 0, "positive nonempty section for frontier controls")
        if action == "invalid":
            session.send({**transfer.request(section, 0), "transfer_id": id128(999)}).err("invalid")
            session.send(transfer.request("events" if kind == "export" else "nodes", 0)).err("invalid")
            session.send(transfer.request(section, 1)).err("invalid")
            session.send(transfer.request(section, transfer.totals[section] + 1)).err("invalid")
            session.send({"op": "diagnostic-release", "transfer_id": transfer.ident, "ack": True}).err("invalid")
        elif action == "freeze":
            commands = [{"op": "batch", "commands": [NOOP]}, {"op": "enqueue", "ticket": id128(684002), "command": NOOP},
                        {"op": "clock", "clock_ms": 9, "monotonic_ms": 9}, profile()]
            for command in commands:
                session.send(command).err("busy", resource="diagnostic_active")
            session.send({"op": "export", "paged": True, "include_unselected": True}).err("busy", resource="diagnostic_active")
            equal(session.send({"op": "counter", "old": 0, "amount": 1}).ok(), {"value": 1}, "standalone counter stays stateless during diagnostic backpressure")
        elif action == "close":
            w.close()
            session.send(transfer.request(section, 0)).err("invalid")
            second = Transfer.from_reply(session.send({"op": "observe", "paged": True}), session)
            equal(second.ident, id128(2), "normal close aborts ownership without reusing transfer identity")
            second.collect()
            second.release()
            return
        equal(session.send(origin).ok(), transfer.start, "same-scope retry returns the identical frozen descriptor")
        if action == "abort":
            transfer.page(section, 0, retry=True)
            transfer.release(ack=False)
            check(not transfer.acknowledged, "explicit abandonment is not complete-artifact success")
        else:
            transfer.collect()
            if kind == "export":
                transfer.image().validate()
            else:
                rebuilt, _, _ = transfer.observation()
                equal(normalized_observation(rebuilt), normalized_observation(baseline), "invalid/competing controls leave complete model unchanged")
            transfer.release()
        session.send(transfer.request(section, 0)).err("invalid")
        session.send({"op": "diagnostic-release", "transfer_id": transfer.ident, "ack": False}).err("invalid")
        after = session.send({"op": "observe"})
        equal(normalized_observation(after), normalized_observation(baseline), "transfer/retry/refusal/release consumes no semantic fact/model event or exact model byte")
        next_view = Transfer.from_reply(session.send(origin), session)
        equal(next_view.ident, id128(2), "complete/aborted ids never rebound")
        next_view.release(ack=False)
        w.close()


def paused(h: Harness, hook: str, action: str) -> None:
    reference_counts = None
    with h.session() as control:
        reference_world = World(control, configuration=profile())
        reference_world.batch([reference_world.request(statement="pause source")])
        command = reference_world.request(statement="candidate after acknowledged base")
        reference_world.batch([command])
        reference_counts = control.send({"op": "observe"}).ok()["counts"]
        reference_world.close()
    with h.session() as session:
        w = World(session, configuration=profile())
        w.batch([w.request(statement="pause source")])
        command = w.request(statement="candidate after acknowledged base")
        expected, trial = batch_header(w.oracle, [command])
        before = session.send({"op": "observe"}).ok()
        occurrence = count(before, "write", "current_temp") + 1
        session.send({"op": "cut", "hook": hook, "role": "current_temp", "occurrence": occurrence}).ok()
        original = session.send({"op": "batch", "commands": [command]})
        equal(original.header["decision"], "pending", "real writer reaches the configured before/after target")
        frozen, _ = observation(original)
        view = Transfer.from_reply(session.send({"op": "observe", "paged": True}), session)
        view.collect()
        rebuilt = paused_reply(original, view)
        equal(normalized_observation(Reply({"op": "observe", "decision": "ok", "result": frozen, "blobs": original.header["blobs"]}, original.bodies)),
              normalized_observation(Reply({"op": "observe", "decision": "ok", "result": rebuilt.header["observation"], "blobs": rebuilt.header["blobs"]}, rebuilt.bodies)),
              "paged pause reconstructs every live/stable/pending image, empty directory alternative, counter and selector")
        stop = original.header["stopped"]
        wrong_choice = choose(rebuilt, current="old", names="stable") if action == "crash" else None
        session.send({
            "op": action,
            "stop_id": stop["stop_id"] + 1,
            **({"persistence": wrong_choice.persistence} if wrong_choice is not None else {}),
        }, wrong_choice.attachments if wrong_choice is not None else None).err("invalid")
        equal(session.send({"op": "observe", "paged": True}).ok(), view.start, "wrong stop leaves pause + transfer intact")
        if action == "continue":
            result = session.send({"op": "continue", "stop_id": stop["stop_id"]}).ok()
            equal(result, {"stop_id": stop["stop_id"], "pending": stop["pending"], "response": {"decision": "ok", "result": expected["result"]}},
                  "continue preserves the one original reply, no re-enqueue or hidden drain")
            session.send(view.request("model", 0)).err("invalid")
            after = session.send({"op": "observe"}).ok()
            equal(after["counts"], reference_counts, "paged before/after resume performs exactly the unpaused native calls")
            target = next(event for event in reversed(frozen["events"]) if event["kind"] in {"call_before", "call_after"}
                          and event.get("call") == "write" and event["role"] == "current_temp")
            for kind in ("call_before", "call_after"):
                equal(sum(event["kind"] == kind and event.get("call_id") == target["call_id"] for event in after["events"]), 1,
                      "before call executes once; after call never repeats")
            w.oracle = trial
        else:
            choice = choose(rebuilt, current="old", names="stable")
            chosen = choice.image.validate()["generation"]
            session.send({"op": "crash", "stop_id": stop["stop_id"], "persistence": choice.persistence}, choice.attachments).ok()
            session.send(view.request("model", 0)).err("invalid")
            result = session.send({"op": "recover"}).ok()
            equal(result["generation"], chosen["number"], "healthy recovery uses independently chosen reconstructed identities")
            image, _ = export(session)
            equal(image.closure(), choice.image.closure(), "recovery preserves exact chosen selected bytes")
        w.close()


def current_at_cut(h: Harness) -> None:
    with h.session() as session:
        w = World(session, configuration=profile())
        w.batch([w.request(statement="installed baseline")])
        command = w.request(statement="in-flight complete successor")
        session.send({"op": "cut", "hook": "current.replaced", "occurrence": 2}).ok()
        original = session.send({"op": "batch", "commands": [command]})
        equal(original.header["decision"], "pending", "cut after CURRENT replacement, before install")
        view = Transfer.from_reply(session.send({"op": "export", "paged": True}), session)
        view.collect()
        image = view.image()
        equal(view.start["snapshot"], summary(w.state), "export snapshot remains last installed summary")
        equal(image.selected()[0]["number"], w.state.generation + 1, "actual frozen CURRENT is the complete in-flight successor, not substituted summary")
        image.validate()
        session.send({"op": "continue", "stop_id": original.header["stopped"]["stop_id"]}).ok()
        session.send(view.request("nodes", 0)).err("invalid")
        w.close()


def reply_floor(h: Harness, budget: int) -> bool:
    with h.session() as session:
        w = World(session, configuration=profile(reply_bytes=budget))
        reply = session.send({"op": "enqueue", "ticket": id128(684010), "command": NOOP})
        accepted = reply.header["decision"] == "pending"
        if not accepted:
            reply.err("busy", resource="driver_reply")
        w.close()
    return accepted


def full_arena(h: Harness) -> None:
    low, high = 1, MAX
    check(reply_floor(h, high), "positive isolated reply-arena admission control")
    while low < high:
        middle = (low + high) // 2
        if reply_floor(h, middle):
            high = middle
        else:
            low = middle + 1
    with h.session() as session:
        w = World(session, configuration=profile(reply_bytes=low))
        equal(session.send({"op": "enqueue", "ticket": id128(684011), "command": NOOP}).header["decision"], "pending", "one waiting result fills calibrated reply arena")
        session.send({"op": "enqueue", "ticket": id128(684012), "command": NOOP}).err("busy", resource="driver_reply")
        view = Transfer.from_reply(session.send({"op": "export", "paged": True}), session)
        view.collect()
        view.release()
        session.send({"op": "batch", "commands": [NOOP]}).err("busy", resource="queue_pending")
        equal(session.send({"op": "completion", "ticket": id128(684011)}).header["decision"], "pending", "diagnostic cleanup did not drain the accepted head")
        w.close()


def read_fault_fired(before: dict[str, Any], after: dict[str, Any], target: int) -> bool:
    equal(target, count(before, "read") + 1, "fault targets the next role-omitted read occurrence")
    events = [event for event in after["events"] if event["kind"] == "call_after" and event.get("call") == "read"
              and event["seq"] > before["sequence"]]
    if count(after, "read") < target:
        equal(events, [], "unreached read has no fabricated native result")
        return False
    check(bool(events), "reached native read retains its fault observation")
    equal(events[0]["result"], {"ok": False, "errno": 5}, "next real role-omitted read receives the configured EIO")
    return True


def frozen_prefix(view: Transfer, source: Image) -> None:
    files, special = namespace(source)
    nodes = view.items["nodes"]
    equal(view.totals["nodes"], len(files) + len(special), "frozen descriptor names the entire exact namespace")
    equal(view.totals["acknowledgments"], len(source.acknowledgments), "frozen acknowledgment count is exact")
    unique_order(nodes, lambda item: (len(item["path"].split("/")), item["path"].encode()))
    by_file: dict[str, bytes] = {}
    directories = set()
    for node in nodes:
        path = node["path"]
        if "/" in path:
            check(path.rsplit("/", 1)[0] in directories, "partial node pages preserve parent-before-child order")
        if path in files:
            object_keys(node, {"path", "kind", "file"})
            equal(node["kind"], "regular", "partial regular node matches frozen source")
            check(ID.accepts(node["file"]) and int(node["file"], 16) > 0, "partial file identity is a positive checked id128")
            if node["file"] in by_file:
                equal(by_file[node["file"]], files[path], "optional interning shares exact bytes only")
            by_file[node["file"]] = files[path]
        else:
            check(path in special, "partial transfer never fabricates an outside node")
            equal({key: value for key, value in node.items() if key != "path"}, special[path], "partial special node is exact")
            if node["kind"] == "directory":
                directories.add(path)
    descriptors = view.items["files"]
    for ordinal, descriptor in enumerate(descriptors):
        object_keys(descriptor, {"id", "bytes", "sha256"})
        check(ordinal < len(by_file), "partial descriptor has a prior regular-node reference")
        ident = list(by_file)[ordinal]
        equal(descriptor, {"id": ident, "bytes": len(by_file[ident]), "sha256": sha(by_file[ident])}, "partial file descriptor preserves exact frozen bytes")
    if view.frontiers["nodes"] == view.totals["nodes"]:
        equal(view.totals["files"], len(by_file), "every frozen regular file is described exactly once")
        expected_parts = [(ident, offset) for ident, data in by_file.items() for offset in range(0, max(len(data), 1), view.chunk)]
        equal(view.totals["data"], len(expected_parts), "complete frozen part count, including empty files")
        for ordinal, part in enumerate(view.items["data"]):
            ident, offset = expected_parts[ordinal]
            equal((part["file"], part["offset"]), (ident, offset), "partial part ranges cannot skip/overlap/rebind source bytes")
            equal(view.parts[ordinal], by_file[ident][offset:offset + view.chunk], "every emitted partial raw byte equals the independent frozen source")
    equal(view.items["acknowledgments"], source.acknowledgments[:len(view.items["acknowledgments"])], "partial acknowledgment order never fabricated")


def read_fault(h: Harness, include: bool) -> None:
    source, _, _ = request_image()
    source.put_blob(b"unselected diagnostic source\x00\xff" * 257)
    expected = source if include else selected_scope(source)
    expected.validate()
    with h.session() as session:
        session.send(profile()).ok()
        source.import_into(session)
        installed = session.send({"op": "open"}).ok()
        equal(installed["generation"], source.selected()[1]["number"], "real startup validates the independent fault fixture")
        before, _ = observation(session.send({"op": "observe"}))
        check(count(before, "read") > 0, "positive owned-read family control before fault installation")
        target = count(before, "read") + 1
        equal(session.send({"op": "faults", "script": [{"call": "read", "occurrence": target, "result": {"errno": 5}}]}).ok(),
              {"installed": 1}, "preinstall next native read fault, before export materialization")
        reply = session.send({"op": "export", "include_unselected": include, "paged": True})
        view = None
        failed = reply.header["decision"] == "error"
        phase = "export" if failed else "page"
        if not failed:
            view = Transfer.from_reply(reply, session)
            frozen_prefix(view, expected)
            for section, total in view.totals.items():
                while view.frontiers[section] < total:
                    position = view.frontiers[section]
                    reply = session.send(view.request(section, position))
                    if reply.header["decision"] == "error":
                        failed = True
                        break
                    view.accept(reply, section, position)
                    frozen_prefix(view, expected)
                if failed:
                    break
        if failed:
            equal(reply.header["decision"], "error", "fault decides a typed error, never a partial successful fixture")
            check(reply.header["error"]["tag"] in {"io", "corrupt"}, "selected-source fault preserves its typed IO/corrupt identity")
            equal(reply.bodies, {}, "source-read refusal emits no fabricated byte attachment")
            if view is not None:
                check(not view.complete, "failed page never completes the declared artifact")
                session.send(view.request("nodes", 0)).err("invalid")
                session.send({"op": "diagnostic-release", "transfer_id": view.ident, "ack": False}).err("invalid")
        else:
            assert view is not None
            frozen_prefix(view, expected)
            equal(namespace(view.image()), namespace(expected), "even an unfired probe may return only the complete exact frozen source")
            view.release()
        after, _ = observation(session.send({"op": "observe"}))
        fired = read_fault_fired(before, after, target)
        session.measurements["diagnostic_read_fault"] = {"phase": phase if failed else "complete", "include_unselected": include,
                                                          "target": target, "read_before": count(before, "read"), "read_after": count(after, "read"),
                                                          "fired": fired, "complete": not failed,
                                                          "frontiers": view.frontiers if view is not None else {}}
        session.send({"op": "faults", "script": []}).ok()
        if not fired:
            session.send({"op": "close"}).ok()
            raise SetupError("diagnostic_read_fault_not_reached: all export/page sources cached before next owned read")
        check(failed, "a reached source fault never yields a successful complete transfer")
        fresh = Transfer.from_reply(session.send({"op": "export", "include_unselected": include, "paged": True}), session)
        if view is not None:
            check(int(fresh.ident, 16) > int(view.ident, 16), "failed transfer identity is retired, never repaired/rebound by a new capture")
        fresh.collect()
        recovered = fresh.image()
        equal(namespace(recovered), namespace(expected), "aborted ownership releases capacity; a new identity exports the original exact source")
        equal(recovered.acknowledgments, expected.acknowledgments, "diagnostic failure never acknowledges or loses writer work")
        fresh.release()
        session.send({"op": "close"}).ok()


def cases() -> list[Case]:
    out = [Case(f"D-small-inline-paged-{backend}", "T5", "E-A24b/E-A25b/blind1/V08/V15", lambda h, b=backend: small(h, b))
           for backend in ("pure", "model")]
    out.extend(Case(f"D-export-scope-include-unselected-{str(include).lower()}", "T5", "E-A24b/blind2/P03b", lambda h, i=include: scoped(h, i))
               for include in (False, True))
    out.extend(Case(f"D-export-read-fault-include-unselected-{str(include).lower()}", "T5", "E-A24b/blind3/Completion+errors", lambda h, i=include: read_fault(h, i))
               for include in (False, True))
    out.extend([Case("D-export-file-over-one-page-binary-and-empty", "T5", "E-A24b/blind2/Parts", large_file, slow=True),
                Case("D-export-aggregate-metadata-over-16MiB", "T5", "E-A24b/blind2/Paging", large_metadata, slow=True),
                Case("D-full-reply-arena-diagnostic-cleanup-and-queue-pending", "T3", "E-A24b/E-A34/E-A14", full_arena, slow=True),
                Case("D-pause-export-actual-CURRENT-not-installed-summary", "T4", "E-A24b/Identity/V16", current_at_cut)])
    for kind in ("export", "observe"):
        for action in ("invalid", "freeze", "abort", "close"):
            out.append(Case(f"D-{kind}-lifecycle-{action}", "T5", "E-A24b/blind3–4", lambda h, k=kind, a=action: lifecycle(h, k, a)))
    for hook in ("before.write", "after.write"):
        for action in ("continue", "crash"):
            out.append(Case(f"D-paged-pause-{hook}-{action}", "T4", "E-A24b/E-A25b/blind5/V06a/V16", lambda h, k=hook, a=action: paused(h, k, a)))

    def cross_run(h: Harness) -> None:
        for _ in range(2):
            with h.session() as session:
                w = World(session, configuration=profile())
                session.send({"op": "diagnostic-page", "transfer_id": id128(1), "section": "nodes", "position": 0}).err("invalid")
                view = Transfer.from_reply(session.send({"op": "export", "paged": True}), session)
                equal(view.ident, id128(1), "numeric id belongs to this channel/run, not a previous one")
                view.release(ack=False)
                w.close()
    out.append(Case("D-transfer-id-cross-run-has-no-live-handle", "T5", "E-A24b/Identity", cross_run))

    requests: list[tuple[str, dict[str, Any]]] = [("page", {"op": "diagnostic-page", "transfer_id": id128(1), "section": "nodes", "position": 0}),
                                                 ("release", {"op": "diagnostic-release", "transfer_id": id128(1), "ack": False})]
    for label, request in requests:
        variants = [("extra", {**request, "extra": 1})]
        variants.extend(("missing-" + key, {name: value for name, value in request.items() if name != key}) for key in request if key != "op")
        for key in set(request) - {"op"}:
            variants.append(("type-" + key, {**request, key: []}))
        for defect, bad in variants:
            def misuse(h: Harness, bad: dict[str, Any] = bad) -> None:
                capability(h)
                equal(h.process(["run", "--backend", "model"], frame(bad), expected_rc=2), b"", "new diagnostic schema misuse remains usage2")
            out.append(Case(f"D-schema-{label}-{defect}", "T5", "E-A24b/Grammar/V01", misuse))
    for op in ("export", "observe"):
        def invalid_paged(h: Harness, op: str = op) -> None:
            capability(h)
            equal(h.process(["run", "--backend", "model"], frame({"op": op, "paged": 1}), expected_rc=2), b"", "paged is strict Boolean, not integer")
        out.append(Case(f"D-schema-{op}-paged-Boolean", "T5", "E-A24b/Grammar", invalid_paged))
    for cut in ("length", "header", "count"):
        def incomplete(h: Harness, cut: str = cut) -> None:
            capability(h)
            valid = frame({"op": "counter", "old": 0, "amount": 1})
            request = frame({"op": "diagnostic-page", "transfer_id": id128(1), "section": "nodes", "position": 0})
            bad = request[:1] if cut == "length" else request[:30] if cut == "header" else request[:-1]
            output = h.process(["run", "--backend", "model"], valid + bad, expected_rc=2)
            equal(len(parse_frames(output)), 1, "truncated/EOF frame never fabricates a successful complete transfer")
        out.append(Case(f"D-schema-truncated-frame-{cut}", "T5", "E-A24b/Completion/V01", incomplete))
    for op in ("diagnostic-page", "diagnostic-release"):
        def unconfigured(h: Harness, op: str = op) -> None:
            capability(h)
            with h.session() as session:
                request = ({"op": op, "transfer_id": id128(1), "section": "nodes", "position": 0} if op == "diagnostic-page" else
                           {"op": op, "transfer_id": id128(1), "ack": False})
                session.send(request).err("invalid")
                equal(session.send({"op": "counter", "old": 0, "amount": 1}).ok(), {"value": 1}, "unconfigured new-op refusal leaves stateless allocator available")
        out.append(Case(f"D-configure-required-{op}", "T5", "E-M2/E-A24b", unconfigured))

    def incomplete_artifact(h: Harness) -> None:
        with h.session() as session:
            w = World(session, configuration=profile())
            w.batch([w.request(statement="EOF leaves an incomplete transfer")])
            view = Transfer.from_reply(session.send({"op": "export", "paged": True}), session)
            view.page("nodes", 0)
            check(not view.complete, "node/descriptor success alone has not delivered file data")
            session.finish()
            try:
                view.image()
            except Failure:
                pass
            else:
                raise Failure("EOF converted an incomplete transfer into a successful fixture")
    out.append(Case("D-EOF-after-partial-page-is-incomplete-artifact", "T5", "E-A24b/Completion", incomplete_artifact))
    return out


def synthetic(start: dict[str, Any], sections: dict[str, list[dict[str, Any]]], parts: dict[int, bytes], *, page_items: int = 1024) -> Transfer:
    start = copy.deepcopy(start)
    start["transfer"]["sections"] = [{"name": name, "total": len(sections.get(name, []))} for name in (EXPORT if start["transfer"]["kind"] == "export" else OBSERVATION)]
    consumer = Transfer(start)
    for section, total in consumer.totals.items():
        for position in range(0, max(total, 1), page_items):
            items = copy.deepcopy(sections.get(section, [])[position:position + page_items])
            bodies = {}
            if section == "data":
                for index, item in enumerate(items, position):
                    bodies[item["data"]] = parts[index]
            result = {"transfer_id": consumer.ident, "section": section, "position": position, "total": total, "items": items}
            if position + len(items) < total:
                result["next_position"] = position + len(items)
            header = {"op": "diagnostic-page", "decision": "ok", "result": result,
                      "blobs": [attachment(ident, data) for ident, data in bodies.items()]}
            reply = Reply(header, bodies)
            consumer.accept(reply, section, position)
            consumer.accept(reply, section, position)
    return consumer


def oracle_controls() -> None:
    before = {"sequence": 4, "events": [], "counts": [{"call": "read", "role": "current", "attempts": 3, "ok": 3, "errors": 0}]}
    equal(read_fault_fired(before, copy.deepcopy(before), 4), False, "cached read probe is unreached, never a passing injection")
    after = {"sequence": 6, "counts": [{"call": "read", "role": "current", "attempts": 4, "ok": 3, "errors": 1}],
             "events": [{"seq": 6, "kind": "call_after", "call": "read", "result": {"ok": False, "errno": 5}}]}
    equal(read_fault_fired(before, after, 4), True, "actual next-read EIO is a positive fault observation")
    for defect in ("missing-event", "successful-target", "fabricated-event"):
        bad = copy.deepcopy(after)
        if defect == "missing-event":
            bad["events"] = []
        elif defect == "successful-target":
            bad["events"][0]["result"] = {"ok": True, "value": 1}
        else:
            bad["counts"] = copy.deepcopy(before["counts"])
        try:
            read_fault_fired(before, bad, 4)
        except Failure:
            continue
        raise Failure("fault observer accepted a missing/wrong/fabricated native injection")
    rng = random.Random(240025)
    for ordinal in range(64):
        count_files = 1 + ordinal % 7
        chunk = (1, 2, 17, 65536)[ordinal % 4]
        size = (chunk - 1, chunk, chunk + 1, 2 * chunk + 1)[ordinal // 4 % 4]
        data = [rng.randbytes(size if ordinal >= 48 else rng.randrange(0, min(chunk * 3, 500) + 1)) for _ in range(count_files)]
        data[0] = b""
        nodes = [{"path": "LOCK", "kind": "regular", "file": id128(1)}]
        nodes.extend({"path": ".fvapi-tmp-" + id128(index), "kind": "regular", "file": id128(index + 1)} for index in range(1, count_files))
        nodes.sort(key=lambda item: item["path"].encode())
        ordered_ids = [item["file"] for item in nodes]
        files = [{"id": ident, "bytes": len(data[int(ident, 16) - 1]), "sha256": sha(data[int(ident, 16) - 1])} for ident in ordered_ids]
        part_items, raw = [], {}
        for descriptor in files:
            source = data[int(descriptor["id"], 16) - 1]
            for offset in range(0, max(len(source), 1), chunk):
                ident = id128(900000 + len(part_items))
                part_items.append({"file": descriptor["id"], "offset": offset, "data": ident})
                raw[len(part_items) - 1] = source[offset:offset + chunk]
        start = {"transfer": {"id": id128(1), "kind": "export", "chunk_bytes": chunk, "sections": []},
                 "snapshot": {"store_id": STORE_ID, "generation": 0, "last_operation": 0, "last_request": 0,
                              "last_answer": 0, "last_change_seq": 0, "catalog_revision": 0}, "include_unselected": True}
        consumer = synthetic(start, {"nodes": nodes, "files": files, "data": part_items}, raw)
        image = consumer.image()
        equal(image.files, {node["path"]: data[int(node["file"], 16) - 1] for node in nodes}, "generated binary/empty/chunk-boundary reference reassembly")
        consumer.maximal_pages()
        bad = copy.deepcopy(consumer)
        bad.items["data"][0]["offset"] = 1
        try:
            bad.files()
        except Failure:
            pass
        else:
            raise Failure("part-gap planted bad input escaped independent reassembly")
    control = {"root": 1, "parent": 0, "lock": 2, "selector": {"initialized": False, "renamed": False, "root_barrier": False}}
    images = [{"inode": inode, "device": 0, "type": "directory" if inode == 1 else "regular", "file": id128(ident)}
              for inode, ident in ((1, 1), (2, 2), (3, 3), (2, 4), (3, 5))]
    contents = [b"", b"", b"\x00\xff", b"pending", b"torn\x00"]
    file_descriptors = [{"id": id128(index + 1), "bytes": len(data), "sha256": sha(data)} for index, data in enumerate(contents)]
    data_items, raw = [], {}
    for index, data in enumerate(contents):
        for offset in range(0, max(len(data), 1), 2):
            ident = id128(910000 + len(data_items))
            data_items.append({"file": id128(index + 1), "offset": offset, "data": ident})
            raw[len(data_items) - 1] = data[offset:offset + 2]
    lock = {"parent": 1, "name": "LOCK", "inode": 2}
    current = {"parent": 1, "name": "CURRENT", "inode": 3}
    sections = {"model": [control], "counts": [], "events": [], "inodes": images[:3], "bindings": [current, lock],
                "file_windows": [{"inode": 2, "stable": images[1], "pending": 1}, {"inode": 3, "pending": 1}],
                "file_pending": [{"inode": 2, "position": 0, "image": images[3]}, {"inode": 3, "position": 0, "image": images[4]}],
                "directory_windows": [{"directory": 1, "stable": 1, "pending": 2}],
                "directory_stable": [{"directory": 1, "position": 0, "binding": lock}],
                "directory_pending": [{"directory": 1, "version": 0, "count": 0}, {"directory": 1, "version": 1, "count": 1}],
                "directory_pending_bindings": [{"directory": 1, "version": 1, "position": 0, "binding": current}],
                "files": file_descriptors, "data": data_items, "acknowledgments": [{"ticket": id128(42), "generation": 3}],
                "accepted": [{"position": 0, "ticket": id128(43)}]}
    start = {"transfer": {"id": id128(1), "kind": "observation", "chunk_bytes": 2, "sections": []},
             "epoch": 4, "after_sequence": 0, "sequence": 0, "model": True}
    consumer = synthetic(start, sections, raw)
    rebuilt, acks, accepted = consumer.observation()
    equal((acks, accepted), ([{"ticket": id128(42), "generation": 3}], [id128(43)]), "complete actual ack/accepted orders")
    model = rebuilt.ok()["model"]
    equal(model["directories"], [{"directory": 1, "stable": [lock], "pending": [[], [current]]}], "empty pending directory version retained at its exact position")
    check("stable" not in model["files"][1], "absent stable image remains absent, not an empty file")
    equal([rebuilt.bodies[item["data"]] for item in model["live"]["inodes"]], contents[:3], "live exact image byte references preserved")
    consumer.maximal_pages()
    defects = []
    for section, field, value in (("directory_pending", "version", 2), ("directory_pending", "count", 1),
                                  ("file_windows", "pending", 2), ("file_pending", "position", 1),
                                  ("files", "bytes", 1), ("files", "sha256", "0" * 64),
                                  ("data", "file", id128(999)), ("accepted", "position", 1)):
        bad = copy.deepcopy(consumer)
        bad.items[section][0][field] = value
        defects.append(bad)
    bad = copy.deepcopy(consumer)
    bad.frontiers["counts"] = -1
    defects.append(bad)
    for bad in defects:
        try:
            bad.observation()
        except Failure:
            continue
        raise Failure("planted window/version/part/count/partial-capture defect escaped reassembly")
    for mutation in ({"epoch": True}, {"sequence": 1, "after_sequence": 2}, {"extra": 0}):
        bad_start = {**consumer.start, **mutation}
        try:
            Transfer(bad_start)
        except Failure:
            continue
        raise Failure("planted descriptor schema/domain defect escaped reassembly")
    partial = Transfer(consumer.start)
    try:
        partial.observation()
    except Failure:
        pass
    else:
        raise Failure("descriptor-only observation counted as a complete fixture")
    image = genesis_image()
    check(bool(image.validate()), "positive selected scope oracle control")
    image.put_blob(b"orphan")
    check(len(selected_scope(image).files) < len(image.files), "default scope oracle drops actual orphan")
    nodes, bodies = image.nodes()
    nodes.sort(key=lambda node: (len(node["path"].split("/")), node["path"].encode()))
    source_bodies = dict(bodies)
    page_nodes, descriptors, parts, raw_parts = [], [], [], {}
    for node in nodes:
        if node["kind"] != "regular":
            page_nodes.append(node)
            continue
        ident = id128(len(descriptors) + 1)
        data = source_bodies[node["data"]]
        page_nodes.append({"path": node["path"], "kind": "regular", "file": ident})
        descriptors.append({"id": ident, "bytes": len(data), "sha256": sha(data)})
        for offset in range(0, max(len(data), 1), 3):
            part_id = id128(920000 + len(parts))
            parts.append({"file": ident, "offset": offset, "data": part_id})
            raw_parts[len(parts) - 1] = data[offset:offset + 3]
    start = {"transfer": {"id": id128(1), "kind": "export", "chunk_bytes": 3, "sections": []},
             "snapshot": {"store_id": STORE_ID, "generation": 0, "last_operation": 0, "last_request": 0,
                          "last_answer": 0, "last_change_seq": 0, "catalog_revision": 0}, "include_unselected": True}
    consumer = synthetic(start, {"nodes": page_nodes, "files": descriptors, "data": parts}, raw_parts)
    frozen_prefix(consumer, image)
    for defect in ("bytes", "offset"):
        bad = copy.deepcopy(consumer)
        if defect == "bytes":
            bad.parts[0] = b"fabricated"
        else:
            bad.items["data"][0]["offset"] = 1
        try:
            frozen_prefix(bad, image)
        except Failure:
            continue
        raise Failure("partial fault-path consumer accepted fabricated frozen bytes/offsets")
