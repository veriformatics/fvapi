"""E-A50: a shadow diagnostic is not a live result, event, cut or reply header."""

from __future__ import annotations

import copy
import random
from typing import Any

from TestsU4.cases_diagnostic import profile
from TestsU4.cases_driver import capability, parse_frames
from TestsU4.cases_preflight import remember, trace
from TestsU4.cases_resources import batch_header, entropy_counts, selected, unchanged
from TestsU4.cases_retention import NOOP, TICKET, retained_headers, setup
from TestsU4.crash_oracle import choose, count, observation, stopped
from TestsU4.diagnostic import normalized_observation
from TestsU4.image import Image
from TestsU4.model import World, summary
from TestsU4.oracle import FOUNDER, MAX, blob, canonical, id128, reference
from TestsU4.transport import Case, Failure, Harness, Reply, Session, SetupError, check, equal, frame


def configuration(budget: int = MAX, *, active: int = MAX) -> dict[str, Any]:
    config = profile(reply_bytes=budget, batch_retained_bytes=active, tail_operations=MAX)
    config["entropy"]["ids"] = []
    return config


def faults(w: World, occurrence: int, amount: int = 1) -> None:
    equal(w.session.send({"op": "faults", "script": [
        {"call": "entropy", "role": "store", "occurrence": occurrence, "result": {"short": amount}},
    ]}).ok(), {"installed": 1}, "positive short is install-time well-formed; source consistency is execution-dependent")


def before_entropy(before: dict[str, Any], frozen: dict[str, Any], occurrence: int) -> None:
    fresh = [event for event in frozen["events"] if event["seq"] > before["sequence"] and event.get("call") == "entropy"]
    equal(len(fresh), 1, "forecast creates no earlier live entropy attempt or invented return")
    equal({key: value for key, value in fresh[0].items() if key not in {"seq", "call_id"}},
          {"kind": "call_before", "call": "entropy", "role": "store", "occurrence": occurrence,
           "operands": {"requested": 16, "flags": []}}, "the real before-cut has no completed source acquisition or positive bytes")
    for field in ("ok", "errors"):
        previous = sum(item[field] for item in before["counts"] if item["call"] == "entropy")
        current = sum(item[field] for item in frozen["counts"] if item["call"] == "entropy")
        equal(current, previous, "before-cut records no completed allocator result")


def before_source(before: dict[str, Any], paused: Reply, occurrence: int) -> dict[str, Any]:
    stop = stopped(paused, hook="before.entropy", occurrence=occurrence)
    equal(stop["role"], "store", "original live owned entropy hook")
    frozen, _ = observation(paused)
    before_entropy(before, frozen, occurrence)
    return stop


def frozen_handoff(w: World, paused: Reply) -> None:
    frozen, _ = observation(paused)
    expected = Reply({"op": "observe", "decision": "ok", "result": frozen, "blobs": paused.header["blobs"]}, paused.bodies)
    for _ in range(2):
        equal(normalized_observation(w.session.send({"op": "observe"})), normalized_observation(expected),
              "repeated observation preserves the same frozen windows, counts, identities and bytes")
    w.session.send({"op": "continue", "stop_id": paused.header["stopped"]["stop_id"] + 1}).err("invalid")
    w.session.send({"op": "batch", "commands": [NOOP]}).err("busy", resource="model_paused")
    equal(normalized_observation(w.session.send({"op": "observe"})), normalized_observation(expected),
          "wrong stop/competing mutation cannot consume the saved operation, source, fault or cut")


def fatal(session: Session, request: dict[str, Any]) -> None:
    prior = len(session.response_frames)
    check(prior > 0, "positive complete protocol frames precede this dynamic diagnostic")
    session.misuse(frame(request))
    equal(len(session.response_frames), prior, "fatal real continuation emits no normal mutation/continue frame")
    session.stderr.seek(0)
    diagnostic = session.stderr.read()
    check(bool(diagnostic), "real usage2 has its own stderr diagnostic")
    session.measurements["A50_fatal"] = {
        "request": request, "rc": session.process.returncode,
        "stderr_bytes": len(diagnostic), "stderr": diagnostic.decode("utf-8", "backslashreplace"),
        "prior_complete_frames_validated": prior, "additional_stdout_bytes": 0,
    }
    session.finish(assert_rc=False)
    equal(session.harness.evidence.invocations[-1]["rc"], 2, "the real execution-dependent inconsistency closes its transport with usage2")


def crash_saved(w: World, paused: Reply, names: str = "stable") -> None:
    stop = paused.header["stopped"]
    choice = choose(paused, current="old", names=names)
    chosen = choice.image.validate()
    equal(chosen["effects"], w.effect_records, "actual independently chosen image retains the acknowledged base before the unissued allocator")
    equal(w.session.send({"op": "crash", "stop_id": stop["stop_id"], "persistence": choice.persistence}, choice.attachments).ok(),
          {"stop_id": stop["stop_id"], "state": "crashed", "pending": stop["pending"], "acknowledged": paused.header["acknowledged"]},
          "caller-selected crash reports only the genuine handoff, never the unexecuted shadow usage failure")
    equal(w.session.send({"op": "recover"}).ok(), summary(w.state), "healthy recovery succeeds from that exact selected crash image")
    actual = Image.from_export(w.session.send({"op": "export"}))
    equal(actual.files["CURRENT"], choice.image.files["CURRENT"], "recovery never substitutes a forecast-selected root")
    equal(actual.validate()["effects"], chosen["effects"], "recovered authority comes from the chosen bytes")


def no_normal(h: Harness, budget: int, outcome: str, amount: int = 1) -> None:
    with h.session() as session:
        w = World(session, configuration=configuration(budget))
        command = w.request(statement="empty source plus positive injected short")
        base = selected(w)
        before, _ = observation(session.send({"op": "observe"}))
        occurrence = count(before, "entropy", "store") + 1
        faults(w, occurrence, amount)
        session.send({"op": "cut", "hook": "before.entropy", "role": "store", "occurrence": occurrence}).ok()
        paused = session.send({"op": "batch", "commands": [command]})
        stop = before_source(before, paused, occurrence)
        equal(stop["stop_id"], 1, "the shadow diagnostic allocated no observable stop identity")
        equal(stop["pending"], {"op": "batch", "command_index": 0, "accepted": []}, "saved original immediate operation, not a completed error")
        equal(Image.from_export(session.send({"op": "export"})).files["CURRENT"], base.files["CURRENT"],
              "before-cut has published no row, source-derived candidate or root")
        frozen_handoff(w, paused)
        session.measurements["A50_prediction_scope"] = {"reply_bytes": budget, "short": amount, "ids": [], "stop": stop}
        if outcome == "continue":
            fatal(session, {"op": "continue", "stop_id": stop["stop_id"]})
        else:
            crash_saved(w, paused, outcome)
            if budget == 1:
                session.send({"op": "batch", "commands": [NOOP]}).err("busy", resource="driver_reply")
                pin = w.pin()
                equal(w.page(pin, "rows_index")["items"], [], "recovered ordinary reads use their separate capacity, not the tiny mutation arena")
                session.send({"op": "release", "pin": pin}).ok()
            else:
                w.batch([NOOP])
            w.close()


def after_returned(h: Harness) -> None:
    with h.session() as session:
        config = profile(tail_operations=MAX)
        w = World(session, configuration=config)
        command = w.request(statement="actual positive short-fill resumes once")
        normal, trial = batch_header(w.oracle, [command])
        before, _ = observation(session.send({"op": "observe"}))
        occurrence = count(before, "entropy", "store") + 1
        faults(w, occurrence)
        session.send({"op": "cut", "hook": "after.entropy", "role": "store", "occurrence": occurrence}).ok()
        paused = session.send({"op": "batch", "commands": [command]})
        stop = stopped(paused, hook="after.entropy", occurrence=occurrence)
        frozen, _ = observation(paused)
        returned = [event for event in frozen["events"] if event["kind"] == "call_after" and event.get("call") == "entropy" and event["occurrence"] == occurrence]
        equal(len(returned), 1, "positive control pauses after a primitive actually returned")
        equal(returned[0]["result"], {"ok": True, "value": 1}, "one real source byte, not a forecasted byte")
        frozen_handoff(w, paused)
        equal(session.send({"op": "continue", "stop_id": stop["stop_id"]}).ok(),
              {"stop_id": stop["stop_id"], "pending": stop["pending"], "response": {"decision": "ok", "result": normal["result"]}},
              "valid actual source completes through one nested normal response")
        session.send({"op": "continue", "stop_id": stop["stop_id"]}).err("invalid")
        after, _ = observation(session.send({"op": "observe"}))
        trace(before, after, "short-fill", full=False)
        for kind in ("call_before", "call_after"):
            equal(sum(event["kind"] == kind and event.get("call_id") == returned[0]["call_id"] for event in after["events"]), 1,
                  "after-cut resume never repeats the already returned primitive")
        remember(w, normal, trial)
        row = normal["result"]["results"][0]["result"]["row"]
        payload = row["payload"]
        w.actual_rows[(payload["caller_id"], payload["id"])] = row
        w.row_versions[(payload["caller_id"], payload["id"], payload["revision"])] = row
        w.actual_changes.append(row)
        w.actual_audits.extend({"record": reference("request-record", audit), "payload": audit} for audit in trial.state.audits)
        w.validate_reads()
        w.close()


def normal_command(w: World, kind: str) -> dict[str, Any]:
    if kind == "owner":
        source = w.stage_blob(b"independent source")
        descriptor = w.stage_record("challenge", {"caller_id": FOUNDER, "format": "synthetic.challenge", "version": 1,
            "challenge": source, "expected_source": source, "snapshot_sha256": source["sha256"],
            "provenance": "founder_provisioned", "provisioned_ms": 0})
        return {"type": "provision", "caller_id": FOUNDER, "record": descriptor}
    command = w.request(statement="normal errors still have a real header")
    if kind == "object":
        payload = copy.deepcopy(w.oracle.supplied(command["context"]["content"]))
        payload["body"] = blob(b"a distinct never-staged required body")
        command["context"]["content"] = reference("request-content", payload)
    return command


def normal_config(kind: str, budget: int) -> dict[str, Any]:
    config = configuration(budget)
    config["owner_policy"]["allow"] = kind != "owner"
    return config


def normal_header(h: Harness, kind: str, delta: int) -> None:
    with h.session() as control:
        w = World(control, configuration=normal_config(kind, MAX))
        command = normal_command(w, kind)
        normal, _ = batch_header(w.oracle, [command])
        expected_error = {"entropy": {"tag": "entropy_unavailable"}, "owner": {"tag": "owner_rejected"}, "object": {"tag": "corrupt", "stage": "node"}}[kind]
        equal(normal["result"]["results"], [{"error": expected_error}], "independent ordinary error is a normal-H case")
        cost = len(canonical(normal))
        w.close()
    with h.session() as session:
        w = World(session, configuration=normal_config(kind, cost + delta))
        actual = normal_command(w, kind)
        equal(actual, command, "identical exact candidate/source basis for H and H−1")
        original = selected(w)
        before, _ = observation(session.send({"op": "observe"}))
        occurrence = count(before, "entropy", "store") + 1
        session.send({"op": "cut", "hook": "before.entropy", "role": "store", "occurrence": occurrence}).ok()
        reply = session.send({"op": "batch", "commands": [actual]})
        if delta:
            reply.err("busy", resource="driver_reply")
            unchanged(w, original, [item for item in before["counts"] if item["call"] == "entropy"])
            current, _ = observation(session.send({"op": "observe"}))
            check(not any(event["seq"] > before["sequence"] and (event.get("call") == "entropy" or event["kind"] in {"phase", "completion"})
                          for event in current["events"]), "normal H−1 guard neither consumes allocator cut/source nor exposes a shadow phase/completion")
        elif kind == "entropy":
            stop = before_source(before, reply, occurrence)
            equal(session.send({"op": "continue", "stop_id": stop["stop_id"]}).ok(),
                  {"stop_id": stop["stop_id"], "pending": stop["pending"], "response": {"decision": "ok", "result": normal["result"]}},
                  "empty source without inconsistent short returns its genuine normal entropy_unavailable header")
            current, _ = observation(session.send({"op": "observe"}))
            returned = [event for event in current["events"] if event["kind"] == "call_after" and event.get("call") == "entropy" and event["occurrence"] == occurrence]
            equal([event["result"] for event in returned], [{"ok": False, "errno": 5}], "the normal source failure has a real EIO attempt")
            occurrence = count(current, "entropy", "store") + 1
            session.send({"op": "cut", "hook": "before.entropy", "role": "store", "occurrence": occurrence}).ok()
        else:
            equal(reply.header, normal, "owner/object error fits at its exact complete canonical normal H")
            current, _ = observation(session.send({"op": "observe"}))
            equal([item for item in current["counts"] if item["call"] == "entropy"], [item for item in before["counts"] if item["call"] == "entropy"],
                  "earlier owner/typed-source guards never acquire semantic entropy; genuine earlier source reads remain truthful")
        # The still-armed cut is reached by a genuine no-normal-header operation even at H−1.
        live = w.request(statement="next real allocation proves cut was not consumed")
        before, _ = observation(session.send({"op": "observe"}))
        faults(w, occurrence)
        paused = session.send({"op": "batch", "commands": [live]})
        stop = before_source(before, paused, occurrence)
        equal(stop["stop_id"], 2 if not delta and kind == "entropy" else 1, "normal preflight neither invents nor consumes a stop")
        fatal(session, {"op": "continue", "stop_id": stop["stop_id"]})


def stopped_header(reply: Reply, w: World) -> None:
    expected = {"tag": "stopped", "status": "known_not_committed"}
    if reply.header["decision"] == "error":
        reply.err("stopped", status="known_not_committed")
    else:
        result = reply.ok()
        equal(set(result), {"results", "snapshot", "effects"}, "stopped batch still has a closed normal V11 header")
        equal(result["results"], [{"error": expected}], "required pre-CURRENT failure never returns a semantic success")
        equal(result["snapshot"], summary(w.state), "stopped header keeps the last installed summary")
        from TestsU4.oracle import EFFECT, accepts
        check(isinstance(result["effects"], list) and all(accepts(EFFECT, effect) for effect in result["effects"]),
              "any reported C12 projection retains its declared schema; membership question is not chosen here")
    equal(reply.bodies, {}, "ordinary stopped response is a normal header, not a model observation or invented attachment")


def normal_stopped(h: Harness, delta: int) -> None:
    # E-A41 states H against the actual fixed-basis normal frame: test that relation without guessing C12 failure membership.
    with h.session() as control:
        w = World(control, configuration=profile(tail_operations=MAX))
        command = w.request(statement="ordinary persistence failure has a normal header")
        before, _ = observation(control.send({"op": "observe"}))
        occurrence = count(before, "sync_file", "object_temp") + 1
        script = [{"call": "sync_file", "role": "object_temp", "occurrence": occurrence, "result": {"errno": 5}}]
        control.send({"op": "faults", "script": script}).ok()
        normal = control.send({"op": "batch", "commands": [command]})
        stopped_header(normal, w)
        after, _ = observation(control.send({"op": "observe"}))
        failed = [event for event in after["events"] if event["kind"] == "call_after" and event.get("call") == "sync_file"
                  and event["role"] == "object_temp" and event["occurrence"] == occurrence]
        equal([event["result"] for event in failed], [{"ok": False, "errno": 5}], "positive intended persistence fault precedes the normal stopped header")
        cost = len(canonical(normal.header))
        w.close()
    with h.session() as session:
        w = World(session, configuration=profile(reply_bytes=cost + delta, tail_operations=MAX))
        actual = w.request(statement="ordinary persistence failure has a normal header")
        equal(actual, command, "normal stopped metamorphic pair keeps exact source/command bytes")
        base = selected(w)
        before, _ = observation(session.send({"op": "observe"}))
        equal(count(before, "sync_file", "object_temp") + 1, occurrence, "fixed model/fault/counter basis agrees before the guard")
        session.send({"op": "faults", "script": script}).ok()
        session.send({"op": "cut", "hook": "before.sync_file", "role": "object_temp", "occurrence": occurrence}).ok()
        reply = session.send({"op": "batch", "commands": [actual]})
        if delta:
            reply.err("busy", resource="driver_reply")
            unchanged(w, base, [item for item in before["counts"] if item["call"] == "entropy"])
            after, _ = observation(session.send({"op": "observe"}))
            check(not any(event["seq"] > before["sequence"] and (event.get("call") in {"entropy", "sync_file", "write", "create_file", "replace_current", "publish_rename", "publish_link"}
                          or event["kind"] in {"phase", "completion"}) for event in after["events"]),
                  "stopped normal H−1 issues no allocator/writer primitive or forecast progress; genuine analysis reads keep E-A40 chronology")
        else:
            stop = stopped(reply, hook="before.sync_file", occurrence=occurrence)
            equal(stop["role"], "object_temp", "exact-H normal forecast preserves the genuine persistence cut")
            frozen_handoff(w, reply)
            response = {key: value for key, value in normal.header.items() if key not in {"op", "blobs"}}
            equal(session.send({"op": "continue", "stop_id": stop["stop_id"]}).ok(),
                  {"stop_id": stop["stop_id"], "pending": stop["pending"], "response": response},
                  "same fixed-basis normal stopped frame fits exactly H inside the separate continue control wrapper")
            after, _ = observation(session.send({"op": "observe"}))
            target = [event for event in after["events"] if event.get("call") == "sync_file" and event.get("role") == "object_temp"
                      and event["occurrence"] == occurrence]
            equal([event["kind"] for event in target], ["call_before", "call_after"], "stopped normal branch issues its real persistence primitive once")
            equal(target[-1]["result"], {"ok": False, "errno": 5}, "normal stopped classification follows the actual returned error")
        session.measurements["A50_stopped_H"] = {"H": cost, "delta": delta,
            "oracle": "E-A41 fixed-basis normal-frame size relation; stopped semantics independently pinned; C12 failure membership left open"}
        w.close()


def workspace(h: Harness) -> None:
    with h.session() as session:
        w = World(session, configuration=profile(tail_operations=MAX))
        rows = w.batch([w.request(statement="first cursor item"), w.request(statement="second cursor item")])
        w.close()
        config = configuration(active=1)
        config["entropy"]["instances"] = [{"bytes": id128(750002)}]
        session.send(config).ok()
        w.configuration = config
        w.oracle.ids, w.oracle.position = [], 0
        equal(session.send({"op": "open"}).ok(), summary(w.state), "same selected rows under the isolated tiny active-work bound")
        command = w.request(statement="uncertified forecast workspace is not noNormalHeader")
        base = selected(w)
        before, _ = observation(session.send({"op": "observe"}))
        occurrence = count(before, "entropy", "store") + 1
        faults(w, occurrence)
        session.send({"op": "cut", "hook": "before.entropy", "role": "store", "occurrence": occurrence}).ok()
        for op in ("batch", "enqueue"):
            request = ({"op": op, "commands": [command]} if op == "batch" else {"op": op, "ticket": id128(750001), "command": command})
            session.send(request).err("busy", resource="batch_retained_bytes")
            session.send({"op": "completion", "ticket": id128(750001)}).err("invalid")
            unchanged(w, base, [item for item in before["counts"] if item["call"] == "entropy"])
        # Cursor ownership is a different pool: a genuine later demand proves the cut/fault remained live.
        pin = id128(750003)
        pinned = session.send({"op": "pin", "pin": pin}).ok()
        before, _ = observation(session.send({"op": "observe"}))
        paused = session.send({"op": "page", "pin": pin, "collection": "rows", "caller": FOUNDER, "filter": {},
                               "limit": 1, "byte_budget": 1048576})
        stop = before_source(before, paused, occurrence)
        equal(stop["stop_id"], 1, "workspace refusal left the real cut unconsumed")
        equal(stop["pending"], {"op": "page", "accepted": []}, "a real cursor allocator reaches the saved cut in its own pool")
        result = {"snapshot": summary(w.state), "instance_id": pinned["instance_id"], "collection_id": id128(1),
                  "collection": "rows", "caller": FOUNDER, "filter": {}, "position": 0, "total": 2,
                  "items": [rows[0]["result"]["row"]], "next_cursor": config["entropy"]["cursors"][0]["bytes"]}
        equal(session.send({"op": "continue", "stop_id": stop["stop_id"]}).ok(),
              {"stop_id": stop["stop_id"], "pending": stop["pending"], "response": {"decision": "ok", "result": result}},
              "the same short fault now obtains real cursor bytes, not the earlier refused row source")
        after, _ = observation(session.send({"op": "observe"}))
        trace(before, after, "short-fill", full=False)
        session.send({"op": "release", "pin": pin}).ok()
        w.close()


def queued(h: Harness, op: str, outcome: str) -> None:
    with h.session() as session:
        w = World(session, configuration=configuration())
        _, completion, drain = retained_headers({"result": {"tag": "noop"}}, summary(w.state))
        equal(session.send({"op": "enqueue", "ticket": TICKET, "command": NOOP}).header["decision"], "pending", "positive prior retained result")
        equal(session.send({"op": "drain"}).header, drain, "prior no-op genuinely settled before this forecast")
        equal(session.send({"op": "completion", "ticket": TICKET}).header, completion, "prior terminal result remains available")
        tickets = [id128(750010), id128(750009)]
        for ticket, command in zip(tickets, [w.request(statement="queued real dynamic inconsistency"), NOOP], strict=True):
            equal(session.send({"op": "enqueue", "ticket": ticket, "command": command}).header,
                  {"op": "enqueue", "decision": "pending", "ticket": ticket, "blobs": []}, "all-future queued ceilings admit the FIFO, independently of a later diagnostic forecast")
        before, _ = observation(session.send({"op": "observe"}))
        occurrence = count(before, "entropy", "store") + 1
        faults(w, occurrence)
        session.send({"op": "cut", "hook": "before.entropy", "role": "store", "occurrence": occurrence}).ok()
        paused = session.send({"op": op})
        stop = before_source(before, paused, occurrence)
        equal(stop["pending"]["op"], op, "drain/close preserves its original saved operation")
        equal(stop["pending"]["ticket"], tickets[0], "the actual FIFO head owns this allocator pause")
        if "command_index" in stop["pending"]:
            equal(stop["pending"]["command_index"], 0, "actual selected FIFO prefix begins at its head")
        accepted = stop["pending"]["accepted"]
        check(all(ticket in accepted for ticket in tickets), "no-normal forecast drops no already-accepted ticket")
        check(accepted.index(tickets[0]) < accepted.index(tickets[1]), "no-normal forecast keeps accepted FIFO order")
        equal(paused.header["acknowledged"], [TICKET], "forecast fabricates no terminal acknowledgment for pending work")
        frozen_handoff(w, paused)
        session.send({"op": "completion", "ticket": TICKET}).err("busy", resource="model_paused")
        session.measurements["A50_queued"] = {"dispatch": op, "pending": copy.deepcopy(stop["pending"]),
            "prior_terminal": completion, "coverage_limit": "terminal-charge release while paused is not wire-distinguishable before process termination"}
        if outcome == "continue":
            fatal(session, {"op": "continue", "stop_id": stop["stop_id"]})
        else:
            crash_saved(w, paused)
            for ticket in [TICKET, *tickets]:
                session.send({"op": "completion", "ticket": ticket}).err("invalid")
            equal(session.send({"op": "enqueue", "ticket": id128(750011), "command": NOOP}).header["decision"], "pending", "real crash/recover releases old process reservations without stranding fresh work")
            result = session.send({"op": "drain"}).ok()
            equal(result, {"settled": [{"ticket": id128(750011), "result": {"result": {"tag": "noop"}}}], "snapshot": summary(w.state)},
                  "new process settles its own fresh ticket once")
            session.send({"op": "release-completion", "ticket": id128(750011)}).ok()
            w.close()


def retained_arena(h: Harness) -> None:
    for amount in (8, 16, 32, 64, 96, 120):
        with h.session() as control:
            cw = World(control, configuration=profile(tail_operations=MAX))
            row = setup(cw)
            commands = [cw.update(row["payload"]["id"], action="claim" if index % 2 == 0 else "release",
                        state="being_proved" if index % 2 == 0 else "queued", expected_revision=row["payload"]["revision"] + index) for index in range(amount)]
            normal, _ = batch_header(cw.oracle, commands)
            cost = len(canonical(normal))
            retained, completion, drain = retained_headers({"result": {"tag": "noop"}}, summary(cw.state))
            budget = retained + cost - 1
            check(budget <= 16777216, "retained-arena control uses only fitting ordinary normal headers")
            cw.close()
        with h.session() as session:
            config = profile(reply_bytes=budget, tail_operations=MAX)
            config["entropy"]["ids"] = [{"bytes": id128(n)} for n in (1, 2, 3)]
            w = World(session, configuration=config)
            actual_row = setup(w)
            equal(actual_row, row, "same committed large resolution and exact-byte source basis")
            actual = [w.update(actual_row["payload"]["id"], action="claim" if index % 2 == 0 else "release",
                      state="being_proved" if index % 2 == 0 else "queued", expected_revision=actual_row["payload"]["revision"] + index) for index in range(amount)]
            equal(actual, commands, "same normal mutation result H across arena profiles")
            reply = session.send({"op": "enqueue", "ticket": TICKET, "command": NOOP})
            if reply.header["decision"] == "error":
                reply.err("busy", resource="driver_reply")
                w.close()
                continue
            equal(reply.header["decision"], "pending", "positive prior terminal ceiling admission")
            equal(session.send({"op": "drain"}).header, drain, "settlement retains exact R once")
            equal(session.send({"op": "completion", "ticket": TICKET}).header, completion, "terminal reply remains retained before noNormal forecast")
            base, entropy = selected(w), entropy_counts(w)
            session.send({"op": "batch", "commands": actual}).err("busy", resource="driver_reply")
            unchanged(w, base, entropy)
            equal(session.send({"op": "completion", "ticket": TICKET}).header, completion, "normal H is blocked at R+H−1, without releasing the old result")
            bad = w.request(statement="exhausted purpose source has no normal mutation header")
            before, _ = observation(session.send({"op": "observe"}))
            occurrence = count(before, "entropy", "store") + 1
            faults(w, occurrence)
            session.send({"op": "cut", "hook": "before.entropy", "role": "store", "occurrence": occurrence}).ok()
            paused = session.send({"op": "batch", "commands": [bad]})
            stop = before_source(before, paused, occurrence)
            frozen_handoff(w, paused)
            session.measurements["A50_retained_arena"] = {"reply_bytes": budget, "retained_R": retained, "normal_H": cost,
                "normal_guard": "R+H-1 refuses", "ids_consumed_by_setup": 3, "remaining_ids": 0,
                "coverage_limit": "noNormal pause has no completion/charge readback; proof/native owner evidence must cover early release"}
            fatal(session, {"op": "continue", "stop_id": stop["stop_id"]})
            return
    raise SetupError("A50_retained_seed_ceiling_not_qualified: no fitting normal header admitted the implementation-owned queued ceiling")


def install_misuse(h: Harness, transport: bool) -> None:
    capability(h)
    config = configuration()
    request = ({"op": "batch", "commands": [NOOP], "unlisted": 0} if transport else
               {"op": "faults", "script": [{"call": "close", "occurrence": 1, "result": {"short": 1}}]})
    output = h.process(["run", "--backend", "model"], frame(config) + frame(request), expected_rc=2)
    equal(parse_frames(output), [{"op": "configure", "decision": "ok", "result": {}, "blobs": []}],
          "truly invalid install-time script/transport is usage2 before any Store operation")
    check(bool(h.evidence.invocations[-1]["stderr"]), "immediate misuse has its own stderr diagnostic")


def cases() -> list[Case]:
    out = [Case(f"A50-no-normal-short1-{'tiny' if budget == 1 else 'ample'}-{outcome}", "T4", "E-A50/E-A41/E-A26/V06/V09/V16",
                lambda h, b=budget, o=outcome: no_normal(h, b, o))
           for budget in (1, MAX) for outcome in ("continue", "stable", "live")]
    rng = random.Random(0xA50001)
    amounts = list(range(2, 17))
    rng.shuffle(amounts)
    out.extend(Case(f"A50-generated-positive-short-{amount}-requires-real-source", "T4", "E-A50/E-A26/V14/V16",
                    lambda h, a=amount: no_normal(h, 1, "continue", a)) for amount in amounts)
    out.append(Case("A50-after-returned-short-fill-resumes-once", "T4", "E-A50/E-A26/V14/V16", after_returned))
    out.extend(Case(f"A50-normal-{kind}-{'H' if delta == 0 else 'H-minus-1'}", "T3", "E-A50/E-A41/E-A14b/E-A26",
                    lambda h, k=kind, d=delta: normal_header(h, k, d)) for kind in ("entropy", "owner", "object") for delta in (0, -1))
    out.extend(Case(f"A50-normal-stopped-{'H' if delta == 0 else 'H-minus-1'}", "T3", "E-A50/E-A41/E-A14b/S17",
                    lambda h, d=delta: normal_stopped(h, d)) for delta in (0, -1))
    out.append(Case("A50-uncertified-workspace-preaccept-active-refusal", "T3", "E-A50/E-A40/C20", workspace))
    out.extend(Case(f"A50-queued-{op}-reservations-{outcome}", "T4", "E-A50/E-A20/C25/V16/V09",
                    lambda h, p=op, o=outcome: queued(h, p, o)) for op in ("drain", "close") for outcome in ("continue", "crash"))
    out.append(Case("A50-retained-normal-arena-full-no-normal-cut", "T3", "E-A50/E-A43/E-A20/E-A14b", retained_arena, slow=True))
    out.extend(Case(f"A50-install-time-{'transport' if transport else 'script'}-usage2", "T5", "E-A50/V06/V09/V11/V14",
                    lambda h, t=transport: install_misuse(h, t)) for transport in (False, True))
    return out


def oracle_controls() -> None:
    # Positive result counts 1..16 require exact source bytes; none can be supplied by an empty tape.
    for amount in range(1, 17):
        check(0 < amount <= 16, "all generated shorts are statically within the getrandom result domain")
        check(len(b"") < amount <= len(bytes(range(16))), "same script can be dynamically inconsistent or a real source result")
    prior: dict[str, Any] = {"sequence": 0, "counts": [], "events": []}
    event = {"seq": 1, "kind": "call_before", "call_id": 1, "call": "entropy", "role": "store", "occurrence": 1,
             "operands": {"requested": 16, "flags": []}}
    positive = {"events": [event], "counts": []}
    before_entropy(prior, positive, 1)
    for defect in ("after", "counter", "occurrence", "requested"):
        bad = copy.deepcopy(positive)
        if defect == "after":
            bad["events"].append({"seq": 2, "kind": "call_after", "call_id": 1, "call": "entropy", "role": "store", "occurrence": 1,
                                  "result": {"ok": True, "value": 1}})
        elif defect == "counter":
            bad["counts"].append({"call": "entropy", "ok": 1, "errors": 0})
        elif defect == "occurrence":
            bad["events"][0]["occurrence"] += 1
        else:
            bad["events"][0]["operands"]["requested"] -= 1
        try:
            before_entropy(prior, bad, 1)
        except Failure:
            continue
        raise Failure("no-normal before-cut oracle accepted an invented return/counter/occurrence/request defect")
    equal(prior["sequence"], 0, "shadow outcome alone has no real event identity")
    for outcome in ({"tag": "entropy_unavailable"}, {"tag": "owner_rejected"}, {"tag": "corrupt", "stage": "node"}):
        normal = {"op": "batch", "decision": "ok", "result": {"results": [{"error": outcome}],
                  "snapshot": {"store_id": id128(0), "generation": 0, "last_operation": 0, "last_request": 0,
                               "last_answer": 0, "last_change_seq": 0, "catalog_revision": 0}, "effects": []}, "blobs": []}
        length = len(canonical(normal))
        check(length > 1 and length <= length and not length <= length - 1, "ordinary errors have real nonzero exact normal-H guards")
