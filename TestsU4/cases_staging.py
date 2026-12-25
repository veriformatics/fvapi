"""E-A45: same-run staged sources survive orderly lifecycle/pause, never gain membership."""

from __future__ import annotations

import copy
from dataclasses import dataclass
from typing import Any

from TestsU4.candidates import Candidates, Draft
from TestsU4.cases_diagnostic import namespace, paused_reply, profile
from TestsU4.cases_domains import rejected
from TestsU4.cases_epochs import capture, epoch_profile, with_ack
from TestsU4.cases_resources import entropy_counts
from TestsU4.command_plan import batch_plan
from TestsU4.crash_oracle import choose, count, observation, stopped
from TestsU4.diagnostic import Transfer
from TestsU4.image import Image
from TestsU4.model import SerialOracle, World, summary
from TestsU4.oracle import FOUNDER, RAW, canonical, envelope, id128, reference
from TestsU4.transport import Case, Harness, check, equal

NOOP = {"type": "noop", "caller_id": FOUNDER}


@dataclass
class Sources:
    archive: dict[str, Any]
    raw: dict[str, Any]
    record: dict[str, Any]
    draft: Draft
    admission: dict[str, Any]
    provision: dict[str, Any]
    bytes: dict[str, bytes]


def stage_sources(w: World, *, data: bytes = RAW, rows: bool = False) -> Sources:
    facts = Candidates(w)
    facts.provision()
    if rows:
        w.batch([w.request(statement="selected first row"), w.request(statement="selected second row")])
    archive = w.stage_blob(data)
    raw_data = b"private candidate\x00\xff\r\n"
    raw = w.stage_blob(raw_data)
    assert facts.challenge_ref is not None
    descriptor = copy.deepcopy(w.oracle.supplied(facts.challenge_ref))
    descriptor["challenge"] = raw
    record = w.stage_record("challenge", descriptor)
    draft = facts.draft("staged-entry")
    receipt = copy.deepcopy(w.oracle.supplied(draft.receipt))
    receipt["binding"].update(archive=archive, unpacked_bytes=len(data) * 2)
    receipt_ref = w.stage_record("admission-receipt", receipt)
    entry = {**copy.deepcopy(draft.entry), "archive": archive, "unpacked_bytes": len(data) * 2, "admission": receipt_ref}
    draft = Draft(entry, w.stage_record("entry-revision", entry), receipt_ref, draft.evidence)
    admission = facts.admit(draft)
    expected_bytes = {Image().path(archive): data, Image().path(raw): raw_data,
                      Image().path(record): canonical(envelope("challenge", descriptor)),
                      Image().path(draft.record): canonical(envelope("entry-revision", entry)),
                      Image().path(receipt_ref): canonical(envelope("admission-receipt", receipt))}
    return Sources(archive, raw, record, draft, admission, {"type": "provision", "caller_id": FOUNDER, "record": record}, expected_bytes)


def fresh_config(w: World, serial: int, *, allow: bool = True) -> dict[str, Any]:
    config = copy.deepcopy(w.configuration)
    config["owner_policy"]["allow"] = allow
    for index, purpose in enumerate(("ids", "cursors", "temporaries", "instances"), 1):
        base = serial * 1000000 + index * 10000
        config["entropy"][purpose] = [{"bytes": id128(base + offset)} for offset in range(32 if purpose == "instances" else 1024)]
    return config


def install_facts(w: World, config: dict[str, Any]) -> None:
    w.configuration = {key: copy.deepcopy(value) for key, value in config.items() if key != "capture_ack"}
    w.oracle.ids = copy.deepcopy(config["entropy"]["ids"])
    w.oracle.position = 0
    w.oracle.allow = config["owner_policy"]["allow"]
    w.clock = config["clock_ms"]


def reopen(w: World, serial: int, *, allow: bool = True) -> None:
    config = fresh_config(w, serial, allow=allow)
    w.session.send(config).ok()
    install_facts(w, config)
    equal(w.session.send({"op": "open"}).ok(), summary(w.state), "real startup adopts selected bytes without replacing private candidate sources")


def deny_sources(w: World, pin: str, sources: Sources) -> None:
    before = w.session.send({"op": "observe"}).ok()["counts"]
    for ref in (sources.archive, sources.raw, sources.record, sources.draft.record, sources.draft.receipt):
        w.session.send({"op": "read-object", "pin": pin, "reference": ref}).err("caller_reference")
    equal(w.session.send({"op": "observe"}).ok()["counts"], before, "unselected candidate refs refuse before file observation")
    selected = Image.from_export(w.session.send({"op": "export"}))
    for path in sources.bytes:
        check(path not in selected.files, "selected export never grants candidate membership through staging retention")


def selected_sources(w: World, sources: Sources) -> None:
    selected = Image.from_export(w.session.send({"op": "export"}))
    equal(selected.validate()["effects"], w.effect_records, "selection uses the exact independent command history")
    for path, data in sources.bytes.items():
        equal(selected.files.get(path), data, "every selected candidate keeps its original exact bytes across lifecycle boundaries")
    pin = w.pin()
    for ref in (sources.archive, sources.raw, sources.record, sources.draft.record, sources.draft.receipt):
        equal(w.object(pin, ref), sources.bytes[selected.path(ref)], "ordinary selected read returns the retained typed source exactly")
    w.session.send({"op": "release", "pin": pin}).ok()


def terminal_noop(w: World, ticket: str) -> None:
    equal(w.session.send({"op": "enqueue", "ticket": ticket, "command": NOOP}).header["decision"], "pending", "positive retained ticket before lifecycle cleanup")
    equal(w.session.send({"op": "drain"}).ok(), {"settled": [{"ticket": ticket, "result": {"result": {"tag": "noop"}}}],
                                               "snapshot": summary(w.state)}, "no-op settles without selecting any staged source")
    equal(w.session.send({"op": "completion", "ticket": ticket}).ok(), {"ticket": ticket, "result": {"result": {"tag": "noop"}}}, "terminal completion is really retained before close")


def orderly(h: Harness, variant: str) -> None:
    with h.session() as session:
        w = World(session, configuration=profile())
        data = (bytes(range(256)) * 257)[:65537] if variant == "handles" else RAW
        sources = stage_sources(w, data=data, rows=variant == "handles")
        pin = w.pin()
        old_instance = session.send({"op": "pin", "pin": id128(889990)}).ok()["instance_id"]
        cursor = w.page(pin, "rows", limit=1).get("next_cursor") if variant == "handles" else None
        ticket = id128(889991)
        if variant == "handles":
            check(cursor is not None, "two retained rows force a live old-instance cursor")
            terminal_noop(w, ticket)
        deny_sources(w, pin, sources)
        before = Image.from_export(session.send({"op": "export", "include_unselected": True}))
        baseline = summary(w.state)
        w.close()
        closed_observation = session.send({"op": "observe"}).ok()
        attachment = id128(889992)
        session.send({"op": "stage", "class": "blob", "id": attachment}, [(attachment, b"closed-stage")]).err("closed")
        session.send({"op": "batch", "commands": [sources.admission]}).err("closed")
        session.send({"op": "enqueue", "ticket": id128(889993), "command": sources.provision}).err("closed")
        session.send({"op": "pin", "pin": id128(889994)}).err("closed")
        equal(session.send({"op": "observe"}).ok(), closed_observation, "closed operations produce no syscall/entropy/semantic progress")
        if variant == "invalid-config":
            bad = fresh_config(w, 1, allow=False)
            bad["limits"]["queue_commands"] = 0
            session.send(bad).err("invalid")
        if variant == "no-config":
            equal(session.send({"op": "open"}).ok(), baseline, "orderly open alone preserves every supplied source")
        else:
            reopen(w, 1, allow=False)
            session.send({"op": "read", "pin": pin, "collection": "rows_index", "caller": FOUNDER, "filter": {}}).err("invalid")
            if cursor is not None:
                session.send({"op": "page", "cursor": cursor, "collection": "rows", "caller": FOUNDER, "filter": {}, "limit": 1,
                              "byte_budget": 1048576}).err("invalid")
                session.send({"op": "completion", "ticket": ticket}).err("invalid")
                session.send({"op": "release-completion", "ticket": ticket}).err("invalid")
            current_pin = w.pin()
            deny_sources(w, current_pin, sources)
            session.send({"op": "release", "pin": current_pin}).ok()
            entropy = entropy_counts(w)
            rejected(w, sources.admission, "owner_rejected")
            rejected(w, sources.provision, "owner_rejected")
            equal(entropy_counts(w), entropy, "new rejecting owner changes validation only, never old bytes or fact positions")
            after = Image.from_export(session.send({"op": "export", "include_unselected": True}))
            equal(namespace(after), namespace(before), "orderly close/configure/open plus owner rejection leave the whole physical namespace unchanged")
            w.close()
            reopen(w, 2)
        new_pin = id128(889995)
        new_instance = session.send({"op": "pin", "pin": new_pin}).ok()["instance_id"]
        check(new_instance != old_instance, "new Store instance does not retain an old pin/cursor capability")
        session.send({"op": "release", "pin": new_pin}).ok()
        w.batch([sources.admission])
        w.batch([sources.provision])
        selected_sources(w, sources)
        w.validate_reads()
        w.close()


def next_hook(obs: dict[str, Any], hook: str, role: str | None = None) -> int:
    if hook.startswith(("before.", "after.")):
        return count(obs, hook.split(".", 1)[1], role) + 1
    return 1 + sum(event["kind"] == "phase" and event.get("hook") == hook and (role is None or event["role"] == role) for event in obs["events"])


def install_plan(w: World, normal: dict[str, Any], trial: SerialOracle) -> None:
    w.oracle = trial
    w.effect_records.extend(copy.deepcopy(normal["effects"]))
    for effect in normal["effects"]:
        if "entry" in effect:
            payload = trial.supplied(effect["entry"])
            w.actual_entries[(payload["id"], payload["revision"])] = {"record": effect["entry"], "payload": payload}
        if "request" in effect:
            payload = next(p for p in trial.state.audits if reference("request-record", p) == effect["request"])
            w.actual_audits.append({"record": effect["request"], "payload": payload})


def pause(h: Harness, hook: str) -> None:
    control_counts = None
    with h.session() as control:
        cw = World(control, configuration=profile())
        cs = stage_sources(cw)
        cw.pin()
        cw.batch([cs.admission])
        control_counts = control.send({"op": "observe"}).ok()["counts"]
        cw.close()
    with h.session() as session:
        w = World(session, configuration=profile())
        sources = stage_sources(w)
        old_pin = w.pin()
        normal, trial = batch_plan(w.oracle, [sources.admission])
        before = session.send({"op": "observe"}).ok()
        role = "object_temp" if hook.startswith(("before.", "after.")) else None
        occurrence = next_hook(before, hook, role)
        request = {"op": "cut", "hook": hook, "occurrence": occurrence}
        if role is not None:
            request["role"] = role
        session.send(request).ok()
        original = session.send({"op": "batch", "commands": [sources.admission]})
        stop = stopped(original, hook=hook, occurrence=occurrence)
        frozen, _ = observation(original)
        view = Transfer.from_reply(session.send({"op": "observe", "paged": True}), session)
        view.collect()
        session.send({"op": "continue", "stop_id": stop["stop_id"] + 1}).err("invalid")
        equal(session.send({"op": "observe", "paged": True}).ok(), view.start, "wrong stop leaves the exact same paused source transfer")
        continued = session.send({"op": "continue", "stop_id": stop["stop_id"]}).ok()
        equal(continued, {"stop_id": stop["stop_id"], "pending": stop["pending"], "response": {"decision": "ok", "result": normal}},
              "pause keeps the saved operation and every pre-pause staged source without restaging")
        session.send(view.request("events", 0)).err("invalid")
        install_plan(w, normal, trial)
        after = session.send({"op": "observe"}).ok()
        equal(after["counts"], control_counts, "pause/diagnostic transfer/continue executes exactly the unpaused native attempts")
        if role is not None:
            target = next(event for event in reversed(frozen["events"]) if event["kind"] in {"call_before", "call_after"}
                          and event.get("call") == hook.split(".", 1)[1] and event["role"] == role)
            for kind in ("call_before", "call_after"):
                equal(sum(event["kind"] == kind and event.get("call_id") == target["call_id"] for event in after["events"]), 1,
                      "before resumes once; after never reissues a completed source publication call")
        session.send({"op": "read-object", "pin": old_pin, "reference": sources.archive}).err("caller_reference")
        session.send({"op": "release", "pin": old_pin}).ok()
        w.batch([sources.provision])
        selected_sources(w, sources)
        w.validate_reads()
        w.close()


def source_closure(oracle: SerialOracle, root: dict[str, Any]) -> dict[str, bytes]:
    image = Image()
    found: dict[str, bytes] = {}
    def visit(value: Any) -> None:
        if isinstance(value, dict):
            if set(value) in ({"bytes", "sha256"}, {"kind", "bytes", "sha256"}):
                path = image.path(value)
                if path in found:
                    return
                supplied = oracle.supplied(value)
                check(supplied is not None, "source fixture supplies every exact candidate dependency")
                if isinstance(supplied, bytes):
                    data = supplied
                else:
                    data = canonical(envelope(value["kind"], supplied))
                found[path] = data
                visit(supplied)
            else:
                for key in sorted(value):
                    visit(value[key])
        elif isinstance(value, list):
            for item in value:
                visit(item)
    visit(root)
    return found


def crash_sources(h: Harness, names: str) -> None:
    with h.session() as session:
        w = World(session, configuration=profile())
        sources = stage_sources(w, rows=True)
        old_pin = w.pin()
        cursor = w.page(old_pin, "rows", limit=1)["next_cursor"]
        ticket = id128(889996)
        terminal_noop(w, ticket)
        base = summary(w.state)
        base_effects = copy.deepcopy(w.effect_records)
        source_bytes = source_closure(w.oracle, sources.record)
        before = session.send({"op": "observe"}).ok()
        hook = "batch.staged"
        occurrence = next_hook(before, hook)
        session.send({"op": "cut", "hook": hook, "occurrence": occurrence}).ok()
        pending = w.request(statement="unacknowledged crash successor")
        original = session.send({"op": "batch", "commands": [pending]})
        stop = stopped(original, hook=hook, occurrence=occurrence)
        choice = choose(original, current="old", names=names)
        selected = choice.image.validate()
        equal(selected["effects"], base_effects, "actual K choice selects the complete acknowledged base, not any staged candidate")
        equal(session.send({"op": "crash", "stop_id": stop["stop_id"], "persistence": choice.persistence}, choice.attachments).ok(),
              {"stop_id": stop["stop_id"], "state": "crashed", "pending": stop["pending"], "acknowledged": original.header["acknowledged"]},
              "successful model crash discards the pending process resources, not the driver acknowledgment ledger")
        equal(session.send({"op": "recover"}).ok(), base, "healthy selected-image recovery must succeed")
        actual = Image.from_export(session.send({"op": "export", "include_unselected": True}))
        equal(namespace(actual), namespace(choice.image), "recovery preserves every selected or loose surviving physical byte/name without cleanup or promotion")
        equal(actual.validate()["effects"], base_effects, "recovery authority derives from the selected crash image, never the pre-crash cache")
        session.send({"op": "completion", "ticket": ticket}).err("invalid")
        session.send({"op": "page", "cursor": cursor, "collection": "rows", "caller": FOUNDER, "filter": {}, "limit": 1,
                      "byte_budget": 1048576}).err("invalid")
        read_pin = w.pin()
        deny_sources(w, read_pin, sources)
        session.send({"op": "release", "pin": read_pin}).ok()
        absent = [path for path in source_bytes if path not in choice.image.files]
        mismatched = [path for path, data in source_bytes.items() if path in choice.image.files and choice.image.files[path] != data]
        check(not mismatched, "honest K image does not silently substitute different immutable candidate bytes")
        session.measurements["A45_staged_crash"] = {"names": names, "required_source_files": len(source_bytes),
              "absent_source_files": len(absent), "surviving_candidate_files": sum(path in choice.image.files for path in sources.bytes),
              "cache_discard_discriminator_exercised": bool(absent),
              "coverage_limit": "none" if absent else "all required source bytes physically survived; wire behavior cannot distinguish a validated reread from a discarded memory cache"}
        if absent:
            entropy = entropy_counts(w)
            response = session.send({"op": "batch", "commands": [sources.provision]}).ok()
            equal(entropy_counts(w), entropy, "this C09 missing-source rejection consumes no allocator event")
            equal(response["snapshot"], base, "absent crash source cannot publish from the pre-crash memory cache")
            equal(response["effects"], [], "discarded private source supplies no authority effect")
            equal(len(response["results"]), 1, "one serial result for the now-absent candidate source")
            equal(set(response["results"][0]), {"error"}, "a missing crash-image source cannot be successful from old staged buffers")
        equal(session.send({"op": "batch", "commands": [NOOP]}).ok(),
              {"results": [{"result": {"tag": "noop"}}], "snapshot": base, "effects": []},
              "discarded-source rejection neither poisons nor changes the independent durable base")
        w.close()
        reopen(w, 3)
        for path, data in source_bytes.items():
            kind = "challenge" if path == Image().path(sources.record) else None
            if path.startswith("records/") and kind is None:
                from TestsU4.oracle import decode_canonical
                kind = decode_canonical(data)["kind"]
            expected = {"bytes": len(data), "sha256": path.split("/")[1] + path.split("/")[2]}
            if kind is not None:
                expected["kind"] = kind
            equal(session.stage(data, kind), expected, "explicit post-crash preparation restores exact bytes through the ordinary staging path")
        equal(w.batch([sources.provision])[0], {"result": {"tag": "provisioned", "record": sources.record}},
              "explicitly prepared surviving/restaged bytes may later become valid selected state")
        pin = w.pin()
        equal(w.object(pin, sources.record), source_bytes[Image().path(sources.record)], "post-crash selection is a new validated command, not automatic loose membership")
        session.send({"op": "release", "pin": pin}).ok()
        w.close()


def counts_extend(old: dict[str, Any], new: dict[str, Any]) -> None:
    current = {(c["call"], c["role"]): c for c in new["counts"]}
    for prior in old["counts"]:
        now = current[(prior["call"], prior["role"])]
        check(all(now[field] >= prior[field] for field in ("attempts", "ok", "errors")), "observer cumulative call counters never reset with modeled process resources")


def observer(h: Harness) -> None:
    with h.session() as session:
        w = World(session, configuration=epoch_profile())
        sources = stage_sources(w)
        ticket = id128(889997)
        terminal_noop(w, ticket)
        w.close()
        closed_view, closed = capture(w)
        old_events = closed.ok()["events"]
        old_call = max(event["call_id"] for event in old_events if "call_id" in event)
        old_description = max(event["operands"]["description"] for event in old_events if "description" in event.get("operands", {}))
        expected_acks = closed_view.observation()[1]
        equal(expected_acks, [{"ticket": ticket, "generation": w.state.generation}], "positive true completion survives orderly close")
        config = with_ack(w, closed_view)
        session.send(config).ok()
        install_facts(w, config)
        empty_view, empty = capture(w)
        equal((empty_view.start["after_sequence"], empty_view.start["sequence"]), (closed_view.start["sequence"], closed_view.start["sequence"]),
              "closed ack releases only its named event interval")
        equal(empty.ok()["counts"], closed.ok()["counts"], "configure/ack leaves cumulative source observers intact")
        equal(empty_view.observation()[1], expected_acks, "ack does not erase successful ticket history")
        last_transfer = int(empty_view.ident, 16)
        empty_view.release()
        occurrence = count(empty.ok(), "entropy", "store") + 1
        session.send({"op": "cut", "hook": "before.entropy", "role": "store", "occurrence": occurrence}).ok()
        original = session.send({"op": "open"})
        view = Transfer.from_reply(original, session)
        view.collect()
        expanded = paused_reply(original, view)
        stop = expanded.header["stopped"]
        equal(stop["stop_id"], 1, "first stop identity remains run-wide across orderly close/ack/configure")
        check(int(view.ident, 16) > last_transfer, "diagnostic identities never restart at configure/open")
        equal(session.send({"op": "continue", "stop_id": 1}).ok(), {"stop_id": 1, "pending": stop["pending"],
              "response": {"decision": "ok", "result": summary(w.state)}}, "paused open resumes its same instance acquisition once")
        session.send(view.request("events", 0)).err("invalid")
        w.batch([sources.admission])
        # The unrelated private descriptor remains unselected when the admission commits.
        pin = w.pin()
        session.send({"op": "read-object", "pin": pin, "reference": sources.record}).err("caller_reference")
        session.send({"op": "release", "pin": pin}).ok()
        before_view, before = capture(w)
        before_view.release()
        check(min(event["call_id"] for event in before.ok()["events"] if "call_id" in event) > old_call, "call ids survive epoch release")
        descriptions = [event["operands"]["description"] for event in before.ok()["events"] if "description" in event.get("operands", {})]
        check(bool(descriptions) and min(descriptions) > old_description, "new open descriptions never reuse pre-close observer identities")
        occurrence = 1 + sum(event["kind"] == "phase" and event.get("hook") == "close.quiescent"
                             for event in old_events + before.ok()["events"])
        session.send({"op": "cut", "hook": "close.quiescent", "occurrence": occurrence}).ok()
        original = session.send({"op": "close"})
        view = Transfer.from_reply(original, session)
        view.collect()
        expanded = paused_reply(original, view)
        stop = expanded.header["stopped"]
        equal(stop["stop_id"], 2, "second stop never resets at orderly open")
        choice = choose(expanded, current="old", names="live", after_sequence=view.start["after_sequence"])
        equal(session.send({"op": "crash", "stop_id": 2, "persistence": choice.persistence}, choice.attachments).ok(),
              {"stop_id": 2, "state": "crashed", "pending": stop["pending"], "acknowledged": expanded.header["acknowledged"]}, "crash discards Store state while preserving observer ledger")
        session.send(view.request("events", 0)).err("invalid")
        equal(session.send({"op": "recover"}).ok(), summary(w.state), "healthy recovery uses selected crash bytes after the real completed admission")
        after_view, after = capture(w)
        counts_extend(before.ok(), after.ok())
        equal(after_view.start["after_sequence"], closed_view.start["sequence"], "crash does not silently acknowledge/reset the retained observer epoch")
        equal(after_view.observation()[1], expected_acks, "crash/recover retains the full original-order completion history")
        check(after.ok()["sequence"] > before.ok()["sequence"], "crash/recover observer sequence continues densely")
        after_view.release()
        w.close()
        next_view, next_observation = capture(w)
        occurrence = count(next_observation.ok(), "entropy", "store") + 1
        next_view.release()
        session.send({"op": "cut", "hook": "before.entropy", "role": "store", "occurrence": occurrence}).ok()
        original = session.send({"op": "open"})
        last = Transfer.from_reply(original, session)
        last.collect()
        expanded = paused_reply(original, last)
        equal(expanded.header["stopped"]["stop_id"], 3, "stop/call occurrence identities remain run-wide after crash/recover")
        equal(session.send({"op": "continue", "stop_id": 3}).ok()["response"], {"decision": "ok", "result": summary(w.state)}, "post-crash open uses its next actual source event")
        session.send(last.request("events", 0)).err("invalid")
        w.close()


def cases() -> list[Case]:
    out = [Case(f"A45-orderly-staged-source-{variant}", "T3", "E-A45/V03/V04/C25/E-A8", lambda h, v=variant: orderly(h, v))
           for variant in ("owner-policy", "handles", "invalid-config", "no-config")]
    out.extend(Case(f"A45-pause-staged-source-{hook}", "T4", "E-A45/V16/E-A24b", lambda h, k=hook: pause(h, k))
               for hook in ("batch.staged", "before.create_file", "after.create_file"))
    out.extend(Case(f"A45-crash-staged-source-{names}-physical-image", "T4", "E-A45/K01–K04/R3/V16", lambda h, n=names: crash_sources(h, n))
               for names in ("stable", "live"))
    out.append(Case("A45-staged-source-observer-epoch-stop-crash-continuity", "T4", "E-A45/E-A25b/E-A37/V16", observer))
    return out


def oracle_controls() -> None:
    from TestsU4.issue_fixture import issue_image
    from TestsU4.oracle import blob, codec_record, decode_canonical

    source, draft, _ = issue_image(loose=True)
    required = source_closure(source.oracle, draft.record)
    check(len(required) > 16, "independent complete candidate closure has nontrivial binary/record/reference coverage")
    for path, data in required.items():
        equal(source.image.files[path], data, "candidate source inventory is exact physical bytes, not fixture expected-output recognition")
        if path.startswith("records/"):
            p = decode_canonical(data)
            check("ok" in codec_record(data, p["kind"]), "every candidate record is locally canonical")
        equal(blob(data)["sha256"], path.split("/")[1] + path.split("/")[2], "candidate identity follows exact bytes")
    old = {"counts": [{"call": "entropy", "role": "store", "attempts": 5, "ok": 4, "errors": 1}]}
    counts_extend(old, copy.deepcopy(old))
    counts_extend(old, {"counts": [{"call": "entropy", "role": "store", "attempts": 6, "ok": 5, "errors": 1}]})
    from TestsU4.transport import Failure
    for field in ("attempts", "ok", "errors"):
        bad = copy.deepcopy(old)
        bad["counts"][0][field] -= 1
        try:
            counts_extend(old, bad)
        except Failure:
            continue
        raise Failure("observer reset escaped the source-continuity control")
    # Supplying bytes changes no source authority; selection requires a later real command.
    equal(source.image.validate()["projection"]["entries"], [], "a complete loose draft is never an admitted member")
    from TestsU4.issue_fixture import FixtureWorld
    from TestsU4.oracle import error
    for rows in (False, True):
        fixture: Any = FixtureWorld()
        staged = stage_sources(fixture, data=(bytes(range(256)) * 257)[:65537] if rows else RAW, rows=rows)
        before = copy.deepcopy(fixture.image.files)
        state = copy.deepcopy(fixture.state)
        fixture.oracle.allow = False
        equal(fixture.batch([staged.admission, staged.provision]), [{"error": error("owner_rejected")}] * 2,
              "same complete prepared sources meet the owner's rejecting validation branch")
        equal((fixture.state, fixture.image.files), (state, before), "reference owner rejection preserves bytes and semantic state")
        fixture.oracle.allow = True
        fixture.batch([staged.admission])
        fixture.batch([staged.provision])
        fixture.image.validate()
        for path, data in staged.bytes.items():
            equal(fixture.image.files[path], data, "source factory canonical/compound joins preserve every original byte after selection")
