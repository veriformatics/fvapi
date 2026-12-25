"""E-A25b closed acknowledged epochs, retained limits and run-wide identities."""

from __future__ import annotations

import copy
from typing import Any

from TestsU4.cases_diagnostic import paused_reply, profile, synthetic
from TestsU4.cases_driver import capability, parse_frames
from TestsU4.cases_preflight import remember
from TestsU4.cases_resources import batch_header
from TestsU4.crash_oracle import count
from TestsU4.diagnostic import CAP, Transfer, export, normalized_observation
from TestsU4.model import World, summary
from TestsU4.oracle import FOUNDER, MAX, STORE_ID, configure, dense_events, id128
from TestsU4.transport import Case, Failure, Harness, Reply, check, equal, frame


def epoch_profile() -> dict[str, Any]:
    result = profile()
    result["capture_mode"] = "epoch-paged"
    return result


def acknowledgment(view: Transfer) -> dict[str, Any]:
    return {"transfer_id": view.ident, "epoch": view.start["epoch"], "sequence": view.start["sequence"]}


def capture(w: World) -> tuple[Transfer, Reply]:
    reply = w.session.send({"op": "observe"})
    view = Transfer.from_reply(reply, w.session, byte_limit=w.configuration["observation_limits"]["bytes"])
    equal(view.kind, "observation", "epoch-paged observe always yields observation_start")
    view.collect()
    rebuilt, _, _ = view.observation()
    return view, rebuilt


def with_ack(w: World, view: Transfer) -> dict[str, Any]:
    result = {**copy.deepcopy(w.configuration), "capture_ack": acknowledgment(view)}
    for index, purpose in enumerate(("ids", "cursors", "temporaries", "instances"), 1):
        base = index * 10000000 + view.start["epoch"] * 4096
        result["entropy"][purpose] = [{"bytes": id128(base + offset)} for offset in range(1024 if purpose != "instances" else 32)]
    return result


def queued(w: World, ticket: str, statement: str) -> None:
    command = w.request(statement=statement)
    expected, trial = batch_header(w.oracle, [command])
    equal(w.session.send({"op": "enqueue", "ticket": ticket, "command": command}).header["decision"], "pending", "positive acknowledged model batch")
    equal(w.session.send({"op": "drain"}).ok(), {"settled": [{"ticket": ticket, "result": expected["result"]["results"][0]}],
                                               "snapshot": expected["result"]["snapshot"]}, "real one-command writer + true ticket completion")
    remember(w, expected, trial)
    w.session.send({"op": "release-completion", "ticket": ticket}).ok()


def epoch_boundary(h: Harness, defect: str) -> None:
    with h.session() as session:
        w = World(session, configuration=epoch_profile())
        queued(w, id128(685001), "epoch keeps acknowledged facts")
        open_view, _ = capture(w)
        equal(open_view.start["epoch"], 1, "first epoch1")
        equal(open_view.start["after_sequence"], 0, "initial externally acknowledged prefix0")
        if defect == "open":
            session.send(with_ack(w, open_view)).err("invalid")
            equal(session.send({"op": "observe"}).ok(), open_view.start, "open-state ack preserves the exact still-live capture")
        open_view.release()
        w.close()
        original = session.send({"op": "observe"})
        view = Transfer.from_reply(original, session)
        config = with_ack(w, view)
        if defect == "partial":
            session.send(config).err("invalid")
            equal(session.send({"op": "observe"}).ok(), view.start, "partially delivered epoch cannot be discarded")
        view.collect()
        closed, acks, accepted = view.observation()
        equal((acks, accepted), ([{"ticket": id128(685001), "generation": 1}], []), "closed capture retains full acknowledgment history, no pending ticket")
        if defect in {"epoch", "sequence", "configuration", "mode"}:
            bad = copy.deepcopy(config)
            if defect in {"epoch", "sequence"}:
                bad["capture_ack"][defect] += 1
            elif defect == "configuration":
                bad["limits"]["queue_commands"] = 0
            else:
                bad["capture_mode"] = "inline"
            bad["entropy"]["ids"] = []
            bad["clock_ms"] = 17
            bad["monotonic_ms"] = 17
            session.send(bad).err("invalid")
            equal(session.send({"op": "observe"}).ok(), view.start, "invalid acknowledgment/configuration atomically preserves old capture/facts/profile")
            view.page("events", 0, retry=True)
        session.send(copy.deepcopy(w.configuration)).err("busy", resource="diagnostic_active")
        good = copy.deepcopy(config)
        good["entropy"]["ids"] = [{"bytes": id128(99)}]
        session.send(good).ok()
        session.send(view.request("events", 0)).err("invalid")
        w.configuration = {key: value for key, value in good.items() if key != "capture_ack"}
        w.oracle.ids = copy.deepcopy(good["entropy"]["ids"])
        w.oracle.position = 0
        fresh, rebuilt = capture(w)
        equal((fresh.start["epoch"], fresh.start["after_sequence"], fresh.start["sequence"]),
              (2, view.start["sequence"], view.start["sequence"]), "closed ack advances exactly its named epoch end, never sequence/count reset")
        equal(rebuilt.ok()["events"], [], "only acknowledged event interval released")
        equal(rebuilt.ok()["counts"], closed.ok()["counts"], "cumulative native attempts/ok/errors unchanged across ack")
        equal(normalized_observation(rebuilt)["model"], normalized_observation(closed)["model"],
              "all live/stable/pending bytes, model windows and selector identities unchanged across ack")
        equal(fresh.observation()[1], acks, "closed ack never releases cumulative success acknowledgments")
        fresh.release()
        equal(session.send({"op": "clock", "clock_ms": 0, "monotonic_ms": 0}).ok()["monotonic_ms"], 0, "invalid configuration never advanced monotonic facts")
        equal(session.send({"op": "open"}).ok(), summary(w.state), "ack refills facts then performs a real existing-store startup")
        result = w.batch([w.request(statement="fresh configured row id")])[0]["result"]["row"]["payload"]
        equal(result["id"], id128(99), "positive ack installs the new fact tape exactly once")
        current, after = capture(w)
        equal(current.start["epoch"], 2, "open/work does not create an unacknowledged epoch")
        equal(current.start["after_sequence"], view.start["sequence"], "new events retain explicit acknowledged prefix")
        before_ids = [event["call_id"] for event in closed.ok()["events"] if "call_id" in event]
        new_ids = [event["call_id"] for event in after.ok()["events"] if "call_id" in event]
        check(bool(new_ids) and min(new_ids) > max(before_ids), "call ids do not restart at closed configure")
        check(after.ok()["sequence"] > closed.ok()["sequence"], "run event sequence continues after acknowledged prefix")
        current.release()
        w.close()


def no_ack(h: Harness, release_ack: bool) -> None:
    with h.session() as session:
        w = World(session, configuration=epoch_profile())
        queued(w, id128(685002), "release is not epoch acknowledgment")
        w.close()
        view, before = capture(w)
        remembered = acknowledgment(view)
        view.release(ack=release_ack)
        session.send({**copy.deepcopy(w.configuration), "capture_ack": remembered}).err("invalid")
        session.send({key: value for key, value in copy.deepcopy(w.configuration).items() if key != "capture_mode"}).ok()
        fresh, after = capture(w)
        equal((fresh.start["epoch"], fresh.start["after_sequence"], fresh.start["sequence"]),
              (view.start["epoch"], view.start["after_sequence"], view.start["sequence"]), "configure without capture_ack preserves full retained epoch and omitted mode")
        equal(normalized_observation(after), normalized_observation(before), "complete/aborted diagnostic release drops no event/window/counter")
        equal(fresh.observation()[1], view.observation()[1], "release retains full cumulative acknowledgment list")
        session.send(with_ack(w, fresh)).ok()
        next_epoch, empty = capture(w)
        equal(next_epoch.start["epoch"], 2, "recaptured unchanged epoch may be explicitly acknowledged")
        equal(empty.ok()["events"], [], "full explicit ack alone clears retained event interval")
        next_epoch.release()


def stop_nonreuse(h: Harness, hook: str) -> None:
    with h.session() as session:
        w = World(session, configuration=epoch_profile())
        queued(w, id128(685003), "stop ids survive acknowledged epochs")
        for stop_id in (1, 2):
            w.close()
            closed, before = capture(w)
            if stop_id == 2:
                session.send(with_ack(w, closed)).ok()
            else:
                closed.release()
            # The cumulative counter, not the retained event suffix, locates the next native attempt.
            occurrence = count(before.ok(), "entropy", "store") + 1
            session.send({"op": "cut", "hook": hook, "role": "store", "occurrence": occurrence}).ok()
            original = session.send({"op": "open"})
            equal(original.header["stopped"]["stop_id"], stop_id, "run-wide stop identity never resets across close/ack/configure/open")
            view = Transfer.from_reply(original, session)
            equal(view.kind, "observation", "compact stopped reply owns a complete observation transfer")
            view.collect()
            expanded = paused_reply(original, view)
            session.send({"op": "continue", "stop_id": stop_id + 1}).err("invalid")
            result = session.send({"op": "continue", "stop_id": stop_id}).ok()
            equal(result, {"stop_id": stop_id, "pending": expanded.header["stopped"]["pending"],
                           "response": {"decision": "ok", "result": summary(w.state)}}, "compact paged stopped alternative resumes the saved open once")
            session.send(view.request("events", 0)).err("invalid")
            after_view, after = capture(w)
            target = next(event for event in reversed(expanded.header["observation"]["events"])
                          if event["kind"] in {"call_before", "call_after"} and event.get("call") == "entropy")
            for kind in ("call_before", "call_after"):
                equal(sum(event["kind"] == kind and event.get("call_id") == target["call_id"] for event in after.ok()["events"]), 1,
                      "paging does not repeat/create the before/after allocator primitive")
            after_view.release()
        w.close()


def limit_control(h: Harness, resource: str) -> None:
    with h.session() as session:
        w = World(session, configuration=epoch_profile())
        view, _ = capture(w)
        view.release()
        w.close()
    config = epoch_profile()
    config["observation_limits"][resource] = 1
    output = h.process(["run", "--backend", "model"], frame(config) + frame({"op": "init", "store_id": STORE_ID, "founder": FOUNDER}), expected_rc=70)
    equal(len(parse_frames(output)), 1, "real retained diagnostic limit stops before false successful init/capture")
    check("observation_limit" in h.evidence.invocations[-1]["stderr"], "paging never evades events/windows/bytes observation_limit")


def event_density(h: Harness) -> None:
    with h.session() as session:
        config = epoch_profile()
        session.send(config).ok()
        initial = Transfer.from_reply(session.send({"op": "observe"}), session)
        equal((initial.start["after_sequence"], initial.start["sequence"], initial.totals["events"]), (0, 0, 0), "E-A37 run begins at sequence0, not a next-id sentinel")
        initial.collect()
        initial.observation()
        initial.release()
        w = World(session, configuration=config)
        started, observed = capture(w)
        check(len(observed.ok()["events"]) > 1, "one real init appends many ordinal-bearing events, not one per request")
        sequence = started.start["sequence"]
        started.release()
        frozen, repeated = capture(w)
        equal((frozen.start["sequence"], frozen.start["after_sequence"]), (sequence, 0), "capture/page/retry/release allocates no source event ordinal")
        equal(repeated.ok()["events"], observed.ok()["events"], "new diagnostic handle retains all exact original event identities")
        frozen.release()
        w.close()
        closed, _ = capture(w)
        end = closed.start["sequence"]
        next_config = with_ack(w, closed)
        session.send(next_config).ok()
        w.configuration = {key: value for key, value in next_config.items() if key != "capture_ack"}
        w.oracle.ids = copy.deepcopy(next_config["entropy"]["ids"])
        w.oracle.position = 0
        empty, empty_obs = capture(w)
        equal((empty.start["after_sequence"], empty.start["sequence"], empty.totals["events"], empty_obs.ok()["events"]),
              (end, end, 0, []), "acknowledgment advances A to S without appending/resetting an event")
        empty.release()
        equal(session.send({"op": "open"}).ok(), summary(w.state), "ordinary reopen resumes the same run-wide observer")
        w.batch([w.request(statement="density first row"), w.request(statement="density second row")])
        before_page, before = capture(w)
        check(before.ok()["events"][0]["seq"] == end + 1, "first post-ack event receives exactly S+1")
        page_sequence = before_page.start["sequence"]
        before_page.release()
        pin = w.pin()
        page = w.page(pin, "rows", limit=1)
        check("next_cursor" in page, "ordinary Store page reaches a real cursor allocator")
        session.send({"op": "release", "pin": pin}).ok()
        after_page, after = capture(w)
        added = [event for event in after.ok()["events"] if event["seq"] > page_sequence]
        check(any(event.get("call") == "entropy" and event["kind"] == "call_after" for event in added), "ordinary page's cursor source produces actual native events")
        equal(after_page.start["sequence"] - page_sequence, len(added), "ordinary read/page events consume one ordinal each")
        check(len(added) > 1, "before/after allocator events are not collapsed to one request ordinal")
        after_page.release()
        w.close()


def cases() -> list[Case]:
    out = [Case(f"D-epoch-ack-{defect}", "T5", "E-A25b/blind6/Acknowledged boundary", lambda h, d=defect: epoch_boundary(h, d))
           for defect in ("valid", "open", "partial", "epoch", "sequence", "configuration", "mode")]
    out.append(Case("D-epoch-dense-event-ordinals-initial-ack-and-ordinary-page", "T5", "E-A37/V15/E-A25b", event_density))
    out.extend(Case(f"D-epoch-release-{'complete' if ack else 'abort'}-does-not-ack-prefix", "T5", "E-A25b/blind6", lambda h, a=ack: no_ack(h, a))
               for ack in (False, True))
    out.extend(Case(f"D-epoch-stop-call-identities-{hook}", "T4", "E-A25b/blind5–6/V16", lambda h, k=hook: stop_nonreuse(h, k))
               for hook in ("before.entropy", "after.entropy"))
    out.extend(Case(f"D-epoch-real-limit-{resource}-rc70", "T5", "E-A25b/All V15 limits/blind6", lambda h, r=resource: limit_control(h, r))
               for resource in ("events", "windows", "bytes"))

    def pure_mode(h: Harness) -> None:
        capability(h)
        with h.session("pure") as session:
            session.send(epoch_profile()).err("invalid")
            session.send(configure()).ok()
    out.append(Case("D-epoch-mode-model-only", "T5", "E-A25b/configure", pure_mode))

    def default_mode_fixed(h: Harness) -> None:
        with h.session() as session:
            w = World(session, configuration=profile())
            w.close()
            session.send({**copy.deepcopy(w.configuration), "capture_mode": "epoch-paged"}).err("invalid")
            session.send({**copy.deepcopy(w.configuration), "capture_mode": "inline"}).ok()
            check("transfer" not in session.send({"op": "observe"}).ok(), "initial absent mode chooses inline, later omission never changes it")
    out.append(Case("D-epoch-mode-first-configure-immutable-default-inline", "T5", "E-A25b/configure", default_mode_fixed))

    def large_model(h: Harness) -> None:
        data = (b"\x00\xff" * ((CAP + 258) // 2))[:CAP + 257]
        with h.session() as session:
            w = World(session, configuration=epoch_profile())
            command = w.request(statement="large complete model image", raw_body=data)
            w.batch([command])
            view, observed = capture(w)
            check(any(item["bytes"] > CAP for item in view.items["files"]), "model includes a real single image larger than one page")
            check(len([key for key in view.pages if key[0] == "data"]) > 1, "large model bytes force multiple real bounded frames")
            check(data in observed.bodies.values(), "exact binary model inode bytes reassembled across pages")
            view.release()
            image, _ = export(session)
            check(data in image.files.values(), "the large model image is a real selected request object, not a diagnostic-only fixture")
            w.close()
    out.append(Case("D-model-paged-image-over-16MiB-real-selected-bytes", "T5", "E-A25b/All V15 limits/blind2,5,6", large_model, slow=True))

    def missing_transfer(h: Harness) -> None:
        capability(h)
        with h.session() as session:
            config = epoch_profile()
            session.send({**config, "capture_ack": {"transfer_id": id128(1), "epoch": 1, "sequence": 0}}).err("invalid")
            session.send(config).ok()
    out.append(Case("D-epoch-ack-without-live-transfer", "T5", "E-A25b/Acknowledged boundary", missing_transfer))

    def unrelated(h: Harness) -> None:
        with h.session() as session:
            w = World(session, configuration=epoch_profile())
            w.close()
            session.send({"op": "export", "paged": True}).err("closed")
            equal(session.send({"op": "open"}).ok(), summary(w.state),
                  "real reopen supplies the export's selected Store capability")
            view = Transfer.from_reply(session.send({"op": "export", "paged": True}), session)
            view.collect()
            session.send({**copy.deepcopy(w.configuration), "capture_ack": {"transfer_id": view.ident, "epoch": 1, "sequence": 0}}).err("busy", resource="diagnostic_active")
            equal(session.send({"op": "export", "paged": True}).ok(), view.start, "non-observation transfer remains live after unrelated capture_ack")
            view.release()
            w.close()
    out.append(Case("D-epoch-ack-unrelated-export-is-diagnostic-active", "T5", "E-A25b/Acknowledged boundary", unrelated))

    bad_configs = [("mode-tag", {"capture_mode": "future"}), ("mode-type", {"capture_mode": 1}),
                   ("ack-type", {"capture_ack": []}), ("ack-empty", {"capture_ack": {}}),
                   ("ack-extra", {"capture_ack": {"transfer_id": id128(1), "epoch": 1, "sequence": 0, "extra": 0}}),
                   ("ack-id", {"capture_ack": {"transfer_id": "0" * 31, "epoch": 1, "sequence": 0}}),
                   ("ack-epoch", {"capture_ack": {"transfer_id": id128(1), "epoch": True, "sequence": 0}}),
                   ("ack-sequence", {"capture_ack": {"transfer_id": id128(1), "epoch": 1, "sequence": False}})]
    for label, fields in bad_configs:
        def misuse(h: Harness, fields: dict[str, Any] = fields) -> None:
            capability(h)
            config = {**epoch_profile(), **fields}
            equal(h.process(["run", "--backend", "model"], frame(config), expected_rc=2), b"", "new configure grammar strict types/fields/tags")
        out.append(Case(f"D-epoch-configure-schema-{label}", "T5", "E-A25b/configure/V01", misuse))
    return out


def oracle_controls() -> None:
    for epoch, sequence in ((1, 0), (2, 31), (99, 65536)):
        start = {"transfer": {"id": id128(42), "kind": "observation", "chunk_bytes": 1,
                               "sections": [{"name": name, "total": 0} for name in ("model", "counts", "events", "inodes", "bindings", "file_windows", "file_pending",
                                                                                   "directory_windows", "directory_stable", "directory_pending", "directory_pending_bindings",
                                                                                   "files", "data", "acknowledgments", "accepted")]},
                 "epoch": epoch, "after_sequence": sequence, "sequence": sequence, "model": False}
        view = Transfer(start)
        equal(acknowledgment(view), {"transfer_id": id128(42), "epoch": epoch, "sequence": sequence}, "epoch acknowledgment names exact transfer + non-sentinel run sequence")
        check(view.complete, "empty declared sections start complete")
    density_controls()


def density_controls() -> None:
    kinds = ("phase", "call_before", "call_after", "completion")
    for after in (0, 1, 31, MAX - 8, MAX - 1, MAX):
        for amount in (0, 1, 2, 8, 1024, 65536):
            if amount > MAX - after:
                continue
            end = after + amount
            events = [{"seq": after + index + 1, "kind": kinds[index % len(kinds)]} for index in range(amount)]
            check(dense_events(after, end, events), "E-A37 complete dense epoch algebra at zero/chunk/cap/MAX boundaries")
            for position in sorted({0, amount // 2, amount}):
                check(dense_events(after, end, events[position:position + 2], position=position, complete=False), "event page uses A+p+i+1, not A+i+1")
            check(not dense_events(after, end, [], position=amount + 1, complete=False), "page position cannot exceed the named event interval")
            if events:
                check(not dense_events(after, end, events[:-1]), "a missing event cannot be a complete epoch")
                gap = copy.deepcopy(events)
                if end < MAX:
                    gap[-1]["seq"] += 1
                    gap_end = end + 1
                else:
                    gap = gap[1:]
                    gap_end = end
                check(not dense_events(after, gap_end, gap), "strictly increasing in-range but incomplete/gapped ordinals are rejected")
                alias = copy.deepcopy(events)
                alias[0]["seq"] = True
                check(not dense_events(after, end, alias), "event ordinals are integers, not Boolean aliases")
    check(dense_events(MAX - 1, MAX, [{"seq": MAX}]), "last legal event ordinal remains usable")
    check(dense_events(MAX, MAX, []), "acknowledged MAX empty epoch uses no MAX+1 sentinel")
    check(not dense_events(MAX, MAX + 1, [{"seq": MAX + 1}]), "overflowed event ordinal is not an admitted capture")
    check(not dense_events(0, MAX, []), "bad large S rejects without constructing an S-A-sized range")
    events = [{"seq": 8 + index, "kind": "phase", "hook": "open.validated", "role": "store", "occurrence": index + 1} for index in range(3)]
    start = {"transfer": {"id": id128(1), "kind": "observation", "chunk_bytes": 1, "sections": []},
             "epoch": 2, "after_sequence": 7, "sequence": 10, "model": False}
    view = synthetic(start, {"events": events}, {})
    rebuilt, _, _ = view.observation()
    equal(rebuilt.ok()["events"], events, "complete paged epoch keeps the acknowledged offset explicit")
    bad_start = copy.deepcopy(view.start)
    bad_start["sequence"] += 1
    try:
        Transfer(bad_start)
    except Failure:
        pass
    else:
        raise Failure("E-A37 descriptor event total differed from S-A")
    bounded_start = copy.deepcopy(view.start)
    bounded_start.update(after_sequence=0, sequence=65536)
    for section in bounded_start["transfer"]["sections"]:
        if section["name"] == "events":
            section["total"] = 65536
    Transfer(bounded_start)
    huge_start = copy.deepcopy(bounded_start)
    huge_start["sequence"] = MAX
    for section in huge_start["transfer"]["sections"]:
        if section["name"] == "events":
            section["total"] = MAX
    try:
        Transfer(huge_start)
    except Failure:
        pass
    else:
        raise Failure("oversized retained event epoch escaped the real V11 maximum")
    bad_page = copy.deepcopy(view.pages[("events", 0)])
    bad_page.header["result"]["items"][1]["seq"] += 1
    fresh = Transfer(view.start)
    try:
        fresh.accept(bad_page, "events", 0)
    except Failure:
        pass
    else:
        raise Failure("E-A37 partial event page admitted a missing ordinal")
    from TestsU4.crash_oracle import observation
    payload = {**rebuilt.ok(), "model": {"root": 0, "parent": 0, "lock": 0, "live": {"inodes": [], "bindings": []},
                                         "files": [], "directories": [], "selector": {"initialized": False, "renamed": False, "root_barrier": False}}}
    reply = Reply({"op": "observe", "decision": "ok", "result": payload, "blobs": []}, {})
    observation(reply, after_sequence=7)
    try:
        observation(reply)
    except Failure:
        pass
    else:
        raise Failure("reassembled epoch accidentally used inline implicit A=0")
