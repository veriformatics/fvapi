"""E-A22/E-A24/E-A26/E-A27 outside controls; E-A29 independent empty-head guard."""

from __future__ import annotations

import copy
from typing import Any

from TestsU4.candidates import Candidates
from TestsU4.cases_domains import rejected
from TestsU4.cases_diagnostic import complete_over_cap
from TestsU4.crash_oracle import count, selector_target
from TestsU4.image import genesis_image
from TestsU4.model import SerialOracle, World, summary
from TestsU4.oracle import FOUNDER, MAX, blob, configure, empty_head, error, id128, reference, sha
from TestsU4.request_fixture import request_image
from TestsU4.transport import Case, Failure, Harness, check, equal, frame


def generous() -> dict[str, Any]:
    return configure(queue_retained_bytes=MAX, batch_retained_bytes=MAX, queue_reply_bytes=MAX,
                     reply_bytes=MAX, tail_bytes=MAX)


def entropy_events(observation: dict[str, Any], first: int, kind: str) -> list[dict[str, Any]]:
    return [event for event in observation["events"] if event["kind"] == kind and event.get("call") == "entropy"
            and event["occurrence"] >= first]


def short_trace(observation: dict[str, Any], first: int) -> None:
    before = entropy_events(observation, first, "call_before")
    after = entropy_events(observation, first, "call_after")
    equal([event["operands"]["requested"] for event in before[:2]], [16, 15], "positive fill requests only the remaining private bytes")
    equal([event["result"] for event in after[:2]], [{"ok": True, "value": 1}, {"ok": True, "value": 15}], "injected short count + exact remaining source bytes")


def open_entropy(h: Harness, fault: dict[str, Any] | None = None, *, source_error: bool = False, cut: bool = False) -> None:
    tape = [{"bytes": id128(200001)}, {"error": "entropy_unavailable"} if source_error else {"bytes": id128(200002)},
            {"bytes": id128(200003)}]
    with h.session() as session:
        w = World(session, configuration=configure(instances=tape))
        w.close()
        before = session.send({"op": "observe"}).ok()
        first = count(before, "entropy", "store") + 1
        if fault is not None:
            session.send({"op": "faults", "script": [{"call": "entropy", "role": "store", "occurrence": first, "result": fault}]}).ok()
        failed = source_error or fault is not None and (fault.get("eintr", 0) == 65 or "zero" in fault or "errno" in fault)
        if cut:
            session.send({"op": "cut", "hook": "before.entropy", "role": "store", "occurrence": first}).ok()
            stopped = session.send({"op": "open"}).header
            equal(stopped["decision"], "pending", "configured instance tape still reaches the primitive before hook")
            check(not entropy_events(stopped["observation"], first, "call_after"), "before cut has no completed source attempt")
            continued = session.send({"op": "continue", "stop_id": stopped["stopped"]["stop_id"]}).ok()
            equal(continued["response"], {"decision": "ok", "result": summary(w.state)}, "continue resumes the saved open once")
        else:
            reply = session.send({"op": "open"})
            if failed:
                reply.err("entropy_unavailable")
            else:
                equal(reply.ok(), summary(w.state), "primitive retries preserve valid open")
        after = session.send({"op": "observe"}).ok()
        attempts = (fault["eintr"] + int(fault["eintr"] < 65) if fault and "eintr" in fault else
                    2 if fault and "short" in fault else 1)
        equal(count(after, "entropy", "store") - count(before, "entropy", "store"), attempts, "native-attempt count includes every configured-source retry")
        events = entropy_events(after, first, "call_after")
        equal(len(events), attempts, "complete entropy attempt trace")
        if source_error or fault and "errno" in fault:
            equal(events[-1]["result"], {"ok": False, "errno": fault["errno"] if fault and "errno" in fault else 5}, "source failure EIO, injected errno takes precedence")
        if fault and "short" in fault:
            short_trace(after, first)
        if not failed:
            pin = id128(977001)
            equal(session.send({"op": "pin", "pin": pin}).ok()["instance_id"], id128(200002), "retries consume exactly one instance event")
            session.send({"op": "release", "pin": pin}).ok()
            w.close()
        equal(session.send({"op": "open"}).ok(), summary(w.state), "terminal source failure cleans up the lifetime lock")
        pin = id128(977002)
        equal(session.send({"op": "pin", "pin": pin}).ok()["instance_id"], id128(200003), "used candidate event consumed; unused suffix preserved")
        session.send({"op": "release", "pin": pin}).ok()
        w.close()
        if cut:
            refill = copy.deepcopy(w.configuration)
            refill["entropy"]["instances"] = [{"bytes": id128(200004)}]
            session.send(refill).ok()
            next_call = count(session.send({"op": "observe"}).ok(), "entropy", "store") + 1
            session.send({"op": "cut", "hook": "before.entropy", "role": "store", "occurrence": next_call}).ok()
            stopped = session.send({"op": "open"}).header
            equal(stopped["stopped"]["stop_id"], 2, "closed configure never resets per-run stop identities")
            resumed = session.send({"op": "continue", "stop_id": 2}).ok()
            equal(resumed["response"], {"decision": "ok", "result": summary(w.state)}, "second saved open resumes once")
            w.close()


def short_surface(h: Harness, purpose: str) -> None:
    with h.session() as session:
        w = World(session, configuration=generous())
        pin = None
        if purpose == "cursors":
            w.batch([w.request(statement="first"), w.request(statement="second")])
            pin = w.pin()
            command = None
        elif purpose == "temporaries":
            w.batch([w.request(statement="temporary source", idempotency_key="repeat")])
            command = w.request(statement="temporary source", idempotency_key="repeat")
        else:
            command = w.request(statement="first generated id")
        before = session.send({"op": "observe"}).ok()
        first = count(before, "entropy", "store") + 1
        session.send({"op": "faults", "script": [{"call": "entropy", "role": "store", "occurrence": first, "result": {"short": 1}}]}).ok()
        if purpose == "cursors":
            assert pin is not None
            equal(w.page(pin, "rows", limit=1)["next_cursor"], id128(50001), "cursor candidate survives short fill without borrowing another tape")
        else:
            assert command is not None
            result = w.batch([command])[0]["result"]
            equal(result["row"]["payload"]["id"], id128(1), "row id namespace unchanged by other purpose source buffers")
        after = session.send({"op": "observe"}).ok()
        short_trace(after, first)
        if purpose == "temporaries":
            prior = [event["operands"]["name"] for event in before["events"] if event["kind"] == "call_before"
                     and event.get("call") == "create_file" and event["operands"]["name"].startswith(".fvapi-tmp-")]
            check(bool(prior), "positive observed temporary candidate control")
            expected = ".fvapi-tmp-" + id128(max(int(name.removeprefix(".fvapi-tmp-"), 16) for name in prior) + 1)
            fresh = [event for event in after["events"] if event["kind"] == "call_before" and event.get("call") == "create_file"
                     and event["seq"] > before["sequence"] and event["operands"]["name"].startswith(".fvapi-tmp-")]
            check(bool(fresh), "replay reaches a real new temporary")
            equal(fresh[0]["operands"]["name"], expected, "temporary retries reuse one event instead of skipping its source suffix")
        elif purpose == "ids":
            equal(w.batch([w.request(statement="second generated id")])[0]["result"]["row"]["payload"]["id"], id128(2), "unused ids event remains next")
        else:
            assert pin is not None
            equal(w.page(pin, "rows", limit=1)["next_cursor"], id128(50002), "unused cursor event remains next")
            session.send({"op": "release", "pin": pin}).ok()
        w.close()


def cases() -> list[Case]:
    out: list[Case] = []
    for full in (False, True):
        def expiry(h: Harness, full: bool = full) -> None:
            with h.session() as session:
                config = configure(monotonic_ms=MAX - 1001 if full else MAX - 999, cursor_handles=1,
                                   cursors=[{"bytes": id128(50001)}, {"error": "entropy_unavailable"}] if full else [])
                w = World(session, configuration=config)
                w.batch([w.request(statement="one"), w.request(statement="two")])
                pin = w.pin()
                if full:
                    w.page(pin, "rows", limit=1)
                    session.send({"op": "clock", "clock_ms": 0, "monotonic_ms": MAX - 999}).ok()
                before = count(session.send({"op": "observe"}).ok(), "entropy", "store")
                request = {"op": "page", "pin": pin, "collection": "rows", "caller": FOUNDER, "filter": {}, "limit": 1, "byte_budget": 1048576}
                session.send(request).err("overflow", field="cursor_expiry")
                equal(count(session.send({"op": "observe"}).ok(), "entropy", "store"), before, "expiry overflow precedes capacity/source work")
                final = session.send({**request, "limit": 1000}).ok()
                equal(len(final["items"]), 2, "final page computes no overflowing cursor expiry")
                check("next_cursor" not in final, "genuine final page has no continuation")
                equal(session.send({**request, "filter": {"state": "added"}}).ok()["items"], [], "empty page computes no cursor expiry")
                session.send({"op": "release", "pin": pin}).ok()
                w.close()
        out.append(Case(f"I4-cursor-expiry-overflow-before-{'capacity' if full else 'entropy'}", "T3", "E-A22/C23", expiry))

    def last_expiry(h: Harness) -> None:
        with h.session() as session:
            w = World(session, configuration=configure(monotonic_ms=MAX - 1000))
            w.batch([w.request(statement="one"), w.request(statement="two")])
            pin = w.pin()
            first = w.page(pin, "rows", limit=1)
            request = {"op": "page", "cursor": first["next_cursor"], "collection": "rows", "caller": FOUNDER,
                       "filter": {}, "limit": 1000, "byte_budget": 1048576}
            session.send({"op": "clock", "clock_ms": 0, "monotonic_ms": MAX - 1}).ok()
            equal(session.send(request).ok()["position"], 1, "expiry exactly MAX remains usable before MAX")
            session.send({"op": "clock", "clock_ms": 0, "monotonic_ms": MAX}).ok()
            session.send(request).err("invalid")
            session.send({"op": "release", "pin": pin}).ok()
            w.close()
    out.append(Case("I4-cursor-expiry-last-MAX-usable", "T3", "E-A22/C23", last_expiry))

    out.append(Case("V-export-over-1024-required-attachments-rc70", "T5", "E-A24b/V01/V08", complete_over_cap, slow=True))

    for name, fault, source_error in (("64-EINTR", {"eintr": 64}, False), ("65-EINTR", {"eintr": 65}, False),
                                      ("zero", {"zero": True}, False), ("errno", {"errno": 13}, False),
                                      ("source-EIO", None, True), ("override-source-errno", {"errno": 13}, True),
                                      ("short-instance", {"short": 1}, False)):
        out.append(Case(f"S16-purpose-tape-{name}", "T4", "E-A26/S16/D06",
                        lambda h, f=fault, s=source_error: open_entropy(h, f, source_error=s)))
    out.append(Case("S16-before-cut-continue-consumes-one-instance-event", "T4", "E-A26/V16/S16", lambda h: open_entropy(h, cut=True)))
    for purpose in ("ids", "cursors", "temporaries"):
        out.append(Case(f"S16-short-fill-one-event-{purpose}", "T4", "E-A26/S16/D06", lambda h, p=purpose: short_surface(h, p)))

    def inconsistent_source(h: Harness) -> None:
        with h.session() as session:
            w = World(session, configuration=configure(instances=[{"bytes": id128(200001)}, {"error": "entropy_unavailable"}]))
            w.close()
            first = count(session.send({"op": "observe"}).ok(), "entropy", "store") + 1
            session.send({"op": "faults", "script": [{"call": "entropy", "role": "store", "occurrence": first, "result": {"short": 1}}]}).ok()
            session.misuse(frame({"op": "open"}))
            session.finish(assert_rc=False)
    out.append(Case("V-entropy-positive-count-without-source-bytes-usage", "T5", "E-A26/V14", inconsistent_source))

    def exhausted_source(h: Harness) -> None:
        with h.session() as session:
            config = generous()
            config["entropy"]["instances"] = [{"bytes": id128(200001)}]
            w = World(session, configuration=config)
            ticket = id128(978000)
            command = w.request(statement="acknowledgment survives closed configure")
            equal(session.send({"op": "enqueue", "ticket": ticket, "command": command}).header["decision"], "pending", "positive bounded model queue")
            drained = session.send({"op": "drain"}).ok()
            _, counters = w.oracle.batch([command])
            equal(drained["snapshot"], counters, "acknowledged bounded model batch")
            fixture = session.send({"op": "export"}).ok()["fixture"]
            check(any(ack["ticket"] == ticket for ack in fixture["acknowledgments"]), "positive retained acknowledgment control")
            session.send({"op": "release-completion", "ticket": ticket}).ok()
            w.close()
            first = count(session.send({"op": "observe"}).ok(), "entropy", "store") + 1
            for _ in range(2):
                session.send({"op": "open"}).err("entropy_unavailable")
            captured = session.send({"op": "observe"}).ok()
            equal([event["result"] for event in entropy_events(captured, first, "call_after")],
                  [{"ok": False, "errno": 5}] * 2, "exhausted purpose tape is EIO on each real attempt")
            refill = copy.deepcopy(config)
            refill["entropy"]["instances"] = [{"bytes": id128(200003)}]
            session.send(refill).ok()
            after_configure = session.send({"op": "observe"}).ok()
            equal(after_configure["events"], captured["events"], "closed configure preserves every prior capture identity")
            equal(after_configure["counts"], captured["counts"], "closed configure never resets native attempt counts")
            equal(session.send({"op": "open"}).ok(), summary(w.state), "refilled instance source opens the same committed base")
            equal(session.send({"op": "export"}).ok()["fixture"]["acknowledgments"], fixture["acknowledgments"], "closed configure never forgets acknowledgments")
            w.close()
    out.append(Case("S16-exhausted-source-EIO-closed-refill-preserves-capture", "T4", "E-A25/E-A26/S16", exhausted_source))

    for kind in ("challenge", "verification-profile"):
        for defect in ("caller", "descriptor", "both", "existing-noop-caller"):
            def founder_guard(h: Harness, kind: str = kind, defect: str = defect) -> None:
                with h.session() as session:
                    w = World(session)
                    refs = Candidates(w).descriptors()
                    good = refs[0 if kind == "verification-profile" else 1]
                    if defect == "existing-noop-caller":
                        w.batch([{"type": "provision", "caller_id": FOUNDER, "record": good}])
                    bad = good
                    if defect in {"descriptor", "both"}:
                        payload = copy.deepcopy(w.oracle.supplied(good))
                        payload["caller_id"] = "another-founder"
                        bad = w.stage_record(kind, payload)
                    rejected(w, {"type": "provision", "caller_id": "another-founder" if defect != "descriptor" else FOUNDER, "record": bad}, "caller_reference")
                    w.batch([{"type": "provision", "caller_id": FOUNDER, "record": good}])
                    w.close()
            out.append(Case(f"C09-founder-{kind}-{defect}-rejected", "T2", "E-A27/C09", founder_guard))
        def named_founder(h: Harness, kind: str = kind) -> None:
            with h.session() as session:
                w = World(session, founder="named-founder")
                refs = Candidates(w).descriptors()
                payload = copy.deepcopy(w.oracle.supplied(refs[0 if kind == "verification-profile" else 1]))
                payload["caller_id"] = w.founder
                ref = w.stage_record(kind, payload)
                w.batch([{"type": "provision", "caller_id": w.founder, "record": ref}])
                w.close()
                equal(session.send({"op": "open"}).ok(), summary(w.state), "validated generation retains the immutable named founder")
                rejected(w, {"type": "provision", "caller_id": FOUNDER, "record": ref}, "caller_reference")
                w.batch([{"type": "provision", "caller_id": w.founder, "record": ref}])
                w.close()
        out.append(Case(f"C09-nondefault-founder-{kind}-survives-open", "T2", "E-A27/C09", named_founder))
    for kind in ("challenge", "verification-profile"):
        for defect in ("caller", "descriptor", "both", "matching", "existing-noop"):
            def owner_order(h: Harness, kind: str = kind, defect: str = defect) -> None:
                with h.session() as session:
                    config = generous()
                    config["owner_policy"]["allow"] = defect == "existing-noop"
                    w = World(session, configuration=config)
                    good = Candidates(w).descriptors()[0 if kind == "verification-profile" else 1]
                    if defect == "existing-noop":
                        w.batch([{"type": "provision", "caller_id": FOUNDER, "record": good}])
                        w.close()
                        config["owner_policy"]["allow"] = False
                        session.send(config).ok()
                        equal(session.send({"op": "open"}).ok(), summary(w.state), "owner change opens the same founder authority")
                    bad = good
                    if defect in {"descriptor", "both"}:
                        payload = copy.deepcopy(w.oracle.supplied(good))
                        payload["caller_id"] = "another-founder"
                        bad = w.stage_record(kind, payload)
                    command = {"type": "provision", "caller_id": "another-founder" if defect in {"caller", "both"} else FOUNDER,
                               "record": bad}
                    rejected(w, command, "caller_reference" if defect in {"caller", "both"} else "owner_rejected")
                    w.close()
            out.append(Case(f"C09-owner-before-descriptor-{kind}-{defect}", "T2", "E-A27b/C00d/C09", owner_order))
    return out


def oracle_controls() -> None:
    image = genesis_image()
    committed, _, _ = request_image()
    old = {"inode": 1, "generation": image.selected()[0]["generation"], "number": 0}
    new = {"inode": 2, "generation": committed.selected()[0]["generation"], "number": 1}
    sealed = {"initialized": True, "renamed": False, "root_barrier": True, "durable": new}
    for label in ("old", "new"):
        equal(selector_target(sealed, label), (label, new), "A31 sealed labels both retain the new durable target")
    pending = {**sealed, "root_barrier": False, "durable": old, "replacement": new, "renamed": True}
    equal(selector_target(pending, "old"), ("old", old), "unsealed old alternative remains its captured baseline")
    equal(selector_target(pending, "new"), ("new", new), "unsealed renamed new alternative remains available")
    equal(selector_target({**pending, "root_barrier": True}, "old"), ("new", new), "completed barrier never rewinds an unsealed slot")
    valid = [{"name": "authority"}, {"name": "attempts", "caller_id": FOUNDER, "row": id128(1)},
             {"name": "evidence", "entry": {"id": "entry", "revision": MAX}}]
    for stream in valid:
        equal(image.stream(empty_head(), stream), [], "valid empty stream keeps its scalar domain")
    for stream in ({"name": "attempts", "caller_id": "", "row": id128(1)},
                   {"name": "attempts", "caller_id": FOUNDER, "row": "0" * 31},
                   {"name": "evidence", "entry": {"id": "entry", "revision": 0}},
                   {"name": "evidence", "entry": {"id": "entry", "revision": MAX + 1}}):
        try:
            image.stream(empty_head(), stream)
        except Failure:
            continue
        raise Failure("E-A29 empty head bypassed stream scalar validation")
    oracle = SerialOracle(ids=[])
    payload = {"caller_id": FOUNDER, "format": "synthetic.challenge.v1", "version": 1, "challenge": blob(b"challenge"),
               "expected_source": blob(b"source"), "snapshot_sha256": sha(b"source"), "provenance": "founder_provisioned", "provisioned_ms": 0}
    for caller, owner in (("other", FOUNDER), (FOUNDER, "other"), ("other", "other")):
        trial = copy.deepcopy(oracle)
        supplied = {**payload, "caller_id": owner}
        ref = reference("challenge", supplied)
        trial.objects[("challenge", ref["sha256"])] = supplied
        before = copy.deepcopy(trial.state)
        result = trial.batch([{"type": "provision", "caller_id": caller, "record": ref}])[0][0]
        equal(result.failure, error("caller_reference"), "C09 caller + descriptor must both equal immutable founder")
        equal(trial.state, before, "C09 founder mismatch has no effect")
    for founder in (FOUNDER, "named-founder"):
        for caller in (founder, "other"):
            for owner in (founder, "other"):
                for allow in (False, True):
                    trial = SerialOracle(ids=[], allow=allow)
                    trial.state.founder = founder
                    supplied = {**payload, "caller_id": owner}
                    ref = reference("challenge", supplied)
                    trial.objects[("challenge", ref["sha256"])] = supplied
                    before = copy.deepcopy(trial.state)
                    result = trial.batch([{"type": "provision", "caller_id": caller, "record": ref}])[0][0]
                    expected = ("caller_reference" if caller != founder else "owner_rejected" if not allow else
                                "caller_reference" if owner != founder else None)
                    equal(result.failure, error(expected) if expected else None, "E-A27b caller → owner → descriptor over the mixed-policy domain")
                    if expected:
                        equal(trial.state, before, "mixed-policy founder rejection is transactional")
    for founder in (FOUNDER, "named-founder"):
        trial = SerialOracle(ids=[])
        trial.state.founder = founder
        supplied = {**payload, "caller_id": founder}
        ref = reference("challenge", supplied)
        trial.objects[("challenge", ref["sha256"])] = supplied
        trial.objects[("blob", sha(b"challenge"))] = b"challenge"
        trial.objects[("blob", sha(b"source"))] = b"source"
        command = {"type": "provision", "caller_id": founder, "record": ref}
        equal(trial.batch([command])[0][0].tag, "provisioned", "matching immutable founder is a positive guard control")
        before = copy.deepcopy(trial.state)
        equal(trial.batch([command])[0][0].tag, "provisioned", "exact authoritative descriptor is a no-op")
        equal(trial.state, before, "provision no-op preserves the generation")
        wrong = {**command, "caller_id": "other"}
        equal(trial.batch([wrong])[0][0].failure, error("caller_reference"), "founder guard applies before existing-noop selection")
