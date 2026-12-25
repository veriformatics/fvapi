"""Constructive V16 crash/refusal/fault battery; native/power loss out of scope."""

from __future__ import annotations

import copy
from typing import Any

from TestsU4.crash_oracle import Choice, choose, count, observation, stopped
from TestsU4.image import Image, Refusal, genesis_image
from TestsU4.model import World, summary
from TestsU4.oracle import (
    FOUNDER,
    INDEXES,
    canonical,
    configure,
    current,
    envelope,
    error,
    genesis,
    id128,
    sha,
)
from TestsU4.transport import Case, Failure, Harness, check, equal

PHASES = (
    "batch.staged", "dependencies.durable", "generation.published", "generation.durable",
    "current.written", "current.synced", "current.closed", "current.replaced", "root.synced",
    "snapshot.installed", "completion.released",
)
SYSCALL_CUTS = (
    ("create_file", "object_temp"), ("write", "object_temp"), ("sync_file", "object_temp"),
    ("close", "object_temp"), ("publish_rename", "object_temp"),
    ("sync_directory", "record_shard"), ("sync_directory", "records"),
    ("create_file", "generation_temp"), ("sync_file", "generation_temp"),
    ("publish_rename", "generation_temp"), ("sync_directory", "root"),
    ("create_file", "current_temp"), ("write", "current_temp"),
    ("sync_file", "current_temp"), ("close", "current_temp"), ("replace_current", "current_temp"),
)


def _next_occurrence(obs: dict[str, Any], hook: str, role: str | None) -> int:
    if hook.startswith(("before.", "after.")):
        return count(obs, hook.split(".", 1)[1], role) + 1
    return 1 + sum(event["kind"] == "phase" and event.get("hook") == hook and (role is None or event["role"] == role)
                   for event in obs["events"])


def _prepared(w: World) -> tuple[dict[str, Any], dict[str, Any], list[dict[str, Any]], dict[str, Any]]:
    w.batch([w.request(statement="acknowledged base", idempotency_key="base")])
    old = copy.deepcopy(summary(w.state))
    commands = [w.request(statement="candidate first", idempotency_key="new"),
                w.request(statement="different intent", idempotency_key="new"),
                w.request(statement="candidate last")]
    expected, new = w.oracle.batch(commands)
    equal([item.tag or (item.failure or {})["tag"] for item in expected], ["created", "idempotency_mismatch", "created"], "independent crash candidate relation")
    return old, new, commands, {"old": copy.deepcopy(old), "new": copy.deepcopy(new), "expected": expected}


def _recover_check(w: World, choice: Choice, old: dict[str, Any], new: dict[str, Any], *, close: bool = True) -> dict[str, Any]:
    try:
        independently_selected = choice.image.validate()
    except (Refusal, AssertionError) as exc:
        raise Failure(f"healthy crash cannot refuse selected image: {exc}") from exc
    g = independently_selected["generation"]
    expected = old if g["number"] == old["generation"] else new
    equal(g["number"], expected["generation"], "healthy image is complete old/new batch, never earlier/mixed")
    actual = w.session.send({"op": "recover"}).ok()
    equal(actual, expected, "healthy recovery must succeed at independently selected CURRENT")
    exported = Image.from_export(w.session.send({"op": "export", "include_unselected": True}))
    replayed = exported.validate()
    equal(replayed["effects"], independently_selected["effects"], "recovered selected authority = actual image bytes")
    equal(replayed["projection"], independently_selected["projection"], "recovered indexes = actual image authority fold")
    for key, data in choice.image.closure().items():
        equal(exported.closure().get(key), data, "recovery preserves exact selected immutable bytes")
    # Every visible row and its bytes are independently reconstructed, not keyed by generation alone.
    pin = id128(810001)
    w.session.send({"op": "pin", "pin": pin}).ok()
    page = w.session.send({"op": "page", "pin": pin, "collection": "rows_index", "caller": FOUNDER,
                           "filter": {}, "limit": 1000, "byte_budget": 1048576}).ok()
    equal(page["items"], independently_selected["projection"]["rows"], "recovered rows from selected-byte fold")
    for row in page["items"]:
        reply = w.session.send({"op": "read-object", "pin": pin, "reference": row["record"]})
        result = reply.ok()
        equal(reply.bodies[result["data"]], choice.image.read(row["record"]), "real selected row bytes")
    w.session.send({"op": "release", "pin": pin}).ok()
    if close:
        w.session.send({"op": "close"}).ok()
    return replayed


def _crash(h: Harness, hook: str, role: str | None, *, current: str, names: str = "stable",
           torn: str | None = None, fill: bytes = b"", target_occurrence: int | None = None) -> None:
    with h.session() as session:
        w = World(session)
        old, new, commands, _ = _prepared(w)
        before = session.send({"op": "observe"}).ok()
        occurrence = target_occurrence if target_occurrence is not None else _next_occurrence(before, hook, role)
        request = {"op": "cut", "hook": hook, "occurrence": occurrence}
        if role is not None:
            request["role"] = role
        equal(session.send(request).ok(), {"installed": True}, "install one real model cut")
        reply = session.send({"op": "batch", "commands": commands})
        stop = stopped(reply, hook=hook, occurrence=occurrence)
        frozen, frozen_bytes = observation(reply)
        equal(stop["pending"]["op"], "batch", "real saved pending operation")
        check("command_index" not in stop["pending"] or 0 <= stop["pending"]["command_index"] < 3, "zero-based command index")
        observed = session.send({"op": "observe"})
        equal(observed.ok(), frozen, "pause observe is an identical frozen machine")
        equal(observed.bodies, frozen_bytes, "pause exact-byte attachments stable")
        session.send({"op": "continue", "stop_id": stop["stop_id"] + 1}).err("invalid")
        session.send({"op": "counter", "old": 0, "amount": 1}).err("busy", resource="model_paused")
        equal(session.send({"op": "observe"}).ok(), frozen, "wrong id/busy controls make no machine progress")
        choice = choose(reply, current=current, names=names, torn=torn, fill=fill)
        # Independent K oracle validates the chosen image before recovery can claim success.
        chosen = choice.image.validate()["generation"]
        check(chosen["number"] in (old["generation"], new["generation"]), "acknowledged batch never disappears")
        recent = [event for event in frozen["events"] if event["seq"] > before["sequence"]]
        acknowledged_new = hook == "completion.released" or any(event["kind"] == "completion" and event["status"] == "ok"
                                                                 and event["generation"] == new["generation"] for event in recent)
        replaced_at = max((event["seq"] for event in recent if event["kind"] == "call_after" and event["call"] == "replace_current"
                           and event["result"]["ok"]), default=None)
        sealed_new = replaced_at is not None and any(event["kind"] == "call_after" and event["call"] == "sync_directory"
                                                     and event["role"] == "root" and event["result"]["ok"] and event["seq"] > replaced_at
                                                     for event in recent)
        if acknowledged_new or sealed_new:
            equal(chosen["number"], new["generation"], "external Ack/completed barrier forces candidate, independent of selector flags")
        crashed = session.send({"op": "crash", "stop_id": stop["stop_id"], "persistence": choice.persistence}, choice.attachments).ok()
        equal(crashed, {"stop_id": stop["stop_id"], "state": "crashed", "pending": stop["pending"],
                        "acknowledged": reply.header["acknowledged"]}, "crash closes pending transport; no fabricated completion")
        _recover_check(w, choice, old, new)


def _continue(h: Harness, hook: str, role: str | None) -> None:
    reference_counts = None
    if hook.startswith(("before.", "after.")):
        with h.session() as control:
            reference_world = World(control)
            _, expected, commands, _ = _prepared(reference_world)
            control.send({"op": "observe"}).ok()
            equal(control.send({"op": "batch", "commands": commands}).ok()["snapshot"], expected, "unpaused metamorphic control")
            reference_counts = control.send({"op": "observe"}).ok()["counts"]
            control.send({"op": "close"}).ok()
    with h.session() as session:
        w = World(session)
        old_summary, expected_summary, commands, metadata = _prepared(w)
        before = session.send({"op": "observe"}).ok()
        occurrence = _next_occurrence(before, hook, role)
        request = {"op": "cut", "hook": hook, "occurrence": occurrence}
        if role:
            request["role"] = role
        session.send(request).ok()
        reply = session.send({"op": "batch", "commands": commands})
        stop = stopped(reply, hook=hook, occurrence=occurrence)
        obs, _ = observation(reply)
        resumed = session.send({"op": "continue", "stop_id": stop["stop_id"]}).ok()
        equal(set(resumed), {"stop_id", "pending", "response"}, "continue closed result fields")
        equal(resumed["pending"], stop["pending"], "continue retains original pending metadata")
        equal(resumed["stop_id"], stop["stop_id"], "same stop continuation")
        from TestsU4.oracle import reference
        expected_results = []
        expected_effects = []
        operation = old_summary["last_operation"]
        for expected in metadata["expected"]:
            if expected.failure:
                expected_results.append({"error": expected.failure})
                continue
            row, audit = expected.row, expected.audit
            assert row is not None and audit is not None
            equal(expected.tag, "created", "constructive fixture has two fresh successes")
            row_ref = reference("row-revision", row)
            expected_results.append({"result": {"tag": "created", "row": {"record": row_ref, "payload": row}}})
            operation += 1
            expected_effects.append({"operation": operation, "generation": expected_summary["generation"],
                                     "command": "request-created", "caller_id": row["caller_id"],
                                     "request": reference("request-record", audit), "origin": row["origin"], "row": row_ref})
        normal = {"results": expected_results, "snapshot": expected_summary, "effects": expected_effects}
        equal(resumed["response"], {"decision": "ok", "result": normal}, "continue preserves every original serial result/effect, not just counters")
        after = session.send({"op": "observe"}).ok()
        if reference_counts is not None:
            equal(after["counts"], reference_counts, "pause/continue executes exactly the same native attempts as an unpaused run")
        if hook.startswith(("before.", "after.")):
            target = next((event for event in reversed(obs["events"])
                           if event["kind"] in ("call_before", "call_after") and event["call"] == hook.split(".", 1)[1]
                           and (role is None or event["role"] == role)), None)
            if target is None:
                raise Failure("positive target-call observation")
            for kind in ("call_before", "call_after"):
                equal(sum(e["kind"] == kind and e.get("call_id") == target["call_id"] for e in after["events"]), 1,
                      "before resumes once; after never repeats completed syscall")
        committed_image = Image.from_export(session.send({"op": "export"}))
        parsed = committed_image.validate()
        equal(parsed["generation"]["number"], expected_summary["generation"], "one committed candidate")
        equal(parsed["effects"], w.effect_records + expected_effects, "resumed selected bytes denote the independently submitted authority")
        for item in expected_results:
            if "result" in item:
                row = item["result"]["row"]
                equal(committed_image.read(row["record"]), canonical(envelope("row-revision", row["payload"])), "resumed row bytes exact, not merely a matching digest")
        session.send({"op": "continue", "stop_id": stop["stop_id"]}).err("invalid")
        # The normal response is external Ack. A later close-cut cannot roll it back.
        before_close = session.send({"op": "observe"}).ok()
        close_occurrence = _next_occurrence(before_close, "close.quiescent", None)
        session.send({"op": "cut", "hook": "close.quiescent", "occurrence": close_occurrence}).ok()
        closing = session.send({"op": "close"})
        close_stop = stopped(closing, hook="close.quiescent", occurrence=close_occurrence)
        chosen = choose(closing, current="old", names="stable")
        equal(chosen.image.validate()["generation"]["number"], expected_summary["generation"], "acknowledged continued batch survives weakest permitted image")
        session.send({"op": "crash", "stop_id": close_stop["stop_id"], "persistence": chosen.persistence}, chosen.attachments).ok()
        _recover_check(w, chosen, expected_summary, expected_summary)


def _refusal(h: Harness, image: Image, expected: dict[str, Any] | str) -> None:
    with h.session() as session:
        session.send(configure()).ok()
        if expected == "corrupt":
            try:
                image.validate()
            except Refusal as exc:
                equal(exc.outcome["tag"], "corrupt", "independent defect control class")
                expected = exc.outcome
            except Failure:
                expected = error("corrupt", stage="graph")
            else:
                raise Failure("independent oracle did not detect planted storage defect")
        image.import_into(session)
        before = session.send({"op": "observe"}).ok()
        reply = session.send({"op": "open"})
        equal(reply.header.get("decision"), "error", "defect selected store refuses, never fallback")
        actual = reply.header["error"]
        equal(actual, expected, "exact refusal stage/declaration/precedence")
        after = session.send({"op": "observe"}).ok()
        mutating = {"mkdir", "create_file", "write", "publish_rename", "publish_link", "unlink_temp", "replace_current"}
        check(not any(event["kind"] == "call_before" and event["seq"] > before["sequence"] and event["call"] in mutating
                      for event in after["events"]), "refused recovery neither initializes nor repairs namespace/bytes")
        # Refused roots need not be exportable; the actual owned-call trace is checked.


def _unsupported_child() -> Image:
    image = genesis_image()
    previous = image.selected()[0]["generation"]
    data = canonical({"format": "fvapi.store.v1", "kind": "challenge", "version": 1, "requires": ["a-feature"], "payload": {}})
    ref = {"kind": "challenge", "bytes": len(data), "sha256": sha(data)}
    image.files[image.path(ref)] = data
    effect = {"operation": 1, "generation": 1, "command": "provision", "caller_id": FOUNDER, "descriptor": ref}
    p = genesis()
    p.update(number=1, previous=previous, last_operation=1, authority=image.history({"name": "authority"}, [effect]))
    p["views"] = {index: {"covered_operation": 0, "tail_count": 1, "tail_bytes": len(canonical(effect))} for index in INDEXES}
    image.select(p)
    return image


def cases() -> list[Case]:
    out: list[Case] = []
    for hook in PHASES:
        for current_choice in ("old", "new") if hook in ("current.replaced", "root.synced", "snapshot.installed", "completion.released") else ("old",):
            for names in ("stable", "live"):
                ident = f"K-{hook}-{current_choice}-{names}"
                out.append(Case(ident, "T4", "K01–K10/V16", lambda h, k=hook, c=current_choice, n=names: _crash(h, k, None, current=c, names=n)))
        out.append(Case(f"K-continue-{hook}", "T4", "V16/AtPause/ContinuePause", lambda h, k=hook: _continue(h, k, None)))
    for call, role in SYSCALL_CUTS:
        for side in ("before", "after"):
            hook = f"{side}.{call}"
            out.append(Case(f"K-{hook}-{role}-stable", "T4", "S/K01–K10/V14/V16", lambda h, k=hook, r=role: _crash(h, k, r, current="old")))
    for call, role in (("write", "object_temp"), ("sync_file", "current_temp"), ("replace_current", "current_temp")):
        for side in ("before", "after"):
            hook = f"{side}.{call}"
            out.append(Case(f"K-continue-{hook}-{role}", "T4", "V14/V16 before-once/after-no-repeat", lambda h, k=hook, r=role: _continue(h, k, r)))
    for hook in ("before.sync_file", "after.write"):
        for fill in (b"", b"\x00"):
            out.append(Case(f"K-torn-current-temp-{hook}-{'prefix' if fill == b'' else 'zero-tail'}", "T4", "K01/V06a/V16",
                            lambda h, k=hook, f=fill: _crash(h, k, "current_temp", current="old", names="live", torn="current_temp", fill=f)))
    out.append(Case("K-constructive-new-temp-after-create-continue", "T4", "V16 constructive trace", lambda h: _continue(h, "after.create_file", "current_temp")))

    def init_reopen(h: Harness) -> None:
        with h.session() as s:
            s.send(configure()).ok()
            expected = {"store_id": "0" * 32, "generation": 0, "last_operation": 0, "last_request": 0,
                        "last_answer": 0, "last_change_seq": 0, "catalog_revision": 0}
            equal(s.send({"op": "init", "store_id": "0" * 32, "founder": FOUNDER}).ok(), expected, "acknowledged empty genesis")
            s.send({"op": "close"}).ok()
            equal(s.send({"op": "open"}).ok(), expected, "positive empty-genesis reopen, never always-refuse")
            image = Image.from_export(s.send({"op": "export"}))
            image.validate()
            equal(image.files["CURRENT"], genesis_image().files["CURRENT"], "exact genesis control after reopen")
            s.send({"op": "close"}).ok()
    out.append(Case("K09-acknowledged-empty-genesis-reopens", "T4", "K08/K09/K10", init_reopen))

    def instance_entropy(h: Harness) -> None:
        with h.session() as s:
            s.send(configure(instances=[{"error": "entropy_unavailable"}])).ok()
            genesis_image().import_into(s)
            s.send({"op": "open"}).err("entropy_unavailable")
            failed = s.send({"op": "observe"}).ok()
            check(count(failed, "entropy", "store") > 0, "positive failed instance-entropy target")
            s.send(configure()).ok()
            opened = s.send({"op": "open"}).ok()
            equal(opened["generation"], 0, "failed open releases ownership/lock for a fresh valid instance")
            pin = id128(823000)
            equal(s.send({"op": "pin", "pin": pin}).ok()["instance_id"], id128(200001), "no predictable fallback instance survives entropy failure")
            s.send({"op": "release", "pin": pin}).ok()
            s.send({"op": "close"}).ok()
    out.append(Case("D06-open-instance-entropy-failure-no-fallback-lock-leak", "T4", "D06/C23/S16/S17", instance_entropy))

    def adoption(h: Harness, phase: str) -> None:
        with h.session() as s:
            w = World(s)
            old, new, commands, _ = _prepared(w)
            prior = s.send({"op": "observe"}).ok()
            replacement_occurrence = _next_occurrence(prior, "current.replaced", None)
            s.send({"op": "cut", "hook": "current.replaced", "occurrence": replacement_occurrence}).ok()
            paused = s.send({"op": "batch", "commands": commands})
            stop = stopped(paused, hook="current.replaced", occurrence=replacement_occurrence)
            chosen = choose(paused, current="new", names="live")
            s.send({"op": "crash", "stop_id": stop["stop_id"], "persistence": chosen.persistence}, chosen.attachments).ok()
            observed = s.send({"op": "observe"}).ok()
            occurrence = _next_occurrence(observed, phase, None)
            s.send({"op": "cut", "hook": phase, "occurrence": occurrence}).ok()
            reopening = s.send({"op": "recover"})
            again = stopped(reopening, hook=phase, occurrence=occurrence)
            next_choice = choose(reopening, current="old", names="stable")
            if phase == "open.adopted":
                equal(next_choice.image.validate()["generation"]["number"], new["generation"], "adoption barrier seals selected new namespace")
            s.send({"op": "crash", "stop_id": again["stop_id"], "persistence": next_choice.persistence}, next_choice.attachments).ok()
            _recover_check(w, next_choice, old, new)
    for phase in ("open.validated", "open.adopted"):
        out.append(Case(f"K08-repeat-crash-{phase}", "T4", "K04/K08/K10", lambda h, p=phase: adoption(h, p)))

    # Refusal controls use independently generated bytes, never implementation templates.
    for label in ("missing-current", "bad-current-json", "noncanonical-current", "current-extra", "current-number-mismatch",
                  "missing-lock", "missing-generation", "same-size-tamper", "wrong-length", "symlink-current", "symlink-shard", "wrong-file-type"):
        image = genesis_image()
        control, _ = image.selected()
        gref = control["generation"]
        if label == "missing-current":
            del image.files["CURRENT"]
        elif label == "bad-current-json":
            image.files["CURRENT"] = b"not-json"
        elif label == "noncanonical-current":
            image.files["CURRENT"] += b"\n"
        elif label == "current-extra":
            image.files["CURRENT"] = canonical({**control, "store_id": "0" * 32})
        elif label == "current-number-mismatch":
            image.files["CURRENT"] = canonical({**control, "number": 1})
        elif label == "missing-lock":
            del image.files["LOCK"]
        elif label == "missing-generation":
            del image.files[image.path(gref)]
        elif label == "same-size-tamper":
            path = image.path(gref)
            image.files[path] = image.files[path].replace(b'"created_ms":0', b'"created_ms":1')
        elif label == "wrong-length":
            image.files[image.path(gref)] += b"x"
        elif label == "symlink-current":
            image.special["CURRENT"] = {"kind": "symlink", "target": "tmp/not-a-control"}
        elif label == "symlink-shard":
            image.special["/".join(image.path(gref).split("/")[:2])] = {"kind": "symlink", "target": "../tmp"}
        elif label == "wrong-file-type":
            image.special[image.path(gref)] = {"kind": "directory"}
        out.append(Case(f"R-selected-{label}", "T4", "P02/P04/K11", lambda h, i=image: _refusal(h, i, "corrupt")))

    for cls, change in (("format", {"format": "future.store"}), ("kind", {"kind": "future-kind"}),
                        ("version", {"version": 2}), ("feature", {"requires": ["a", "z"]})):
        image = genesis_image()
        value = {**envelope("generation", genesis()), **change}
        data = canonical(value)
        ref = {"kind": "generation", "bytes": len(data), "sha256": sha(data)}
        image.files[image.path(ref)] = data
        image.files["CURRENT"] = canonical(current(ref, 0))
        declared_change: dict[str, Any] = change
        declaration = {"class": cls, "value": declared_change["requires"][0] if cls == "feature" else declared_change[cls]}
        out.append(Case(f"R-unsupported-selected-{cls}", "T4", "P04c/K11", lambda h, i=image, d=declaration: _refusal(h, i, error("unsupported", declaration=d))))
    image = _unsupported_child()
    control, _ = image.selected()
    image.files["CURRENT"] = canonical({**control, "number": 99})
    out.append(Case("R-DFS-unsupported-child-before-global-current-number", "T4", "P04e/K11",
                    lambda h, i=image: _refusal(h, i, error("unsupported", declaration={"class": "feature", "value": "a-feature"}))))

    def unselected(h: Harness) -> None:
        image = genesis_image()
        garbage = b"unselected same-store bytes\x00\xff"
        orphan = image.put_blob(garbage)
        image.files[".fvapi-tmp-" + id128(7)] = b"malformed temporary control"
        unselected_generation = {**genesis(), "number": 999, "previous": image.selected()[0]["generation"]}
        image.put_record("generation", unselected_generation)
        with h.session() as s:
            s.send(configure()).ok()
            image.import_into(s)
            opened = s.send({"op": "open"}).ok()
            equal(opened["generation"], 0, "never promote a highest-number orphan/temp")
            pin = id128(821111)
            s.send({"op": "pin", "pin": pin}).ok()
            counts_before = s.send({"op": "observe"}).ok()["counts"]
            s.send({"op": "read-object", "pin": pin, "reference": orphan}).err("caller_reference")
            equal(s.send({"op": "observe"}).ok()["counts"], counts_before, "unselected namespace/digest denied before any file observation")
            exported = Image.from_export(s.send({"op": "export", "include_unselected": True}))
            for path, data in image.files.items():
                equal(exported.files.get(path), data, "recovery deletes/rewrites no temp/orphan")
            s.send({"op": "release", "pin": pin}).ok()
            s.send({"op": "close"}).ok()
    out.append(Case("R-orphans-temps-no-promotion-repair-or-address-grant", "T4", "P03b/K08/K11/R3", unselected))

    def previous_nonedge(h: Harness) -> None:
        image = _unsupported_child()
        # Use a valid raw challenge, while retaining a deliberately absent provenance generation.
        source = image.put_blob(b"source")
        challenge = image.put_record("challenge", {"caller_id": FOUNDER, "format": "synthetic.challenge.v1", "version": 1,
                                                    "challenge": source, "expected_source": source, "snapshot_sha256": source["sha256"],
                                                    "provenance": "founder_provisioned", "provisioned_ms": 0})
        effect = {"operation": 1, "generation": 1, "command": "provision", "caller_id": FOUNDER, "descriptor": challenge}
        p = genesis()
        p.update(number=1, previous={"kind": "generation", "sha256": "f" * 64, "bytes": 1}, last_operation=1,
                 authority=image.history({"name": "authority"}, [effect]))
        p["views"] = {index: {"covered_operation": 0, "tail_count": 1, "tail_bytes": len(canonical(effect))} for index in INDEXES}
        image.select(p)
        image.validate()
        with h.session() as s:
            s.send(configure()).ok()
            image.import_into(s)
            equal(s.send({"op": "open"}).ok()["generation"], 1, "generation.previous is archival, never a startup edge")
            s.send({"op": "close"}).ok()
    out.append(Case("R-provenance-previous-is-not-operational", "T4", "P03b/P24/K08", previous_nonedge))

    def every_call(h: Harness) -> None:
        with h.session() as s:
            w = World(s)
            _, new, commands, _ = _prepared(w)
            before = s.send({"op": "observe"}).ok()
            equal(s.send({"op": "batch", "commands": commands}).ok()["snapshot"], new, "pilot actual command result")
            after = s.send({"op": "observe"}).ok()
            targets = [(event["kind"], event["call"], event["role"], event["occurrence"]) for event in after["events"]
                       if event["seq"] > before["sequence"] and event["kind"] in ("call_before", "call_after")]
            check(bool(targets), "positive owned-syscall discovery control")
            s.send({"op": "close"}).ok()
        # No target-count cap: every emitted actual attempt is tested before/after.
        for kind, call, role, occurrence in targets:
            hook = ("before." if kind == "call_before" else "after.") + call
            for names in ("stable", "live"):
                _crash(h, hook, role, current="old", names=names, target_occurrence=occurrence)
    out.append(Case("K-generated-every-observed-syscall-attempt-before-after-two-images", "T4", "K01/K02/K10/V14/V16", every_call, slow=True))

    def partial_completion(h: Harness) -> None:
        with h.session() as s:
            w = World(s)
            old, new, commands, _ = _prepared(w)
            tickets = [id128(640001 + i) for i in range(len(commands))]
            for ticket, command in zip(tickets, commands, strict=True):
                equal(s.send({"op": "enqueue", "ticket": ticket, "command": command}).header["decision"], "pending", "accepted FIFO ticket")
            obs = s.send({"op": "observe"}).ok()
            occurrence = _next_occurrence(obs, "completion.released", None)
            s.send({"op": "cut", "hook": "completion.released", "occurrence": occurrence}).ok()
            paused = s.send({"op": "drain"})
            stop = stopped(paused, hook="completion.released", occurrence=occurrence)
            check(tickets[0] in paused.header["acknowledged"], "first successful completion is already acknowledged")
            check(tickets[-1] not in paused.header["acknowledged"], "later same-batch success remains unacknowledged")
            selected = choose(paused, current="old", names="stable")
            equal(selected.image.validate()["generation"]["number"], new["generation"], "one acknowledged member forces full batch even under weakest image")
            s.send({"op": "crash", "stop_id": stop["stop_id"], "persistence": selected.persistence}, selected.attachments).ok()
            recovered = _recover_check(w, selected, old, new, close=False)
            equal(recovered["generation"]["number"], new["generation"], "one emitted success preserves the entire complete batch")
            s.send({"op": "completion", "ticket": tickets[0]}).err("invalid")
            s.send({"op": "close"}).ok()
    out.append(Case("K06-partial-FIFO-completion-entire-batch-survives", "T4", "K06/K07/K10/V16", partial_completion))

    def initialization(h: Harness, hook: str, action: str) -> None:
        with h.session() as s:
            s.send(configure()).ok()
            s.send({"op": "cut", "hook": hook, "occurrence": 1}).ok()
            paused = s.send({"op": "init", "store_id": "0" * 32, "founder": FOUNDER})
            stop = stopped(paused, hook=hook, occurrence=1)
            equal(stop["pending"]["op"], "init", "constructive initialization continuation")
            if action == "continue":
                continued = s.send({"op": "continue", "stop_id": stop["stop_id"]}).ok()["response"]
                equal(continued["decision"], "ok", "init continues exactly once")
                equal(continued["result"]["generation"], 0, "initialization result genesis")
                s.send({"op": "close"}).ok()
                equal(s.send({"op": "open"}).ok()["generation"], 0, "acknowledged continued init reopens")
                s.send({"op": "close"}).ok()
            else:
                selected = choose(paused, names=action, current="old")
                s.send({"op": "crash", "stop_id": stop["stop_id"], "persistence": selected.persistence}, selected.attachments).ok()
                recovered = s.send({"op": "recover"})
                if recovered.header["decision"] == "ok":
                    selected.image.validate()
                    equal(recovered.ok()["generation"], 0, "pre-ack init can serve only complete actual genesis bytes")
                    s.send({"op": "close"}).ok()
                else:
                    check(recovered.header.get("error", {}).get("tag") in {"corrupt", "io", "unavailable"}, "incomplete init refuses without repair/promotion")
    for hook in ("init.root_created", "init.locked", "init.dependencies_durable", "init.current_published", "init.root_durable"):
        for action in ("continue", "stable", "live"):
            out.append(Case(f"K09-init-{hook}-{action}", "T4", "K01/K09/V16", lambda h, k=hook, a=action: initialization(h, k, a)))

    from TestsU4.request_fixture import request_image
    for label in ("omitted-rows-checkpoint", "omitted-idempotency-checkpoint", "lost-tail-count", "lost-tail-bytes", "wrong-caller-primary"):
        image, generation, row_ref = request_image()
        if label.startswith("omitted"):
            index = "rows" if "rows" in label else "idempotency"
            checkpoint = image.put_record("index-checkpoint", {
                "caller_id": FOUNDER, "index": index,
                "source": {"operation": 1, "authority": generation["authority"]}, "chunks": {"count": 0, "blocks": 0},
            })
            generation["views"][index] = {"checkpoint": checkpoint, "covered_operation": 1, "tail_count": 0, "tail_bytes": 0}
            image.select(generation)
        elif label == "lost-tail-count":
            generation["views"]["rows"]["tail_count"] = 0
            image.select(generation)
        elif label == "lost-tail-bytes":
            generation["views"]["rows"]["tail_bytes"] -= 1
            image.select(generation)
        else:
            # Rebuild the selected row with a foreign caller, retaining authoritative references to it.
            payload = image.record(row_ref)
            payload["caller_id"] = "foreign"
            foreign = image.put_record("row-revision", payload)
            effect = image.stream(generation["authority"], {"name": "authority"})[0]
            effect["row"] = foreign
            generation["authority"] = image.history({"name": "authority"}, [effect])
            generation["changes"] = image.history({"name": "changes"}, [foreign])
            for view in generation["views"].values():
                view["tail_bytes"] = len(canonical(effect))
            image.select(generation)
        out.append(Case(f"R-authority-{label}", "T4", "P21–P24/I1/I2/K11", lambda h, i=image: _refusal(h, i, "corrupt")))
    image = _unsupported_child()
    _, generation = image.selected()
    generation["last_request"] = 1
    generation["requests"] = {"count": 1, "blocks": 1, "level": 0,
                              "root": {"kind": "history-node", "sha256": "f" * 64, "bytes": 1}}
    image.select(generation)
    out.append(Case("R-DFS-earlier-unsupported-before-later-missing-object", "T4", "P04e/K11",
                    lambda h, i=image: _refusal(h, i, error("unsupported", declaration={"class": "feature", "value": "a-feature"}))))

    from TestsU4.request_fixture import profile_image
    profile_defects = ("build-label", "build-binary", "runtime", "comparator-executable", "comparator-source", "targets",
                       "targets-extra", "targets-noncanonical", "execution-profile", "execution-extra", "execution-noncanonical", "raw-id", "raw-version")
    for defect in profile_defects:
        image, _ = profile_image(defect)
        out.append(Case(f"R-profile-identity-{defect}", "T4", "P13/P13a/K11",
                        lambda h, i=image: _refusal(h, i, error("corrupt", stage="graph"))))

    def positive_profile(h: Harness, variation: str | None) -> None:
        image, profile = profile_image(variation)
        image.validate()
        with h.session() as s:
            s.send(configure()).ok()
            image.import_into(s)
            opened = s.send({"op": "open"}).ok()
            equal((opened["generation"], opened["last_operation"], opened["catalog_revision"]), (1, 1, 0), "profile-only authority is a real healthy store")
            pin = id128(822222)
            s.send({"op": "pin", "pin": pin}).ok()
            profile_payload = image.record(profile)
            reply = s.send({"op": "read-object", "pin": pin, "reference": profile_payload["profile"]["blob"]})
            equal(reply.bodies[reply.ok()["data"]], image.read(profile_payload["profile"]["blob"]), "raw profile exact original spelling retained")
            s.send({"op": "release", "pin": pin}).ok()
            s.send({"op": "close"}).ok()
    for variation in (None, "raw-pretty"):
        out.append(Case(f"R-profile-positive-{variation or 'canonical'}", "T4", "P13/P13a/K08", lambda h, v=variation: positive_profile(h, v)))
    return out
