"""E-A48 reached prepared-source reads: exact node, genuine earlier guards, fresh restage."""

from __future__ import annotations

import copy
from typing import Any

from TestsU4.candidates import Candidates
from TestsU4.cases_diagnostic import namespace, profile
from TestsU4.cases_resources import entropy_counts
from TestsU4.cases_staging import next_hook, reopen, source_closure
from TestsU4.crash_oracle import choose, stopped
from TestsU4.image import Image, Refusal
from TestsU4.issue_fixture import FixtureWorld
from TestsU4.model import World, summary
from TestsU4.oracle import FOUNDER, canonical, decode_canonical, error, id128, sha
from TestsU4.transport import Case, Harness, check, equal

NOOP = {"type": "noop", "caller_id": FOUNDER}


def candidate(kind: str, *, unique: bytes = b"A48 private descriptor\x00\xff") -> tuple[dict[str, Any], dict[str, bytes]]:
    fixture = FixtureWorld()
    facts = Candidates(fixture)
    profile_ref, challenge_ref = facts.descriptors()
    ref = profile_ref if kind == "verification-profile" else challenge_ref
    if kind == "challenge":
        payload = copy.deepcopy(fixture.oracle.supplied(ref))
        payload["challenge"] = fixture.stage_blob(unique)
        ref = fixture.stage_record(kind, payload)
    return ref, source_closure(fixture.oracle, ref)


def supply(w: World, graph: dict[str, bytes], *, omit: str | None = None) -> None:
    for path, data in sorted(graph.items()):
        if path == omit:
            continue
        if path.startswith("records/"):
            record = decode_canonical(data)
            ref = w.stage_record(record["kind"], record["payload"])
        else:
            ref = w.stage_blob(data)
        equal(Image().path(ref), path, "explicit preparation supplies the original exact typed source bytes")


def refuse(w: World, command: dict[str, Any], expected: dict[str, Any]) -> None:
    base = summary(w.state)
    before = Image.from_export(w.session.send({"op": "export", "include_unselected": True}))
    entropy = entropy_counts(w)
    result = w.session.send({"op": "batch", "commands": [command, NOOP]}).ok()
    equal(result, {"results": [{"error": expected}, {"result": {"tag": "noop"}}], "snapshot": base, "effects": []},
          "source refusal has its exact serial error; an unrelated successor still runs without poison")
    equal(entropy_counts(w), entropy, "these decoder/guard/DFS failures issue no allocator primitive")
    after = Image.from_export(w.session.send({"op": "export", "include_unselected": True}))
    equal(namespace(after), namespace(before), "reached source rejection changes no selected or loose physical bytes/names")
    equal(after.closure(), before.closure(), "source rejection changes no committed authority/index/audit/counter state")
    pin = w.pin()
    w.session.send({"op": "release", "pin": pin}).ok()


def unselected(w: World, ref: dict[str, Any]) -> None:
    pin = w.pin()
    before = w.session.send({"op": "observe"}).ok()["counts"]
    w.session.send({"op": "read-object", "pin": pin, "reference": ref}).err("caller_reference")
    equal(w.session.send({"op": "observe"}).ok()["counts"], before, "E-A8 refuses an unselected ref before any private-source read")
    w.session.send({"op": "release", "pin": pin}).ok()


def selected(w: World, ref: dict[str, Any], data: bytes) -> None:
    image = Image.from_export(w.session.send({"op": "export"}))
    equal(image.validate()["effects"], w.effect_records, "provisioned source has the independently submitted authority")
    equal(image.read(ref), data, "selection preserves exact canonical descriptor bytes")
    pin = w.pin()
    equal(w.object(pin, ref), data, "ordinary read now uses genuine committed membership")
    w.session.send({"op": "release", "pin": pin}).ok()


def direct(h: Harness, backend: str, kind: str, gap: str, allow: bool, founder: bool) -> None:
    config = profile()
    config["owner_policy"]["allow"] = allow
    ref, graph = candidate(kind)
    missing = Image().path(ref) if gap == "root" else next(path for path in sorted(graph) if path.startswith("blobs/"))
    with h.session(backend) as session:
        w = World(session, configuration=config)
        supply(w, graph, omit=missing)
        unselected(w, ref)
        caller = FOUNDER if founder else "other-founder"
        command = {"type": "provision", "caller_id": caller, "record": ref}
        expected = error("caller_reference") if not founder else error("owner_rejected") if not allow else error("corrupt", stage="node")
        refuse(w, command, expected)
        supply(w, {missing: graph[missing]})
        if founder and allow:
            equal(w.batch([command])[0], {"result": {"tag": "provisioned", "record": ref}}, "same-ref restage changes reached node to an ordinary successful provision")
            selected(w, ref, graph[Image().path(ref)])
        else:
            refuse(w, command, expected)
            unselected(w, ref)
        w.close()


def decoder_content(h: Harness, backend: str, *, future_received: bool = False) -> None:
    with h.session(backend) as session:
        w = World(session, configuration=profile())
        command = w.request(statement="decoder exact original statement")
        fixture = FixtureWorld()
        payload = {"caller_id": FOUNDER, "route": "request", "body_mode": "json",
                   "captures": fixture.stage_blob(b"decoder opaque received captures"), "query": fixture.stage_blob(b""),
                   "body": fixture.stage_blob(b' {"statement":"decoder exact original statement"} ')}
        content = fixture.stage_record("request-content", payload)
        graph = source_closure(fixture.oracle, content)
        command["context"]["content"] = content
        if future_received:
            command["context"]["received_ms"] = 1
        # The missing raw load precedes typed guards, including a later new-row time inequality.
        refuse(w, command, error("corrupt", stage="node"))
        unselected(w, content)
        supply(w, graph)
        if future_received:
            refuse(w, command, error("invalid"))
            command["context"]["received_ms"] = 0
        result = w.batch([command])[0]["result"]
        equal((result["tag"], result["row"]["payload"]["id"]), ("created", id128(1)), "fresh decoder bytes are used; the old missing-source error is not cached")
        w.validate_reads()
        w.close()


def decoder_entry(h: Harness, backend: str) -> None:
    with h.session(backend) as session:
        w = World(session, configuration=profile())
        facts = Candidates(w)
        facts.provision()
        fixture = FixtureWorld()
        fixture.oracle = copy.deepcopy(w.oracle)
        draft_facts = Candidates(fixture)
        draft = draft_facts.draft("decoder-entry")
        command = draft_facts.admit(draft)
        graph = source_closure(fixture.oracle, draft.record)
        root = Image().path(draft.record)
        supply(w, graph, omit=root)
        supply(w, source_closure(fixture.oracle, command["context"]["content"]))
        if backend == "model":
            w.close()
            reopen(w, 48, allow=False)
        refuse(w, command, error("corrupt", stage="node"))
        # C06 needs the entry payload to construct its typed draft; its owner cannot decide earlier.
        supply(w, {root: graph[root]})
        if backend == "model":
            refuse(w, command, error("owner_rejected"))
            w.close()
            reopen(w, 49)
        equal(w.batch([command])[0]["result"]["tag"], "admitted", "restaged decoder input reaches the unchanged real typed/C06 validation path")
        w.validate_reads()
        w.close()


def crash(h: Harness, *, private: bool) -> None:
    with h.session() as session:
        w = World(session, configuration=profile())
        facts = Candidates(w)
        facts.provision()
        assert facts.challenge_ref is not None
        ref, graph = candidate("challenge", unique=b"A48 actually staged private source\x00\xff")
        supply(w, graph)
        base = summary(w.state)
        before = session.send({"op": "observe"}).ok()
        occurrence = next_hook(before, "close.quiescent")
        session.send({"op": "cut", "hook": "close.quiescent", "occurrence": occurrence}).ok()
        original = session.send({"op": "close"})
        stop = stopped(original, hook="close.quiescent", occurrence=occurrence)
        choice = choose(original, current="old", names="stable")
        equal(choice.image.validate()["effects"], w.effect_records, "actual weakest K image retains the complete acknowledged selected base")
        session.send({"op": "crash", "stop_id": stop["stop_id"], "persistence": choice.persistence}, choice.attachments).ok()
        equal(session.send({"op": "recover"}).ok(), base, "real selected-image recovery succeeds before any missing-source probe")
        recovered = Image.from_export(session.send({"op": "export", "include_unselected": True}))
        equal(namespace(recovered), namespace(choice.image), "no private file promotion, repair, rewrite or cleanup occurs at recovery")
        if not private:
            descriptor = facts.challenge_ref
            data = choice.image.read(descriptor)
            selected(w, descriptor, data)
            equal(w.batch([{"type": "provision", "caller_id": FOUNDER, "record": descriptor}])[0],
                  {"result": {"tag": "provisioned", "record": descriptor}}, "a selected-before-crash descriptor survives as the exact existing no-op")
            equal(summary(w.state), base, "selected no-op never republishes its descriptor")
            w.close()
            return
        original_required_files = len(graph)
        absent = [path for path in graph if path not in choice.image.files]
        mismatched = [path for path, data in graph.items() if path in choice.image.files and choice.image.files[path] != data]
        actual_loss = bool(absent) and not mismatched
        if not actual_loss:
            # E-A45 permits durable loose backing. Test a guaranteed absent reader input, not forced storage loss.
            ref, graph = candidate("challenge", unique=b"A48 never-exposed missing-reader discriminator\x00\xff")
            check(Image().path(ref) not in choice.image.files, "fresh reader ref is absent from the actual image and was never staged")
        session.measurements["A48_missing_source"] = {"actual_staged_loss_exercised": actual_loss,
              "original_required_files": original_required_files,
              "original_absent_files": len(absent), "original_mismatched_files": len(mismatched),
              "coverage_limit": "none" if actual_loss else "K fixes surviving physical backing; exact reader tag tested with a fresh never-staged ref, not claimed as staged-buffer-loss coverage"}
        command = {"type": "provision", "caller_id": FOUNDER, "record": ref}
        unselected(w, ref)
        w.close()
        reopen(w, 50, allow=False)
        refuse(w, command, error("owner_rejected"))
        w.close()
        reopen(w, 51)
        refuse(w, command, error("corrupt", stage="node"))
        supply(w, graph)
        equal(w.batch([command])[0], {"result": {"tag": "provisioned", "record": ref}}, "explicit same-ref preparation changes the isolated reached read from node to success")
        selected(w, ref, graph[Image().path(ref)])
        w.close()


def read_candidate(image: Image, ref: dict[str, Any]) -> None:
    seen: set[tuple[str, str]] = set()
    gray: set[tuple[str, str]] = set()
    def visit(value: Any) -> None:
        if isinstance(value, dict):
            if set(value) in ({"bytes", "sha256"}, {"kind", "bytes", "sha256"}):
                key = value.get("kind", "blob"), value["sha256"]
                data = image.read(value)
                payload = image.record(value) if "kind" in value else data
                if key in gray:
                    raise Refusal(error("corrupt", stage="graph"))
                if key in seen:
                    return
                gray.add(key)
                visit(payload)
                gray.remove(key)
                seen.add(key)
            else:
                for member in sorted(value):
                    visit(value[member])
        elif isinstance(value, list):
            for item in value:
                visit(item)
    visit(ref)


def provision_error(image: Image, ref: dict[str, Any], *, allow: bool, founder: bool) -> dict[str, Any] | None:
    if not founder:
        return error("caller_reference")
    if not allow:
        return error("owner_rejected")
    try:
        read_candidate(image, ref)
    except Refusal as exc:
        return exc.outcome
    return None


def cases() -> list[Case]:
    out = [Case(f"A48-C09-{kind}-{gap}-{backend}-owner-{'allow' if allow else 'reject'}-{'founder' if founder else 'foreign'}",
                "T2", "E-A48/E-A27b/P04/C09", lambda h, b=backend, k=kind, g=gap, a=allow, f=founder: direct(h, b, k, g, a, f))
           for backend in ("pure", "model") for kind in ("challenge", "verification-profile") for gap in ("root", "child")
           for allow in (False, True) for founder in (False, True)]
    out.extend(Case(f"A48-decoder-required-{name}-{backend}", "T5", "E-A48/V04a/C00d", lambda h, b=backend, f=fn: f(h, b))
               for backend in ("pure", "model") for name, fn in (("content", decoder_content), ("entry", decoder_entry)))
    out.append(Case("A48-crash-C09-reached-node-owner-pair-and-restage", "T4", "E-A48/E-A45/K01–K04/C09", lambda h: crash(h, private=True)))
    out.append(Case("A48-selected-before-crash-descriptor-survival-separate", "T4", "E-A48/E-A45/K10/C09", lambda h: crash(h, private=False)))
    out.extend(Case(f"A48-decoder-content-before-new-row-time-{backend}", "T5", "E-A48/E-A44/V04a/C01",
                    lambda h, b=backend: decoder_content(h, b, future_received=True)) for backend in ("pure", "model"))
    return out


def oracle_controls() -> None:
    for kind in ("challenge", "verification-profile"):
        ref, graph = candidate(kind)
        complete = Image(files=copy.deepcopy(graph))
        read_candidate(complete, ref)
        for missing in graph:
            incomplete = Image(files={path: data for path, data in graph.items() if path != missing})
            for allow in (False, True):
                for founder in (False, True):
                    expected = error("caller_reference") if not founder else error("owner_rejected") if not allow else error("corrupt", stage="node")
                    equal(provision_error(incomplete, ref, allow=allow, founder=founder), expected,
                          "generated missing root/child inputs preserve reached-read and genuine earlier guard order")
            equal(provision_error(complete, ref, allow=True, founder=True), None, "exact-byte restage returns to valid candidate traversal")
        root = Image().path(ref)
        altered = complete.clone()
        altered.files[root] = canonical({**decode_canonical(graph[root]), "version": 2})
        new_ref = {**ref, "bytes": len(altered.files[root]), "sha256": sha(altered.files[root])}
        altered.files[altered.path(new_ref)] = altered.files.pop(root)
        child = next(path for path in graph if path.startswith("blobs/"))
        del altered.files[child]
        equal(provision_error(altered, new_ref, allow=True, founder=True),
              error("unsupported", declaration={"class": "version", "value": 2}), "earlier unsupported declaration wins over a later absent descendant; no missing-source pre-scan")
    fixture = FixtureWorld()
    facts = Candidates(fixture)
    facts.provision()
    draft = facts.draft("decoder-control")
    command = facts.admit(draft)
    graph = source_closure(fixture.oracle, draft.record)
    root = Image().path(draft.record)
    partial = Image(files={path: data for path, data in graph.items() if path != root})
    try:
        partial.record(draft.record)
    except Refusal as exc:
        equal(exc.outcome, error("corrupt", stage="node"), "required entry decode reaches node before a typed owner decision exists")
    else:
        raise AssertionError("decoder-required missing entry was fabricated")
    equal(Image(files=graph).record(draft.record), draft.entry, "restage supplies the exact typed entry payload")
    fixture.oracle.allow = False
    before = copy.deepcopy(fixture.image.files)
    equal(fixture.batch([command]), [{"error": error("owner_rejected")}], "after typed construction the genuine later owner guard is reached")
    equal(fixture.image.files, before, "reference owner error has no publication")
    fixture.oracle.allow = True
    equal(fixture.batch([command])[0]["result"]["tag"], "admitted", "same-reference decoder restage ends at an ordinary valid admission")
    fixture.image.validate()
    from TestsU4.cases_receipt_time import ReceiptClockOracle
    from TestsU4.issue_fixture import issue_image
    from TestsU4.model import SerialOracle
    for allow in (False, True):
        for founder in (False, True):
            oracle = SerialOracle(ids=[], allow=allow)
            ref, _ = candidate("challenge")
            command = {"type": "provision", "caller_id": FOUNDER if founder else "other-founder", "record": ref}
            expected = error("caller_reference") if not founder else error("owner_rejected") if not allow else error("corrupt", stage="node")
            equal(oracle.batch([command])[0][0].failure, expected, "serial reference keeps C09 missing-root phase after caller/owner")
    oracle = ReceiptClockOracle(SerialOracle(ids=[]), 0)
    missing_context = {"actor": fixture.context("request", b"{}")["actor"], "received_ms": 1,
                       "content": fixture.context("request", b"{} ")["content"]}
    request = {"type": "request", "context": missing_context, "statement": "source required before time guard"}
    equal(oracle.batch([request])[0][0].failure, error("corrupt", stage="node"), "required context decode precedes the new-row time guard")
    absent_admit = facts.admit(draft)
    admit_oracle = SerialOracle(ids=[], allow=False)
    content_ref = absent_admit["context"]["content"]
    admit_oracle.objects[("request-content", content_ref["sha256"])] = fixture.oracle.supplied(content_ref)
    equal(admit_oracle.batch([absent_admit])[0][0].failure, error("corrupt", stage="node"),
          "typed admission entry is not fabricated from a missing decoder source")
    admit_oracle.objects[("entry-revision", draft.record["sha256"])] = draft.entry
    equal(admit_oracle.batch([absent_admit])[0][0].failure, error("corrupt", stage="node"), "receipt decoder source is required too")
    admit_oracle.objects[("admission-receipt", draft.receipt["sha256"])] = fixture.oracle.supplied(draft.receipt)
    equal(admit_oracle.batch([absent_admit])[0][0].failure, error("caller_reference"), "after decoding, missing committed challenge provenance keeps its earlier pure guard")
    raw_source, _, issue = issue_image(loose=True)
    empty = SerialOracle(ids=[])
    equal(empty.batch([issue])[0][0].failure, error("corrupt", stage="node"), "missing receipt decode precedes the typed retained-entry guard")
    receipt = raw_source.oracle.supplied(issue["receipt"])
    empty.objects[("delivery-receipt", issue["receipt"]["sha256"])] = receipt
    equal(empty.batch([issue])[0][0].failure, error("caller_reference"), "present receipt with absent entry retains the genuine E-A47 guard")
