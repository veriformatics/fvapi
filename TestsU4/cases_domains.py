"""C02/C04/C06/C07 + P13–P17 positive/compound-rejection cases, model only."""

from __future__ import annotations

import copy
import random
from typing import Any

from TestsU4.candidates import Candidates, Draft, assert_identities
from TestsU4.image import Image
from TestsU4.model import SerialOracle, World, summary, with_world
from TestsU4.oracle import FOUNDER, RAW, blob, canonical, configure, envelope, error, genesis, id128, reference, target
from TestsU4.transport import Case, Harness, check, equal


def seeded(w: World, *, checker: bool = True, coverage: str = "full") -> tuple[Candidates, dict[str, Any]]:
    facts = Candidates(w)
    facts.provision()
    draft = facts.draft(checker=checker, coverage=coverage)
    w.batch([facts.admit(draft)])
    return facts, draft.entry


def rejected(w: World, command: dict[str, Any], expected_tag: str | None = None) -> dict[str, Any]:
    before = summary(w.state)
    before_image = Image.from_export(w.session.send({"op": "export"}))
    reply = w.session.send({"op": "batch", "commands": [command]}).ok()
    equal(set(reply), {"results", "snapshot", "effects"}, "closed rejected-batch result")
    equal(reply["snapshot"], before, "compound rejection preserves every counter/generation")
    equal(reply["effects"], [], "compound rejection publishes no authority/audit")
    equal(len(reply["results"]), 1, "one failed serial position")
    equal(set(reply["results"][0]), {"error"}, "compound invalid input cannot succeed")
    if expected_tag is not None:
        equal(reply["results"][0]["error"], error(expected_tag), "exact command join/provenance rejection")
    else:
        check(reply["results"][0]["error"].get("tag") in {"invalid", "caller_reference", "missing_entry", "missing_row",
              "revision_conflict", "duplicate", "owner_rejected", "stale_basis", "corrupt"}, "declared pure/graph rejection class")
    after_image = Image.from_export(w.session.send({"op": "export"}))
    equal(after_image.files["CURRENT"], before_image.files["CURRENT"], "rejection preserves exact CURRENT bytes")
    equal(after_image.closure(), before_image.closure(), "rejection preserves exact selected closure")
    return reply["results"][0]["error"]


def resolved_miss(w: World, *, statement: str = "independent challenge\r\nλ") -> tuple[dict[str, Any], dict[str, Any]]:
    keys: dict[str, str] = {"artifact_sha256": "a" * 64}
    w.batch([w.miss(keys)])
    row = w.batch([w.miss(keys)])[0]["result"]["row"]["payload"]
    context = w.context("resolve", canonical({"statement": statement}), route_captures={"id": row["id"]})
    command = {"type": "row-update", "context": context, "row": row["id"], "expected_revision": row["revision"],
               "action": "resolve", "state": "queued"}
    audit = w.stage_record("request-record", w.oracle.audit(command, "resolve", 200, "row_updated"))
    resolution = {"statement": statement, "request": audit}
    command["resolved"] = resolution
    snapshot = w.batch([command])[0]["result"]["row"]
    equal(snapshot["payload"]["resolved"], resolution, "first resolve retains its exact statement + audit ref")
    return snapshot, resolution


def later_update(w: World, row: str, action: str, resolution: dict[str, Any] | None = None) -> dict[str, Any]:
    state = {"claim": "being_proved", "release": "queued", "decline": "declined"}[action]
    fields: dict[str, Any] = {"reason": "closed"} if action == "decline" else {}
    if resolution is not None:
        fields["resolved"] = copy.deepcopy(resolution)
    return w.update(row, action=action, state=state, **fields)


def cases() -> list[Case]:
    out: list[Case] = []

    def add(ident: str, fn: Any, source: str) -> None:
        out.append(Case(ident, "T2", source, lambda h, f=fn: with_world(h, f)))

    def admit(w: World) -> None:
        facts, entry = seeded(w)
        equal((w.state.operation, w.state.request, w.state.answer, w.state.change, w.state.catalog), (3, 1, 0, 0, 1), "two provision effects + one atomic admission")
        image = Image.from_export(w.session.send({"op": "export"}))
        selected = image.validate()
        equal(selected["effects"], w.effect_records, "admission authority from independently submitted commands")
        assert facts.profile_ref is not None
        assert_identities(image, facts.profile_ref)
        receipt = image.record(entry["admission"])
        evidence = image.stream(receipt["evidence"], {"name": "evidence", "entry": {"id": entry["id"], "revision": entry["revision"]}})
        equal([image.record(ref)["target"] for ref in evidence], entry["targets"], "one evidence record for each sorted target")
        for ref in evidence:
            record = image.record(ref)
            equal(record["profile"], receipt["profile"], "single retained profile across receipt evidence")
            equal(record["challenge"], receipt["challenge"], "same independently provisioned challenge")
            equal([run["name"] for run in record["kernels"]], facts.kernel_order, "kernel order from retained public profile")
        w.validate_reads()
    add("C06-admit-complete-profile-challenge-evidence-archive", admit, "P06/P13–P16/C06/C09")

    def optional_row(w: World) -> None:
        facts = Candidates(w)
        facts.provision()
        created = w.batch([w.request(statement=facts.source.decode())])[0]["result"]["row"]
        row_id = created["payload"]["id"]
        origin = created["payload"]["origin"]
        draft = facts.draft()
        result = w.batch([facts.admit(draft, row={"id": row_id, "expected_revision": 1})])[0]["result"]
        equal(result["row"]["payload"]["state"], "added", "admission closes row in same compound effect")
        equal(result["row"]["payload"]["origin"], origin, "row's independent challenge origin retained")
        equal((w.state.change, w.state.catalog), (2, 1), "one row revision/change + one catalog publication")
        w.validate_reads()
    add("C06-admit-with-row-atomic-origin-preserving", optional_row, "C06/P07/P08/P16")

    def revision(w: World) -> None:
        facts, first = seeded(w)
        second = facts.draft(revision=2, targets=[target("b", 3)])
        other = facts.draft(entry_id="another", checker=False, targets=[target("a", 4)])
        w.batch([facts.admit(second), facts.admit(other)])
        equal(w.state.catalog, 3, "exactly one catalog increment per admitted revision")
        w.validate_reads()
        pin = w.pin()
        first_ref = w.actual_entries[(first["id"], 1)]["record"]
        equal(w.object(pin, first_ref), canonical(envelope("entry-revision", first)), "later publication never rewrites old entry bytes")
        for spec in ("a", "b", "z"):
            items = w.page(pin, "spec", filter={"spec_id": spec})["items"]
            expected = [{"spec_id": spec, "entry": {"id": p["id"], "revision": p["revision"]}}
                        for _, p in sorted(w.state.entries.items()) if any(t["spec_id"] == spec for t in p["targets"])]
            equal(items, expected, "postings retain historical and current revisions")
        w.session.send({"op": "release", "pin": pin}).ok()
    add("C06-entry-revisions-contiguous-all-revision-discovery", revision, "P06/P22/C06/I1")

    for defect in ("expected-revision", "duplicate", "row-CAS"):
        def cas(w: World, defect: str = defect) -> None:
            facts, _ = seeded(w)
            if defect == "duplicate":
                draft = facts.draft()
                command = facts.admit(draft)
                command["expected_revision"] = 1
                expected = "duplicate"
            else:
                draft = facts.draft(revision=2)
                command = facts.admit(draft)
                if defect == "expected-revision":
                    command["expected_revision"] = 0
                    expected = "revision_conflict"
                else:
                    row = w.batch([w.request(statement=facts.source.decode())])[0]["result"]["row"]["payload"]
                    command["row"] = {"id": row["id"], "expected_revision": 2}
                    expected = "revision_conflict"
            before = summary(w.state)
            equal(w.batch([command]), [{"error": error(expected)}], "C06 expected-revision guard")
            equal(summary(w.state), before, "rejected admission publishes no audit")
        add(f"C06-reject-{defect}-no-audit", cas, "C00c/C06/C11")

    for tuple_kind in ("retained-identical", "retained-different", "absent-next", "absent-gap"):
        for cas_kind in ("matched", "entry-stale", "row-stale", "missing-row"):
            for allow in (False, True):
                def admission_order(w: World, tuple_kind: str = tuple_kind, cas_kind: str = cas_kind, allow: bool = allow) -> None:
                    facts, first = seeded(w)
                    row = w.batch([w.request(statement="independent optional admission row")])[0]["result"]["row"]["payload"]
                    if not allow:
                        w.close()
                        config = copy.deepcopy(w.configuration)
                        config["owner_policy"]["allow"] = False
                        w.session.send(config).ok()
                        equal(w.session.send({"op": "open"}).ok(), summary(w.state), "same retained tuples/rows under rejecting owner")
                        w.oracle.allow = False
                    if tuple_kind == "retained-identical":
                        retained = w.actual_entries[(first["id"], 1)]
                        draft = Draft(copy.deepcopy(first), retained["record"], first["admission"], [])
                    else:
                        draft = facts.draft(revision=1 if tuple_kind == "retained-different" else 2 if tuple_kind == "absent-next" else 3)
                        if tuple_kind == "retained-different":
                            draft.entry["title"] = "alternate bytes for the retained tuple"
                            draft.record = w.stage_record("entry-revision", draft.entry)
                            check(draft.record != w.actual_entries[(first["id"], 1)]["record"], "duplicate probe genuinely supplies different entry bytes")
                    command = facts.admit(draft, row={"id": id128(900000) if cas_kind == "missing-row" else row["id"],
                                                      "expected_revision": 2 if cas_kind == "row-stale" else 1})
                    command["expected_revision"] = 0 if cas_kind in {"entry-stale", "missing-row"} else 1
                    expected = ("missing_row" if cas_kind == "missing-row" else "revision_conflict" if cas_kind != "matched" else
                                "duplicate" if tuple_kind.startswith("retained-") else "revision_conflict" if tuple_kind == "absent-gap" else
                                "owner_rejected" if not allow else None)
                    if expected is None:
                        result = w.batch([command])[0]["result"]
                        equal((result["tag"], result["entry"]["revision"], result["row"]["payload"]["revision"]),
                              ("admitted", 2, 2), "absent exact next tuple + both matched CAS is a positive admission")
                    else:
                        before = [item for item in w.session.send({"op": "observe"}).ok()["counts"] if item["call"] == "entropy"]
                        rejected(w, command, expected)
                        after = [item for item in w.session.send({"op": "observe"}).ok()["counts"] if item["call"] == "entropy"]
                        equal(after, before, "CAS/duplicate/derived-next/owner rejection consumes no allocator event")
                        successor = w.request(statement="successor after rejected admission") if allow else {"type": "noop", "caller_id": FOUNDER}
                        results = w.batch([command, successor])
                        equal(results[0], {"error": error(expected)}, "same rejection remains command-local in a batch")
                        if allow:
                            equal(results[1]["result"]["row"]["payload"]["id"], id128(2), "next command runs from unchanged state and first unused id")
                        else:
                            equal(results[1], {"result": {"tag": "noop"}}, "rejecting policy never suppresses a following independent no-op")
                    w.validate_reads()
                add(f"C06-E-A35-{tuple_kind}-{cas_kind}-owner-{'allow' if allow else 'reject'}", admission_order, "E-A35/C00d/C06/C11b/C21")

    def miss_before_provision(w: World) -> None:
        facts = Candidates(w)
        draft = facts.draft()
        rejected(w, facts.admit(draft), "caller_reference")
        equal(w.state.operation, 0, "merely staged challenge/profile are not authoritative provision")
    add("C06-independent-challenge-must-already-be-provisioned", miss_before_provision, "P14/C06/C09/E-A17")

    def staged_provision(w: World) -> None:
        facts = Candidates(w)
        profile, challenge = facts.descriptors()
        draft = facts.draft()
        results = w.batch([{"type": "provision", "caller_id": FOUNDER, "record": profile},
                           {"type": "provision", "caller_id": FOUNDER, "record": challenge}, facts.admit(draft)])
        equal(results[-1], {"error": error("caller_reference")}, "staged C09 does not satisfy committed challenge provenance")
        equal((w.state.operation, w.state.request, w.state.catalog), (2, 0, 0), "independent C09 successes survive; failed admission has no audit")
        w.validate_reads()
        committed_draft = facts.draft()
        w.batch([facts.admit(committed_draft)])
        pin = w.pin()
        w.session.send({"op": "read-object", "pin": pin, "reference": draft.record}).err("caller_reference")
        w.session.send({"op": "release", "pin": pin}).ok()
    add("C06-same-batch-C09-not-yet-committed", staged_provision, "C06/C09/C21/E-A17")

    def mismatch_precedence(w: World) -> None:
        facts = Candidates(w)
        a, b = facts.draft("first"), facts.draft("second")
        command = facts.admit(a)
        command["receipt"] = b.receipt
        command["expected_revision"] = 99
        rejected(w, command, "invalid")
    add("C06-tuple-invalid-before-provenance-and-CAS", mismatch_precedence, "C00d/E-A16/E-A17")

    def receipt_substitution(w: World) -> None:
        facts = Candidates(w)
        facts.provision()
        a, b = facts.draft("first"), facts.draft("second")
        command = facts.admit(a)
        command["receipt"] = b.receipt
        rejected(w, command, "invalid")
        equal(w.state.catalog, 0, "wrong entry/receipt identity cannot be published")
    add("C06-receipt-entry-substitution-rejected", receipt_substitution, "P06/P16/C06")

    def owner_rejected(w: World) -> None:
        facts, entry = seeded(w)
        draft = facts.draft(revision=2)
        w.close()
        config = copy.deepcopy(w.configuration)
        config["owner_policy"]["allow"] = False
        w.session.send(config).ok()
        equal(w.session.send({"op": "open"}).ok(), summary(w.state), "same durable graph under explicit false owner fixture")
        w.oracle.allow = False
        w.batch([facts.admit(draft)])
        hit = facts.lookup(entry)
        equal(w.batch([hit]), [{"error": error("owner_rejected")}], "lookup owner condition not bypassed")
        check_command = facts.check_answer(entry)
        equal(w.batch([check_command]), [{"error": error("owner_rejected")}], "checker owner condition not bypassed")
    add("C02-C04-C06-owner-rejection-valid-structural-graph", owner_rejected, "V02a/C00d/C02/C04/C06")

    def hits(w: World) -> None:
        facts, entry = seeded(w)
        fields = {"spec_id": entry["targets"][0]["spec_id"], "artifact_sha256": entry["subject"]["artifact_sha256"],
                  "statement_digest": entry["targets"][1]["statement_digest"]}
        commands = []
        prestate = w.state.operation
        for mask in range(1, 8):
            keys = {key: value for i, (key, value) in enumerate(fields.items()) if mask & (1 << i)}
            command = facts.lookup(entry, keys)
            command["basis"]["decision_operation"] = prestate + len(commands)
            commands.append(command)
        w.batch(commands)
        equal((w.state.request, w.state.answer, w.state.change, w.state.catalog), (8, 7, 0, 1), "hit allocates only operation/request/answer/issuance")
        w.validate_reads()
    add("C02-hit-all-key-tuples-separate-targets-atomic-issuance", hits, "P00d/P12/P17/C02/W1a")

    for defect in ("catalog", "decision", "instance", "missing-entry"):
        def bad_basis(w: World, defect: str = defect) -> None:
            facts, entry = seeded(w)
            command = facts.lookup(entry)
            expected = "stale_basis"
            if defect == "catalog":
                command["expected_catalog_revision"] += 1
            elif defect == "decision":
                command["basis"]["decision_operation"] -= 1
            elif defect == "instance":
                command["basis"]["store_id"] = "f" * 32
            else:
                command = facts.lookup({**entry, "id": "absent"})
                expected = "missing_entry"
            before = summary(w.state)
            equal(w.batch([command]), [{"error": error(expected)}], "C02 stale/missing precondition")
            equal(summary(w.state), before, "stale work never substitutes a current answer")
        add(f"C02-revalidate-{defect}", bad_basis, "C00d/C02/P20c/E-A7")

    def issuance(w: World) -> None:
        facts, entry = seeded(w)
        lookup = facts.lookup(entry)
        w.batch([lookup])
        counters = summary(w.state)
        duplicate = {"type": "issue-reference", "caller_id": FOUNDER, "receipt": lookup["issuance"]}
        equal(w.batch([duplicate]), [{"error": error("duplicate")}], "already authoritative identical receipt is duplicate")
        equal(summary(w.state), counters, "duplicate issuance has no allocations")
        receipt = facts.issuance(lookup["context"], entry, outcome="hit", at_ms=1)
        w.batch([{"type": "issue-reference", "caller_id": FOUNDER, "receipt": receipt}])
        equal((w.state.request, w.state.answer, w.state.change, w.state.catalog),
              (counters["last_request"], counters["last_answer"], counters["last_change_seq"], counters["catalog_revision"]),
              "independent issue-reference reuses the original request/answer")
        equal(w.state.operation, counters["last_operation"] + 1, "only one receipt authority effect")
        w.validate_reads()
    add("C07-existing-request-receipt-only-and-duplicate", issuance, "P17/C07/C11/C12")

    for status in ("kernel_certificate", "compiled_evaluation", "failed"):
        for coverage in ("full", "partial"):
            for verdict in ("accept", "reject"):
                def check_result(w: World, status: str = status, coverage: str = coverage, verdict: str = verdict) -> None:
                    facts, entry = seeded(w, coverage=coverage)
                    command = facts.check_answer(entry, status=status, verdict=verdict)
                    result = w.batch([command])[0]["result"]["answer"]
                    p = result["payload"]["result"]
                    equal((p["verdict"], p["coverage"], p["verification"]["status"]), (verdict, coverage, status), "three independent result axes retained")
                    equal((w.state.answer, w.state.change), (1, 0), "check creates answer, not demand row")
                    pin = w.pin()
                    equal(w.object(pin, p["input"]), RAW, "certificate/evaluation binds exact raw input bytes")
                    receipt = w.oracle.supplied(command["issuance"])
                    assert isinstance(receipt, dict)
                    equal(len(receipt["offered"]), 2 if status == "kernel_certificate" else 1, "archive plus optional exact certificate, one atomic receipt")
                    if status == "kernel_certificate":
                        equal(receipt["answer"], result["record"], "certificate receipt names exact generated answer")
                        equal(receipt["offered"][1], p["verification"]["certificate"], "certificate ref never dropped or swapped")
                    w.session.send({"op": "release", "pin": pin}).ok()
                    w.validate_reads()
                add(f"C04-{status}-{coverage}-{verdict}", check_result, "P12/P17/C04/C00a")

    for length in (0, 1, 65536):
        def input_boundary(w: World, length: int = length) -> None:
            facts, entry = seeded(w)
            data = (bytes(range(256)) * ((length + 255) // 256))[:length]
            result = w.batch([facts.check_answer(entry, data=data)])[0]["result"]["answer"]["payload"]["result"]
            pin = w.pin()
            equal(w.object(pin, result["input"]), data, "complete input at exact allowed boundary")
            w.session.send({"op": "release", "pin": pin}).ok()
        add(f"C04-input-bytes-{length}", input_boundary, "P10/P12/C04")

    def input_mismatch(w: World) -> None:
        facts, entry = seeded(w)
        command = facts.check_answer(entry)
        command["input"] = w.stage_blob(b"different exact input")
        rejected(w, command, "caller_reference")
        equal(w.state.answer, 0, "mismatched input cannot acquire a successful answer/issuance")
    add("C04-reject-input-body-substitution", input_mismatch, "P10/P12/C04")

    def wrong_issuance(w: World) -> None:
        facts, entry = seeded(w)
        command = facts.lookup(entry)
        alternate = facts.check_answer(entry, status="kernel_certificate")
        command["issuance"] = alternate["issuance"]
        rejected(w, command, "caller_reference")
        equal(w.state.answer, 0, "cross-operation receipt cannot be attached to a lookup answer")
    add("C02-C04-request-receipt-substitution", wrong_issuance, "P12/P17/C02/C04")

    def structural_owner(w: World) -> None:
        facts = Candidates(w)
        facts.provision()
        draft = facts.draft(kernel_status="reject")
        w.batch([facts.admit(draft)])
        image = Image.from_export(w.session.send({"op": "export"}))
        for evidence_ref in draft.evidence:
            equal({run["status"] for run in image.record(evidence_ref)["kernels"]}, {"reject"},
                  "test-only owner assertion preserves facts; U4 does not reinterpret them as real acceptance")
        equal(w.state.catalog, 1, "constant true dev owner is distinct from the real U12 admission policy")
    add("C06-dev-owner-fixture-does-not-assert-kernel-truth", structural_owner, "V02a/P15/C06/O")

    def second_open(w: World, state: str = "queued") -> None:
        keys = {"spec_id": "same"}
        first = w.batch([w.miss(keys)])[0]["result"]["row"]["payload"]
        w.batch([w.update(first["id"], action="decline", state="declined", reason="closed")])
        second = w.batch([w.miss(keys)])[0]["result"]["row"]["payload"]
        command = w.update(first["id"], action="claim", state=state)
        expected, counters = copy.deepcopy(w.oracle).batch([command])
        equal(expected[0].failure, error("invalid"), "independent oracle enforces latest-open uniqueness")
        equal(counters, summary(w.state), "oracle second-open refusal preserves all counters")
        rejected(w, command, "invalid")
        pin = w.pin()
        page = w.page(pin, "open-miss", filter={"keys": keys})
        equal([item["id"] for item in page["items"]], [second["id"]], "dev allow-all cannot create a second latest open miss")
        w.session.send({"op": "release", "pin": pin}).ok()
    add("C05-dev-owner-cannot-bypass-open-miss-uniqueness", second_open, "C05/V02a/Q2/E-A18")
    add("C05-dev-owner-open-miss-uniqueness-being_proved", lambda w: second_open(w, "being_proved"), "C05/V02a/Q2/E-A18")

    for state in ("queued", "being_proved"):
        def reopen(w: World, state: str = state) -> None:
            keys = {"spec_id": "same", "artifact_sha256": "a" * 64}
            first = w.batch([w.miss(keys)])[0]["result"]["row"]
            row_id = first["payload"]["id"]
            w.batch([w.miss(keys)])
            w.batch([w.miss(keys, caller="another-caller")])
            w.batch([w.miss({**keys, "artifact_sha256": "b" * 64})])
            context = w.context("resolve", canonical({"statement": "retained challenge"}), route_captures={"id": row_id})
            resolve = {"type": "row-update", "context": context, "row": row_id, "expected_revision": 2,
                       "action": "resolve", "state": "queued"}
            audit = w.stage_record("request-record", w.oracle.audit(resolve, "resolve", 200, "row_updated"))
            resolve["resolved"] = {"statement": "retained challenge", "request": audit}
            w.batch([resolve])
            active = {"caller_id": FOUNDER, "row": row_id, "number": 1, "version": 1, "event": 1,
                      "state": "active", "claimed_ms": 0, "expires_ms": 100}
            w.batch([w.update(row_id, action="claim", state="being_proved", attempt=w.stage_record("row-attempt", active))])
            ended = {**active, "version": 2, "event": 2, "state": "closed", "ended_ms": 0}
            closed = w.batch([w.update(row_id, action="decline", state="declined", reason="closed",
                                       attempt=w.stage_record("row-attempt", ended))])[0]["result"]["row"]
            reopened = w.batch([w.update(row_id, action="claim", state=state)])[0]["result"]["row"]
            old, new = closed["payload"], reopened["payload"]
            equal((new["revision"], new["seq"]), (old["revision"] + 1, old["seq"] + 1), "one reopen revision/change")
            equal(new["state"], state, "allow-all permits an isolated structural reopen")
            equal((new["count"], new["resolved"]["statement"], new["attempt_count"], new["attempt_events"]),
                  (2, "retained challenge", 1, 2), "nonempty coalesce/resolve/attempt facts exercise preservation")
            equal({key: value for key, value in new.items() if key not in {"state", "reason", "revision", "seq", "updated_ms"}},
                  {key: value for key, value in old.items() if key not in {"state", "reason", "revision", "seq", "updated_ms"}},
                  "reopen preserves count/origin/challenge/attempt facts")
            check("reason" not in new and "entry" not in new, "reopened state clears closed-state fields")
            pin = w.pin()
            equal(w.page(pin, "open-miss", filter={"keys": keys})["items"],
                  [{"caller_id": FOUNDER, "keys": keys, "id": row_id, "record": reopened["record"]}],
                  "reopen restores the sole latest-open binding")
            equal(w.object(pin, old["origin"]), canonical(envelope("row-origin", w.state.origins[(FOUNDER, row_id)])),
                  "same immutable miss origin after reopen")
            w.session.send({"op": "release", "pin": pin}).ok()
            coalesced = w.batch([w.miss(keys)])[0]["result"]["row"]["payload"]
            equal((coalesced["id"], coalesced["count"], coalesced["state"]), (row_id, 3, state),
                  "later miss coalesces into the restored binding")
            w.validate_reads()
        add(f"C05-dev-owner-isolated-closed-miss-reopen-{state}", reopen, "C05/V02a/Q2/E-A18; U13 closure law uncredited")

    for action in ("claim", "release", "decline"):
        def carry_resolution(w: World, action: str = action, *, supply: bool = True) -> None:
            initial, resolution = resolved_miss(w)
            row_id = initial["payload"]["id"]
            if action == "release":
                w.batch([w.update(row_id, action="claim", state="being_proved")])
            before = copy.deepcopy(w.state.rows[(FOUNDER, row_id)])
            command = later_update(w, row_id, action, resolution if supply else None)
            equal("resolved" in command, supply, "E-A33 fixture supplies the field only for explicit carry")
            after = w.batch([command])[0]["result"]["row"]
            equal(after["payload"]["resolved"], resolution, "later update retains the first resolution without resolving it again")
            equal((after["payload"]["count"], after["payload"]["origin"]), (before["count"], before["origin"]), "resolution carry preserves count/origin")
            equal((after["payload"]["revision"], after["payload"]["seq"]), (before["revision"] + 1, before["seq"] + 1), "one later row revision/change")
            check(resolution["request"] != w.actual_audits[-1]["record"], "retained resolution names its first resolve audit, not the later action audit")
            pin = w.pin()
            equal(w.object(pin, after["record"]), canonical(envelope("row-revision", after["payload"])), "selected later revision keeps exact resolution bytes")
            equal(w.object(pin, initial["record"]), canonical(envelope("row-revision", initial["payload"])), "first resolved revision stays immutable")
            w.session.send({"op": "release", "pin": pin}).ok()
            w.validate_reads()
        add(f"C05-resolved-identical-carry-{action}", carry_resolution, "P08/C05/V04a; first resolution retained exactly")
        add(f"C05-resolved-omitted-retained-{action}", lambda w, f=carry_resolution: f(w, supply=False), "P08/C05/E-A33; omitted resolution retained exactly")

        for difference in ("statement", "request", "both"):
            def changed_resolution(w: World, action: str = action, difference: str = difference) -> None:
                initial, resolution = resolved_miss(w)
                row_id = initial["payload"]["id"]
                if action == "release":
                    w.batch([w.update(row_id, action="claim", state="being_proved")])
                changed = copy.deepcopy(resolution)
                if difference in {"statement", "both"}:
                    changed["statement"] += " changed"
                command = later_update(w, row_id, action, changed)
                if difference in {"request", "both"}:
                    changed["request"] = w.stage_record("request-record", w.oracle.audit(command, action, 200, "row_updated"))
                    command["resolved"] = changed
                check(changed != resolution, "negative fixture changes the retained complete resolution tuple")
                rejected(w, command, "invalid")
                good = w.batch([later_update(w, row_id, action, resolution)])[0]["result"]["row"]
                equal(good["payload"]["resolved"], resolution, "rejected replacement leaves the original resolution available")
                w.validate_reads()
            add(f"C05-resolved-replacement-{action}-{difference}-rejected", changed_resolution, "P08/C05/E-A33; changed resolution invalid")

    for state in ("queued", "being_proved"):
        def repeat_resolve(w: World, state: str = state) -> None:
            initial, resolution = resolved_miss(w)
            row_id = initial["payload"]["id"]
            command = w.update(row_id, action="resolve", state=state, resolved=copy.deepcopy(resolution))
            # A changed state isolates once-only resolution from the separate no-op guard.
            rejected(w, command, "invalid")
            updated = w.batch([later_update(w, row_id, "claim", resolution)])[0]["result"]["row"]
            equal(updated["payload"]["resolved"], resolution, "second resolve cannot replace or consume the first resolution")
            w.validate_reads()
        add(f"C05-second-resolve-{state}-rejected", repeat_resolve, "P08/C05/E-A33; repeated resolution invalid")

    def opaque(w: World) -> None:
        content = w.stage_record("request-content", {"caller_id": FOUNDER, "route": "request", "body_mode": "json",
                                                       "captures": w.stage_blob(RAW), "query": w.stage_blob(b"%+\\x00"),
                                                       "body": w.stage_blob(RAW)})
        command = {"type": "request", "context": {"actor": w.actor(), "received_ms": 0, "content": content},
                   "statement": "validated typed source supplied by the owning layer"}
        w.batch([command])
        pin = w.pin()
        stored = w.oracle.supplied(content)
        assert isinstance(stored, dict)
        equal(w.object(pin, stored["captures"]), RAW, "captures remain opaque exact bytes")
        equal(w.object(pin, stored["query"]), b"%+\\x00", "query remains opaque exact bytes")
        equal(w.object(pin, stored["body"]), RAW, "U4 never parses even a json-mode retained body")
        w.session.send({"op": "release", "pin": pin}).ok()
    add("C01-P10-captures-query-body-opaque-binary", opaque, "P10/A4/C01")

    def received_snapshots(w: World) -> None:
        old_scope, old_policy = w.scope, w.policy
        first = w.batch([w.request(statement="same intent", idempotency_key="key")])[0]["result"]["row"]
        w.scope = w.stage_blob(b"replacement received scope")
        w.policy = w.stage_blob(b"replacement received policy")
        replay = w.batch([w.request(statement="same intent", idempotency_key="key", credential="replacement")])[0]["result"]["row"]
        equal(replay, first, "credential/policy replacement cannot alter original row/origin")
        w.close()
        equal(w.session.send({"op": "open"}).ok(), summary(w.state), "retained received snapshots survive reopen")
        pin = w.pin()
        original, newer = [item["payload"] for item in w.actual_audits]
        equal((original["scope"], original["policy"]), (old_scope, old_policy), "original audit retains received identity")
        equal((newer["scope"], newer["policy"]), (w.scope, w.policy), "replay audit retains replacement received identity")
        equal(w.object(pin, old_scope), b"synthetic scope snapshot", "old immutable scope bytes never reconstructed from current credentials")
        equal(w.object(pin, old_policy), b"synthetic policy snapshot", "old immutable policy bytes retained")
        w.session.send({"op": "release", "pin": pin}).ok()
        w.validate_reads()
    add("C01-received-scope-policy-snapshots-not-current-credentials", received_snapshots, "P00e/P11/C01/Q1")

    def reference_precedence(w: World) -> None:
        data = canonical(envelope("generation", genesis()))
        selected = reference("generation", genesis())
        same_digest_other_namespace = w.stage_blob(data)
        pin = w.pin()
        equal(w.object(pin, selected), data, "selected root is readable by its exact byte reference")
        w.session.send({"op": "read-object", "pin": pin, "reference": {**selected, "kind": "challenge"}}).err("corrupt", stage="expected_kind")
        w.session.send({"op": "read-object", "pin": pin, "reference": {**selected, "bytes": len(data) + 1, "kind": "challenge"}}).err("corrupt", stage="length")
        before = w.session.send({"op": "observe"}).ok()["counts"]
        w.session.send({"op": "read-object", "pin": pin, "reference": same_digest_other_namespace}).err("caller_reference")
        equal(w.session.send({"op": "observe"}).ok()["counts"], before, "namespace membership denied before any file observation")
        w.session.send({"op": "release", "pin": pin}).ok()
    out.append(Case("P-read-object-selected-length-kind-and-namespace-precedence", "T1", "P04/E-A6/E-A8", lambda h: with_world(h, reference_precedence)))

    def staged_failure(w: World) -> None:
        first = w.request(statement="successful predecessor")
        context = w.context("check", RAW, route_captures={"id": "absent"})
        basis = {"store_id": w.state.store_id, "generation": 1, "operation": 1, "decision_operation": 1, "catalog_revision": 0}
        failure = {"type": "semantic-failure", "context": context, "route": "check", "status": 404,
                   "outcome": "unknown_entry", "basis": basis}
        results = w.batch([first, failure])
        equal(results[1]["result"]["tag"], "recorded_failure", "staged basis names current in-flight prefix/group")
        equal((w.state.operation, w.state.request, w.state.change), (2, 2, 1), "staged audit-only failure has no answer/row mutation")
        w.validate_reads()
    add("C08-staged-prefix-generation-and-serial-decision", staged_failure, "P20c/C08/C21/E-A7")

    for basis_change in ({"generation": 1}, {"operation": 1}, {"catalog_revision": 1}):
        def forged(w: World, basis_change: dict[str, int] = basis_change) -> None:
            command = w.miss({"spec_id": "spec"})
            command["basis"].update(basis_change)
            equal(w.batch([command]), [{"error": error("stale_basis")}], "basis fields are exact prefix facts, not independent bounds")
        add("C03-basis-prefix-" + next(iter(basis_change)), forged, "P20c/C03")

    def generated(w: World) -> None:
        rng = random.Random(0xF4D001)
        facts, entry = seeded(w)
        for step in range(32):
            choice = rng.randrange(6)
            if choice == 0:
                command = w.request(statement=f"generated request {step}", idempotency_key=f"key{step % 4}")
            elif choice == 1:
                command = facts.lookup(entry)
            elif choice == 2:
                command = facts.check_answer(entry, status=rng.choice(["kernel_certificate", "compiled_evaluation", "failed"]),
                                             verdict=rng.choice(["accept", "reject"]))
            elif choice == 3:
                draft = facts.draft(revision=entry["revision"] + 1)
                command = facts.admit(draft)
                entry = draft.entry
            elif choice == 4:
                command = w.miss({"spec_id": f"absent{step % 3}"})
            else:
                command = {"type": "noop", "caller_id": FOUNDER}
            w.batch([command])
        w.validate_reads()
        selected = Image.from_export(w.session.send({"op": "export"})).validate()
        equal(selected["effects"], w.effect_records, "generated mixed domain history = submitted serial authority")
    add("C-generated-domain-history-seed-f4d001-n32", generated, "C01–C06/C09/C10/C21")

    def history_order(h: Harness) -> None:
        def run(w: World) -> None:
            facts, entry = seeded(w)
            for monotonic, wall in enumerate((100, 50, 75), 1):
                w.session.send({"op": "clock", "clock_ms": wall, "monotonic_ms": monotonic}).ok()
                w.clock = wall
                w.batch([facts.lookup(entry)])
            equal([p["payload"]["id"] for p in w.actual_answers], [id128(i) for i in (9, 2, 8)], "nonmonotone id facts retained")
            equal([p["payload"]["at_ms"] for p in w.actual_answers], [100, 50, 75], "wall clock may regress without reordering")
            w.validate_reads()
            pin = w.pin()
            first = w.page(pin, "answers", limit=2)
            equal(first["items"], w.actual_answers[:2], "answer order is committed ordinal, not id/time")
            last = w.session.send({"op": "page", "cursor": first["next_cursor"], "collection": "answers", "caller": FOUNDER,
                                   "filter": {}, "limit": 1, "byte_budget": 1048576}).ok()
            equal(last["items"], w.actual_answers[2:], "paged answer suffix retains commit order")
            w.session.send({"op": "release", "pin": pin}).ok()
        with_world(h, run, configuration=configure(ids=[{"bytes": id128(i)} for i in (9, 2, 8)]))
    out.append(Case("C-history-commit-order-not-random-id-or-wall-time", "T2", "P18/C11/V12", history_order))
    return out


def oracle_controls() -> None:
    fields = {"spec_id": "same", "artifact_sha256": "a" * 64, "statement_digest": "sd1:" + "b" * 64}
    empty = blob(b"")
    actor = {"caller_id": FOUNDER, "principal": "principal", "credential_id": "credential", "scope": empty, "policy": empty}
    def context(oracle: SerialOracle, route: str) -> dict[str, Any]:
        content = {"caller_id": FOUNDER, "route": route, "body_mode": "json", "captures": empty, "query": empty, "body": empty}
        ref = reference("request-content", content)
        oracle.objects[("request-content", ref["sha256"])] = content
        return {"actor": actor, "received_ms": 0, "content": ref}
    for mask in range(1, 8):
        keys = {key: value for i, (key, value) in enumerate(fields.items()) if mask & (1 << i)}
        oracle = SerialOracle(ids=configure()["entropy"]["ids"])
        miss = {"type": "lookup-miss", "context": context(oracle, "lookup"), "keys": keys,
                "basis": oracle.state.basis(), "expected_catalog_revision": 0}
        first = oracle.batch([miss])[0][0].row
        assert first is not None
        close = {"type": "row-update", "context": context(oracle, "decline"), "row": first["id"], "expected_revision": 1,
                 "action": "decline", "state": "declined", "reason": "closed"}
        oracle.batch([close])
        claim_context = context(oracle, "claim")
        for state in ("queued", "being_proved"):
            reopen = {"type": "row-update", "context": claim_context, "row": first["id"], "expected_revision": 2,
                      "action": "claim", "state": state}
            isolated = copy.deepcopy(oracle)
            positive = isolated.batch([reopen])[0][0]
            equal(positive.tag, "updated", "allow-all isolated reopen positive control")
            assert positive.row is not None
            equal((positive.row["origin"], positive.row["count"], positive.row["revision"], positive.row["seq"]),
                  (first["origin"], 1, 3, 3), "reopen has exactly one new immutable revision/change")
            check("reason" not in positive.row, "reopen clears the declined-only reason")
            competing = copy.deepcopy(oracle)
            competing.batch([{**miss, "basis": competing.state.basis()}])
            for allow in (True, False):
                negative = copy.deepcopy(competing)
                negative.allow = allow
                before, position = copy.deepcopy(negative.state), negative.position
                failure = negative.batch([reopen])[0][0]
                equal(failure.failure, error("invalid"), "latest-open guard precedes owner policy for every key tuple/open state")
                equal(negative.state, before, "second-open rejection preserves the serial state")
                equal(negative.position, position, "second-open rejection preserves the unused entropy suffix")
    resolution_controls()
    admission_controls()


def admission_controls() -> None:
    class Facts:
        def __init__(self) -> None:
            self.oracle = SerialOracle(ids=configure()["entropy"]["ids"])

        @property
        def state(self) -> Any:
            return self.oracle.state

        def stage_blob(self, data: bytes) -> dict[str, Any]:
            ref = blob(data)
            self.oracle.objects[("blob", ref["sha256"])] = data
            return ref

        def stage_record(self, kind: str, payload: dict[str, Any]) -> dict[str, Any]:
            ref = reference(kind, payload)
            self.oracle.objects[(kind, ref["sha256"])] = copy.deepcopy(payload)
            return ref

        def context(self, route: str, body: bytes) -> dict[str, Any]:
            empty = self.stage_blob(b"")
            content = self.stage_record("request-content", {"caller_id": FOUNDER, "route": route, "body_mode": "json",
                                                              "captures": empty, "query": empty, "body": self.stage_blob(body)})
            return {"actor": {"caller_id": FOUNDER, "principal": "principal", "credential_id": "credential", "scope": empty, "policy": empty},
                    "received_ms": 0, "content": content}

        def batch(self, commands: list[dict[str, Any]]) -> Any:
            return self.oracle.batch(commands)

    world = Facts()
    facts = Candidates(world)
    facts.provision()
    first = facts.draft()
    equal(world.batch([facts.admit(first)])[0][0].tag, "admitted", "valid independent admission-oracle base")
    request = {"type": "request", "context": world.context("request", canonical({"statement": "oracle optional row"})), "statement": "oracle optional row"}
    row = world.batch([request])[0][0].row
    assert row is not None
    different = facts.draft()
    different.entry["title"] = "different bytes for the retained tuple"
    different.record = world.stage_record("entry-revision", different.entry)
    variants = {"retained-identical": first, "retained-different": different, "absent-next": facts.draft(revision=2), "absent-gap": facts.draft(revision=3)}
    for tuple_kind, draft in variants.items():
        for cas_kind in ("matched", "entry-stale", "row-stale", "missing-row"):
            for allow in (False, True):
                command = facts.admit(draft, row={"id": id128(999) if cas_kind == "missing-row" else row["id"],
                                                  "expected_revision": 2 if cas_kind == "row-stale" else 1})
                command["expected_revision"] = 0 if cas_kind in {"entry-stale", "missing-row"} else 1
                expected = ("missing_row" if cas_kind == "missing-row" else "revision_conflict" if cas_kind != "matched" else
                            "duplicate" if tuple_kind.startswith("retained-") else "revision_conflict" if tuple_kind == "absent-gap" else
                            "owner_rejected" if not allow else None)
                trial = copy.deepcopy(world.oracle)
                trial.allow = allow
                before = copy.deepcopy(trial.state)
                position = trial.position
                result = trial.batch([command])[0][0]
                equal(result.failure, error(expected) if expected else None, "E-A35 missing/CAS → tuple duplicate → absent-derived-next → owner")
                equal(trial.position, position, "C06 guard/positive paths consume no generated ids")
                if expected:
                    equal(trial.state, before, "every E-A35 rejection leaves all authority/row/catalog/audit state unchanged")
                else:
                    equal(result.tag, "admitted", "exact absent next tuple positive control")
                    equal(trial.state.entries[(first.entry["id"], 1)], before.entries[(first.entry["id"], 1)], "later admission never rewrites retained tuple bytes")


def resolution_controls() -> None:
    oracle = SerialOracle(ids=configure()["entropy"]["ids"])
    empty = blob(b"")
    actor = {"caller_id": FOUNDER, "principal": "principal", "credential_id": "credential", "scope": empty, "policy": empty}
    def context(oracle: SerialOracle, route: str, statement: str | None = None) -> dict[str, Any]:
        content = {"caller_id": FOUNDER, "route": route, "body_mode": "json", "captures": empty, "query": empty,
                   "body": blob(canonical({"statement": statement} if statement is not None else {}))}
        ref = reference("request-content", content)
        oracle.objects[("request-content", ref["sha256"])] = content
        return {"actor": actor, "received_ms": 0, "content": ref}
    first = oracle.batch([{"type": "lookup-miss", "context": context(oracle, "lookup"), "keys": {"spec_id": "same"},
                           "basis": oracle.state.basis(), "expected_catalog_revision": 0}])[0][0].row
    assert first is not None
    row_id = first["id"]
    def update(oracle: SerialOracle, action: str, state: str, resolution: dict[str, Any] | None = None) -> dict[str, Any]:
        command = {"type": "row-update", "context": context(oracle, action, resolution["statement"] if resolution is not None else None),
                   "row": row_id, "expected_revision": oracle.state.rows[(FOUNDER, row_id)]["revision"], "action": action, "state": state}
        if resolution is not None:
            command["resolved"] = copy.deepcopy(resolution)
        if state == "declined":
            command["reason"] = "closed"
        return command
    resolution: dict[str, Any] = {"statement": "independent challenge\r\nλ"}
    command = update(oracle, "resolve", "queued", resolution)
    resolution["request"] = reference("request-record", oracle.audit(command, "resolve", 200, "row_updated"))
    command["resolved"] = copy.deepcopy(resolution)
    initial = oracle.batch([command])[0][0]
    equal(initial.tag, "updated", "first resolve positive control")
    for action, state in (("claim", "being_proved"), ("release", "queued"), ("decline", "declined")):
        ready = copy.deepcopy(oracle)
        if action == "release":
            ready.batch([update(ready, "claim", "being_proved")])
        positive = copy.deepcopy(ready)
        result = positive.batch([update(positive, action, state, resolution)])[0][0]
        equal(result.tag, "updated", "explicit identical resolution is retained on every later action")
        assert result.row is not None
        equal(result.row["resolved"], resolution, "both retained resolution fields are exact")
        omitted = copy.deepcopy(ready)
        omission = update(omitted, action, state)
        check("resolved" not in omission, "E-A33 positive control actually omits the field")
        omitted_result = omitted.batch([omission])[0][0]
        equal(omitted_result.tag, "updated", "omitting resolution on a later action succeeds")
        assert omitted_result.row is not None
        equal(omitted_result.row["resolved"], resolution, "omission retains the complete earlier resolution")
        for difference in ("statement", "request", "both"):
            negative = copy.deepcopy(ready)
            changed = copy.deepcopy(resolution)
            if difference in {"statement", "both"}:
                changed["statement"] += " changed"
            bad = update(negative, action, state, changed)
            if difference in {"request", "both"}:
                changed["request"] = reference("request-record", negative.audit(bad, action, 200, "row_updated"))
                bad["resolved"] = changed
            before, position = copy.deepcopy(negative.state), negative.position
            equal(negative.batch([bad])[0][0].failure, error("invalid"), "E-A33 changed complete resolution tuple is invalid")
            equal(negative.state, before, "resolution replacement preserves every serial fact")
            equal(negative.position, position, "resolution replacement consumes no id fact")
    for state in ("queued", "being_proved"):
        negative = copy.deepcopy(oracle)
        bad = update(negative, "resolve", state, resolution)
        before = copy.deepcopy(negative.state)
        result = negative.batch([bad])[0][0]
        equal(result.failure, error("invalid"), "E-A33 second resolve is invalid, including an otherwise-valid state change")
        equal(negative.state, before, "second resolve leaves all retained state unchanged")
