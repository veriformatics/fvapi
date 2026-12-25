"""E-A47: C07 entry membership is a serial-prestate guard, not a final-graph join."""

from __future__ import annotations

import copy
import random
from typing import Any

from TestsU4.candidates import Candidates, Draft
from TestsU4.cases_domains import rejected
from TestsU4.cases_resources import entropy_counts
from TestsU4.command_plan import batch_plan
from TestsU4.image import Image, Refusal
from TestsU4.issue_fixture import delivery, issue_image
from TestsU4.model import World, summary
from TestsU4.oracle import FOUNDER, canonical, codec_record, configure, decode_canonical, error, id128
from TestsU4.transport import Case, Failure, Harness, check, equal


def prepared(w: World, *, caller: str = FOUNDER) -> tuple[Candidates, Draft, dict[str, Any]]:
    facts = Candidates(w)
    facts.provision()
    w.batch([w.request(statement="retained original request", caller=caller)])
    draft = facts.draft("serial-entry")
    assert facts.profile_ref is not None
    receipt = delivery(w, w.actual_audits[-1]["record"], draft.entry, facts.profile_ref)
    payload = w.oracle.supplied(receipt)
    assert isinstance(payload, dict)
    equal(payload["request"], w.actual_audits[-1]["record"], "setup uses an already retained audit, never a future lookup audit")
    return facts, draft, {"type": "issue-reference", "caller_id": caller, "receipt": receipt}


def selected_receipts(w: World) -> list[dict[str, Any]]:
    image = Image.from_export(w.session.send({"op": "export"}))
    selected = image.validate()
    equal(selected["effects"], w.effect_records, "selected authority exactly replays every submitted serial effect")
    return [effect["receipt"] for effect in selected["effects"] if effect["command"] == "issue-reference"]


def batch_order(h: Harness, order: str) -> None:
    with h.session() as session:
        w = World(session)
        facts, draft, issue = prepared(w)
        before = summary(w.state)
        admission = facts.admit(draft)
        if order == "issue-admit":
            result = w.batch([issue, admission])
            equal(result[0], {"error": error("caller_reference")}, "later same-batch admission cannot satisfy an earlier issue")
            equal(result[1]["result"]["tag"], "admitted", "rejected issue leaves the later independent admission viable")
            equal(selected_receipts(w), [], "later admission never retroactively adds the rejected receipt")
            equal(w.state.operation, before["last_operation"] + 1, "only admission allocates an operation")
        elif order == "issue-issue-admit":
            result = w.batch([issue, issue, admission])
            equal(result[:2], [{"error": error("caller_reference")}] * 2, "identical rejected issues remain reference failures, never phantom duplicates")
            equal(selected_receipts(w), [], "repeated rejected receipt has no authority membership")
        elif order == "admit-issue":
            result = w.batch([admission, issue])
            equal([item["result"]["tag"] for item in result], ["admitted", "issued"], "earlier successful same-batch admit supplies the exact entry tuple")
            equal(selected_receipts(w), [issue["receipt"]], "one generation contains admission then issuance in serial order")
            rejected(w, issue, "duplicate")
        else:
            entropy = entropy_counts(w)
            rejected(w, issue, "caller_reference")
            equal(entropy_counts(w), entropy, "absent tuple is rejected without entropy")
            w.batch([admission])
            equal(selected_receipts(w), [], "a later committed batch also cannot issue retroactively")
            equal(w.batch([issue]), [{"result": {"tag": "issued", "receipt": issue["receipt"]}}], "a new issue now sees the committed entry")
        w.validate_reads()
        w.close()


def rejected_admission(h: Harness, defect: str) -> None:
    with h.session() as session:
        w = World(session)
        facts, draft, issue = prepared(w)
        admission = facts.admit(draft)
        expected = "revision_conflict"
        if defect == "CAS":
            admission["expected_revision"] = 1
        elif defect == "tuple":
            receipt = copy.deepcopy(w.oracle.supplied(draft.receipt))
            receipt["entry"]["id"] = "other-entry"
            admission["receipt"] = w.stage_record("admission-receipt", receipt)
            expected = "invalid"
        else:
            w.close()
            config = configure(allow=False, ids=[{"bytes": id128(99)}], instances=[{"bytes": id128(299999)}],
                               temporaries=[{"bytes": id128(400000 + i)} for i in range(1024)])
            session.send(config).ok()
            equal(session.send({"op": "open"}).ok(), summary(w.state), "entry remains absent after orderly reconfiguration")
            w.oracle.allow = False
            w.oracle.ids = copy.deepcopy(config["entropy"]["ids"])
            w.oracle.position = 0
            expected = "owner_rejected"
        before = summary(w.state)
        entropy = entropy_counts(w)
        result = w.batch([admission, issue])
        equal(result, [{"error": error(expected)}, {"error": error("caller_reference")}], "a failed/rejected earlier admit supplies no entry to the next issue")
        equal(summary(w.state), before, "both rejections leave every counter/generation unchanged")
        equal(entropy_counts(w), entropy, "neither rejected command issues an allocator primitive")
        equal(selected_receipts(w), [], "no failed admission or issue leaks a receipt/audit")
        successor = w.batch([w.request(statement="unrelated successor after issue failure")])[0]["result"]["row"]
        equal(successor["payload"]["id"], id128(99 if defect == "owner" else 2), "unrelated successor runs with the first unused semantic id")
        w.validate_reads()
        w.close()


def precedence(h: Harness, defect: str) -> None:
    with h.session() as session:
        w = World(session)
        _, draft, issue = prepared(w)
        if defect == "child":
            receipt = copy.deepcopy(w.oracle.supplied(issue["receipt"]))
            receipt["offered"] = [{"bytes": 3, "sha256": "f" * 64}]
            issue["receipt"] = w.stage_record("delivery-receipt", receipt)
        if defect in {"owner", "entropy"}:
            w.close()
            config = configure(allow=defect != "owner", ids=[{"error": "entropy_unavailable"}],
                               temporaries=[{"error": "entropy_unavailable"}], instances=[{"bytes": id128(299998)}])
            session.send(config).ok()
            equal(session.send({"op": "open"}).ok(), summary(w.state), "retained request survives; merely staged entry remains absent")
            w.oracle.allow = config["owner_policy"]["allow"]
            w.oracle.ids = copy.deepcopy(config["entropy"]["ids"])
            w.oracle.position = 0
        entropy = entropy_counts(w)
        rejected(w, issue, "caller_reference")
        equal(entropy_counts(w), entropy, "retained-entry guard precedes owner/candidate DFS/entropy and allocates nothing")
        pin = w.pin()
        session.send({"op": "read-object", "pin": pin, "reference": draft.record}).err("caller_reference")
        session.send({"op": "release", "pin": pin}).ok()
        if defect == "entropy":
            result = w.batch([w.request(statement="positive untouched failing ids source")])
            equal(result, [{"error": error("entropy_unavailable")}], "independent following allocator still reaches its configured source failure")
        equal(selected_receipts(w), [], "absent-entry issue has no hidden receipt effect")
        w.close()


def absent_revision(h: Harness) -> None:
    with h.session() as session:
        w = World(session)
        facts, first, _ = prepared(w)
        original_request = w.actual_audits[-1]["record"]
        w.batch([facts.admit(first)])
        next_draft = facts.draft("serial-entry", revision=2)
        assert facts.profile_ref is not None
        receipt = delivery(w, original_request, next_draft.entry, facts.profile_ref)
        issue = {"type": "issue-reference", "caller_id": FOUNDER, "receipt": receipt}
        rejected(w, issue, "caller_reference")
        result = w.batch([issue, facts.admit(next_draft)])
        equal(result[0], {"error": error("caller_reference")}, "retained revision1 does not satisfy an issue for staged revision2")
        equal(result[1]["result"]["entry"], {"id": "serial-entry", "revision": 2}, "later exact revision2 admission still succeeds")
        equal(selected_receipts(w), [], "same entry id never retroactively supplies a missing exact tuple")
        w.validate_reads()
        w.close()


def retained(h: Harness, shared: bool) -> None:
    with h.session() as session:
        w = World(session)
        facts, first, issue = prepared(w, caller="another-caller" if shared else FOUNDER)
        w.batch([facts.admit(first)])
        second = facts.draft("serial-entry", revision=2)
        w.batch([facts.admit(second)])
        result = w.batch([issue])
        equal(result, [{"result": {"tag": "issued", "receipt": issue["receipt"]}}],
              "retained older revision qualifies; entry provenance is not a caller ACL")
        equal(selected_receipts(w), [issue["receipt"]], "exact older tuple remains authoritative after a newer revision")
        w.validate_reads()
        w.close()


def loose(h: Harness) -> None:
    source, draft, issue = issue_image(loose=True)
    image = source.image
    check(image.path(draft.record) in image.files, "positive complete entry bytes physically exist as an unselected loose object")
    check(not image.validate()["projection"]["entries"], "source selected authority has no entry tuple")
    with h.session() as session:
        session.send(configure()).ok()
        image.import_into(session)
        equal(session.send({"op": "open"}).ok(), summary(source.state), "real startup adopts the retained request and ignores loose entry bytes")
        payload = source.oracle.supplied(issue["receipt"])
        equal(session.stage(canonical({"format": "fvapi.store.v1", "kind": "delivery-receipt", "version": 1, "requires": [], "payload": payload}),
                            "delivery-receipt"), issue["receipt"], "explicit receipt preparation does not retain the loose entry")
        before = session.send({"op": "observe"}).ok()
        actual = session.send({"op": "batch", "commands": [issue]}).ok()
        equal(actual, {"results": [{"error": error("caller_reference")}], "snapshot": summary(source.state), "effects": []}, "loose physical entry never satisfies C07 membership")
        after = session.send({"op": "observe"}).ok()
        equal([c for c in after["counts"] if c["call"] == "entropy"], [c for c in before["counts"] if c["call"] == "entropy"], "loose-entry rejection leaves all entropy counters unchanged")
        pin = id128(880001)
        session.send({"op": "pin", "pin": pin}).ok()
        session.send({"op": "read-object", "pin": pin, "reference": draft.record}).err("caller_reference")
        selected = Image.from_export(session.send({"op": "export"}))
        check(image.path(draft.record) not in selected.files, "default export excludes the loose entry despite knowing its address")
        all_bytes = Image.from_export(session.send({"op": "export", "include_unselected": True}))
        equal(all_bytes.files, image.files, "refusal/open neither repairs, selects, deletes nor rewrites a loose object")
        session.send({"op": "release", "pin": pin}).ok()
        session.send({"op": "close"}).ok()


def imported(h: Harness) -> None:
    for illegal in (False, True):
        source, _, _ = issue_image(illegal=illegal)
        image = source.image
        with h.session() as session:
            session.send(configure()).ok()
            image.import_into(session)
            before = session.send({"op": "observe"}).ok()
            reply = session.send({"op": "open"})
            if illegal:
                reply.err("corrupt", stage="graph")
                after = session.send({"op": "observe"}).ok()
                check(any(c["call"] == "read" and c["attempts"] > 0 for c in after["counts"]), "startup refusal is reached through real selected-object reads")
                mutating = {"mkdir", "create_file", "write", "publish_rename", "publish_link", "unlink_temp", "replace_current"}
                check(not any(e["kind"] == "call_before" and e["seq"] > before["sequence"] and e["call"] in mutating for e in after["events"]),
                      "invalid retained issue prefix is never repaired or published")
            else:
                equal(reply.ok(), summary(source.state), "paired admission-before-issue canonical history opens successfully")
                selected = Image.from_export(session.send({"op": "export"})).validate()
                equal(selected["effects"], source.effects, "positive imported history uses the exact independently constructed authority")
                session.send({"op": "close"}).ok()


def generated(h: Harness) -> None:
    rng = random.Random(0xA47001)
    with h.session() as session:
        w = World(session)
        facts = Candidates(w)
        facts.provision()
        w.batch([w.request(statement="retained generated request")])
        request = w.actual_audits[-1]["record"]
        assert facts.profile_ref is not None
        issued = []
        for step in range(16):
            draft = facts.draft(f"generated{step}")
            receipt = delivery(w, request, draft.entry, facts.profile_ref, at_ms=step)
            issue = {"type": "issue-reference", "caller_id": FOUNDER, "receipt": receipt}
            admission = facts.admit(draft)
            prior, later = rng.randrange(4), rng.randrange(4)
            commands: list[dict[str, Any]] = [issue] * prior
            tags = ["caller_reference"] * prior
            if rng.choice((False, True)):
                commands.extend([{**admission, "expected_revision": 1}, issue])
                tags.extend(["revision_conflict", "caller_reference"])
            commands.extend([admission] + [issue] * later)
            tags.extend(["admitted"] + (["issued"] + ["duplicate"] * (later - 1) if later else []))
            result = w.batch(commands)
            equal([item["result"]["tag"] if "result" in item else item["error"]["tag"] for item in result], tags,
                  "generated serial membership/duplicate decisions use only already successful effects")
            if later:
                issued.append(receipt)
        equal(selected_receipts(w), issued, "generated authority has exactly the receipts issued after their retained entry")
        equal((w.state.catalog, w.state.change, w.oracle.position), (16, 1, 1), "generated C07 guards/admissions consume no row/answer entropy")
        w.validate_reads()
        w.close()


def cases() -> list[Case]:
    out = [Case(f"A47-serial-{order}", "T2", "E-A47/C07/C21", lambda h, o=order: batch_order(h, o))
           for order in ("issue-admit", "issue-issue-admit", "admit-issue", "later-commit")]
    out.extend(Case(f"A47-failed-earlier-admit-{defect}", "T2", "E-A47/E-A16/E-A35/C07/C21", lambda h, d=defect: rejected_admission(h, d))
               for defect in ("CAS", "tuple", "owner"))
    out.extend(Case(f"A47-caller-reference-before-{defect}", "T2", "E-A47/C00d/C07", lambda h, d=defect: precedence(h, d))
               for defect in ("owner", "entropy", "child"))
    out.extend(Case(f"A47-retained-older-revision-{'shared-caller' if shared else 'same-caller'}", "T2", "E-A47/P17/C07/Q3", lambda h, s=shared: retained(h, s))
               for shared in (False, True))
    out.append(Case("A47-missing-exact-revision-despite-retained-id", "T2", "E-A47/P17/C07", absent_revision))
    out.append(Case("A47-loose-entry-physical-bytes-not-membership", "T4", "E-A47/P03b/C07/R3", loose))
    out.append(Case("A47-import-issue-before-admit-final-resolved-corrupt-graph", "T4", "E-A47/P17/ReplayAuthority/StartupExactFor", imported))
    out.append(Case("A47-generated-serial-entry-prefix-seed-a47001-n16", "T2", "E-A47/C07/C21", generated))
    return out


def oracle_controls() -> None:
    for entry_id in ("a", "serial-entry", "z.entry-2"):
        source, draft, issue = issue_image(loose=True, entry_id=entry_id)
        facts = Candidates(source)
        # This source object already owns the frozen descriptors, not newly generated identities.
        receipt = source.image.record(draft.receipt)
        facts.profile_ref, facts.challenge_ref = receipt["profile"], receipt["challenge"]
        admission = facts.admit(draft)
        for commands, tags in (([issue, admission], ["caller_reference", "admitted"]),
                               ([admission, issue], ["admitted", "issued"]),
                               ([issue, issue, admission], ["caller_reference", "caller_reference", "admitted"])):
            normal, _ = batch_plan(source.oracle, commands)
            equal([item["result"]["tag"] if "result" in item else item["error"]["tag"] for item in normal["results"]], tags,
                  "reference serial membership uses only successful prior effects")
        for illegal in (False, True):
            fixture, _, _ = issue_image(illegal=illegal, entry_id=entry_id)
            image = fixture.image
            for path, data in image.files.items():
                if path.startswith("records/"):
                    kind = decode_canonical(data)["kind"]
                    check("ok" in codec_record(data, kind), "every selected/orphan fixture record is locally canonical before historical validation")
            image.closure()
            try:
                selected = image.validate()
            except Refusal as exc:
                check(illegal, "only the deliberately earlier issue prefix is rejected")
                equal(exc.outcome, error("corrupt", stage="graph"), "reference historical refusal identity")
            else:
                check(not illegal, "final reference resolution cannot repair an earlier issue-before-admit prefix")
                equal(selected["effects"], fixture.effects, "paired legal fixture exact authority")
                equal(len(selected["projection"]["entries"]), 1, "final entry remains uniquely retained")
            check(len(image.files) < 1024, "import witness stays inside its real attachment bound")
    # Exact tuple, not same id/other revision or another entry with equal bytes.
    source, draft, issue = issue_image(loose=True)
    facts = Candidates(source)
    source_receipt = source.image.record(draft.receipt)
    facts.profile_ref, facts.challenge_ref = source_receipt["profile"], source_receipt["challenge"]
    source.commit([facts.admit(draft)])
    for entry in ({"id": draft.entry["id"], "revision": 2}, {"id": "other", "revision": 1}):
        payload = copy.deepcopy(source.oracle.supplied(issue["receipt"]))
        payload["entry"] = entry
        candidate = {**issue, "receipt": source.stage_record("delivery-receipt", payload)}
        oracle = copy.deepcopy(source.oracle)
        before = copy.deepcopy(oracle.state)
        result = oracle.batch([candidate])[0][0]
        equal(result.failure, error("caller_reference"), "reference compares exact retained tuple in an otherwise valid retained state")
        equal(oracle.state, before, "wrong-tuple rejection changes no semantic state")
    try:
        broken, _, _ = issue_image(illegal=True)
        broken.image.validate()
    except Refusal:
        pass
    else:
        raise Failure("planted issue-before-admit historical defect did not fire")
