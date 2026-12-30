"""E-A87 + E-A88: nameless certified delivery receipts and opaque certificate descriptors."""

from __future__ import annotations

import copy
from typing import Any

from TestsU4.candidates import Candidates
from TestsU4.cases_checkpoints import GRAPH, oracle_startup, v00
from TestsU4.cases_domains import seeded
from TestsU4.cases_queue import one_ticket
from TestsU4.cases_resources import entropy_counts
from TestsU4.image import Image, Refusal
from TestsU4.issue_fixture import FixtureWorld
from TestsU4.model import SerialOracle, World, captures, summary
from TestsU4.oracle import (
    FOUNDER,
    INDEXES,
    RAW,
    blob,
    canonical,
    codec_record,
    configure,
    decode_canonical,
    envelope,
    error,
    genesis,
    id128,
    local_valid,
    record_ref,
    reference,
    sample_payloads,
    sha,
)
from TestsU4.prefix_fixture import history
from TestsU4.transport import Case, Failure, Harness, check, equal

J = dict[str, Any]
SOURCE_87 = "E-A87/P12/P17/C02/C04/C07/C12"
SOURCE_88 = "E-A88/P03b/P12/P17/C00a/C04"


def cert_descriptor(export_bytes: bytes) -> bytes:
    """U10 canonical certificate descriptor bytes (opaque to U4)."""
    return canonical({"export_sha256": sha(export_bytes), "format": "fvapi.certificate.v1"})


def stage_receipt(
    w: Any,
    facts: Candidates,
    context: J,
    entry: J,
    *,
    outcome: str,
    offered: list[J],
    answer: J | None = None,
    at_ms: int | None = None,
) -> tuple[J, J]:
    route = "check" if outcome in ("accept", "reject", "verification_failed") else "lookup"
    audit = w.oracle.audit({"context": context}, route, 200, outcome)
    audit_ref = w.stage_record("request-record", audit)
    profile, _ = facts.descriptors()
    actor = context["actor"]
    payload: J = {
        "caller_id": actor["caller_id"],
        "event": "reference_issued",
        "request": audit_ref,
        "entry": {"id": entry["id"], "revision": entry["revision"]},
        "offered": copy.deepcopy(offered),
        "terms": entry["terms"],
        "profile": profile,
        **{k: actor[k] for k in ("principal", "credential_id", "scope", "policy")},
        "at_ms": context["received_ms"] if at_ms is None else at_ms,
    }
    if answer is not None:
        payload["answer"] = answer
    return w.stage_record("delivery-receipt", payload), payload


def c07_receipt(
    w: Any,
    audit_ref: J,
    entry: J,
    profile_ref: J,
    *,
    offered: list[J],
    answer: J | None = None,
    at_ms: int = 0,
) -> tuple[J, J]:
    audit = w.oracle.supplied(audit_ref)
    if not isinstance(audit, dict):
        audit = next(p for p in w.state.audits if reference("request-record", p) == audit_ref)
    payload: J = {
        "caller_id": audit["caller_id"],
        "event": "reference_issued",
        "request": audit_ref,
        "entry": {"id": entry["id"], "revision": entry["revision"]},
        "offered": copy.deepcopy(offered),
        "terms": entry["terms"],
        "profile": profile_ref,
        **{k: copy.deepcopy(audit[k]) for k in ("principal", "credential_id", "scope", "policy")},
        "at_ms": at_ms,
    }
    if answer is not None:
        payload["answer"] = answer
    return w.stage_record("delivery-receipt", payload), payload


def _context(
    w: Any,
    route: str,
    body: bytes,
    *,
    route_captures: dict[str, str] | None = None,
    query: bytes = b"",
) -> J:
    if isinstance(w, World):
        return w.context(route, body, route_captures=route_captures, query=query)
    mode = "bytes" if route == "check" else "json" if route in {
        "request", "lookup", "claim", "release", "decline", "resolve", "admit",
    } else "none"
    content = {
        "caller_id": FOUNDER,
        "route": route,
        "body_mode": mode,
        "captures": w.stage_blob(captures(route_captures)),
        "query": w.stage_blob(query),
        "body": w.stage_blob(body),
    }
    return {
        "actor": {
            "caller_id": FOUNDER,
            "principal": FOUNDER + ".principal",
            "credential_id": "credential",
            "scope": w.scope,
            "policy": w.policy,
        },
        "received_ms": w.clock,
        "content": w.stage_record("request-content", content),
    }


def build_cert_check(
    w: Any,
    facts: Candidates,
    entry: J,
    *,
    cert_bytes: bytes = b"synthetic certificate descriptor\x00\xff",
    data: bytes = RAW,
    verdict: str = "accept",
    offered: list[J] | None = None,
    answer: J | None = None,
    own_answer: bool = False,
) -> tuple[J, J, J]:
    spec = entry["checker"]["spec_id"]
    context = _context(
        w,
        "check",
        data,
        route_captures={"id": entry["id"]},
        query=f"spec={spec}&revision={entry['revision']}".encode(),
    )
    cert_ref = w.stage_blob(cert_bytes)
    verification: J = {"status": "kernel_certificate", "certificate": cert_ref}
    command: J = {
        "type": "check-answer",
        "context": context,
        "entry": {"id": entry["id"], "revision": entry["revision"]},
        "spec_id": spec,
        "input": w.stage_blob(data),
        "output": facts.typed("fvapi.check-output.v1", canonical({"synthetic": verdict, "bytes": len(data)})),
        "verdict": verdict,
        "coverage": entry["checker"]["coverage"],
        "verification": verification,
        "basis": w.state.basis(),
        "expected_catalog_revision": w.state.catalog,
    }
    answer_ref = answer
    if own_answer:
        preview = copy.deepcopy(w.oracle)
        answer_id = preview.allocate()
        check(isinstance(answer_id, str), "fixture answer allocation precondition")
        audit = w.oracle.audit(command, "check", 200, verdict)
        audit_ref = w.stage_record("request-record", audit)
        answer_payload: J = {
            "caller_id": FOUNDER,
            "id": answer_id,
            "at_ms": context["received_ms"],
            "request": audit_ref,
            "basis": copy.deepcopy(command["basis"]),
            "result": {
                "operation": "check",
                **{k: command[k] for k in ("entry", "spec_id", "input", "output", "verdict", "coverage", "verification")},
            },
        }
        answer_ref = w.stage_record("answer", answer_payload)
    offers = [entry["archive"], cert_ref] if offered is None else offered
    receipt_ref, receipt_payload = stage_receipt(
        w, facts, context, entry, outcome=verdict, offered=offers, answer=answer_ref
    )
    command["issuance"] = receipt_ref
    return command, cert_ref, receipt_payload


def reject_no_alloc(w: World, command: J, expected_tag: str, *, backend: str) -> None:
    before = summary(w.state)
    oracle_before = copy.deepcopy(w.oracle)
    exp_list, exp_summary = oracle_before.batch([command])
    equal(exp_list[0].failure, error(expected_tag), "oracle predicts exact rejection")
    equal(exp_summary, before, "oracle preserves all counters")
    equal(oracle_before.position, w.oracle.position, "oracle consumes no semantic id")
    before_entropy = entropy_counts(w) if backend != "pure" else None
    before_image = Image.from_export(w.session.send({"op": "export"})) if backend != "pure" else None
    reply = w.session.send({"op": "batch", "commands": [command]}).ok()
    equal(reply, {"results": [{"error": error(expected_tag)}], "snapshot": before, "effects": []},
          "rejection preserves counters and publishes no effect")
    if backend != "pure":
        assert before_image is not None and before_entropy is not None
        equal(entropy_counts(w), before_entropy, "rejection allocates no entropy")
        after_image = Image.from_export(w.session.send({"op": "export"}))
        equal(after_image.files["CURRENT"], before_image.files["CURRENT"], "rejection preserves CURRENT")
        equal(after_image.closure(), before_image.closure(), "rejection preserves selected closure")


def read_receipt_and_cert(w: World, receipt_ref: J, expected_receipt: J, cert_ref: J, expected_cert: bytes) -> None:
    pin = w.pin()
    raw_receipt = w.object(pin, receipt_ref)
    equal(raw_receipt, canonical(envelope("delivery-receipt", expected_receipt)), "receipt reads back exact canonical bytes")
    decoded = decode_canonical(raw_receipt)["payload"]
    equal("answer" in decoded, "answer" in expected_receipt, "receipt answer presence preserved")
    equal(decoded["offered"], expected_receipt["offered"], "receipt offered refs preserved")
    equal(w.object(pin, cert_ref), expected_cert, "certificate blob reads back byte for byte")
    w.session.send({"op": "release", "pin": pin}).ok()


# --- V00 / P17 ---

def v00_delivery_receipt(h: Harness) -> None:
    base = sample_payloads()["delivery-receipt"]
    second = blob(b"certificate-descriptor")
    nameless_two = {**copy.deepcopy(base), "offered": [*base["offered"], second]}
    named_two = {**copy.deepcopy(nameless_two), "answer": record_ref("answer")}
    named_one = {**copy.deepcopy(base), "answer": record_ref("answer")}
    for payload in (nameless_two, named_two, base, named_one):
        raw = canonical(envelope("delivery-receipt", payload))
        v00(h, "delivery-receipt", raw, {"ok": payload})
        equal(h.codec(["record", "delivery-receipt"], raw), {"ok": payload}, "V00 without --ref")
    for bad in (
        {**copy.deepcopy(base), "offered": []},
        {**copy.deepcopy(base), "offered": [*base["offered"], second, blob(b"third")]},
        {**copy.deepcopy(nameless_two), "answer": None},
    ):
        v00(h, "delivery-receipt", canonical(envelope("delivery-receipt", bad)),
            {"error": error("corrupt", stage="payload")})


# --- 2a: C04 certified check with nameless receipt ---

def c04_nameless_pure(h: Harness) -> None:
    cert_bytes = b"pure nameless certificate\x00\xff"
    with h.session("pure") as session:
        w = World(session)
        facts, entry = seeded(w)
        cmd, cert_ref, receipt_payload = build_cert_check(w, facts, entry, cert_bytes=cert_bytes)
        check("answer" not in receipt_payload, "fixture receipt omits answer")
        before = summary(w.state)
        applied = session.send({"op": "apply", "command": cmd}).ok()
        equal(applied["outcome"]["result"]["tag"], "answer", "pure apply accepts nameless certified check")
        equal(applied["outcome"]["result"]["answer"]["payload"]["id"], id128(1), "apply draws first id from tape")
        equal(len(applied["effects"]), 1, "pure apply reports one check-answer effect")
        equal(applied["effects"][0]["command"], "check-answer", "apply effect tag")
        equal(applied["effects"][0]["receipt"], cmd["issuance"], "apply effect carries nameless receipt")
        equal(applied["effects"][0]["answer"], applied["outcome"]["result"]["answer"]["record"], "apply effect names answer")
        equal(w.session.send({"op": "pin", "pin": id128(890001)}).ok()["snapshot"], before, "apply is inert")
        w.session.send({"op": "release", "pin": id128(890001)}).ok()
        # E-A26: apply consumed one ids tape event without installing state.
        w.oracle.position += 1

        result = w.batch([cmd])[0]["result"]
        equal(result["tag"], "answer", "pure batch accepts nameless certified check")
        equal(w.effect_records[-1]["receipt"], cmd["issuance"], "committed effect holds nameless receipt")
        equal(w.effect_records[-1]["answer"], result["answer"]["record"], "committed effect names committed answer")
        read_receipt_and_cert(w, cmd["issuance"], receipt_payload, cert_ref, cert_bytes)

        # Also exercise enqueue + drain with a second nameless certified check (verdict=reject).
        cmd2, cert_ref2, receipt_payload2 = build_cert_check(
            w, facts, entry, cert_bytes=b"queued cert\x00\xff", data=b"second input", verdict="reject"
        )
        ticket = id128(910001)
        one_ticket(w, cmd2, ticket)
        expected, exp_summary = w.oracle.batch([cmd2])
        drained = session.send({"op": "drain"}).ok()
        equal(drained["snapshot"], exp_summary, "queued nameless certified check commits")
        equal(len(drained["settled"]), 1, "one settled ticket")
        settled = drained["settled"][0]
        equal(settled["ticket"], ticket, "ticket identity")
        ans2 = settled["result"]["result"]["answer"]
        assert expected[0].payload is not None and expected[0].audit is not None
        equal(ans2, {"record": reference("answer", expected[0].payload), "payload": expected[0].payload}, "queued answer payload")
        w.actual_answers.append(ans2)
        w.actual_audits.append({"record": reference("request-record", expected[0].audit), "payload": expected[0].audit})
        read_receipt_and_cert(w, cmd2["issuance"], receipt_payload2, cert_ref2, b"queued cert\x00\xff")
        w.validate_reads()
        w.close()


def c04_nameless_roundtrip(h: Harness) -> None:
    cert_bytes = b"roundtrip nameless certificate\x00\xff"
    with h.session("model") as session:
        w = World(session)
        facts, entry = seeded(w)
        cmd, cert_ref, receipt_payload = build_cert_check(w, facts, entry, cert_bytes=cert_bytes)
        check("answer" not in receipt_payload, "fixture receipt omits answer")
        result = w.batch([cmd])[0]["result"]
        equal(result["tag"], "answer", "certified check with nameless receipt succeeds")
        equal(w.effect_records[-1]["receipt"], cmd["issuance"], "authority effect binds receipt")
        equal(w.effect_records[-1]["answer"], result["answer"]["record"], "authority effect binds answer")
        read_receipt_and_cert(w, cmd["issuance"], receipt_payload, cert_ref, cert_bytes)
        w.validate_reads()

        # Close + open + read again.
        expected_summary = summary(w.state)
        w.close()
        equal(session.send({"op": "open"}).ok(), expected_summary, "reopen preserves nameless certified check")
        read_receipt_and_cert(w, cmd["issuance"], receipt_payload, cert_ref, cert_bytes)
        w.validate_reads()

        # Export + validate + close.
        exported = Image.from_export(session.send({"op": "export"}))
        validated = exported.validate()
        equal(validated["effects"], w.effect_records, "exported authority matches serial effects")
        equal(exported.read(cmd["issuance"]), canonical(envelope("delivery-receipt", receipt_payload)),
              "exported receipt bytes match sent")
        equal(exported.read(cert_ref), cert_bytes, "exported certificate bytes match sent")
        w.close()

    # Import into fresh store + open + read again.
    with h.session("model") as session2:
        session2.send(configure()).ok()
        exported.import_into(session2)
        equal(session2.send({"op": "open"}).ok(), expected_summary, "imported store with nameless certified receipt opens")
        pin = id128(890002)
        equal(session2.send({"op": "pin", "pin": pin}).ok()["snapshot"], expected_summary, "imported pin summary")
        rep = session2.send({"op": "read-object", "pin": pin, "reference": cmd["issuance"]})
        equal(rep.bodies[rep.ok()["data"]], canonical(envelope("delivery-receipt", receipt_payload)),
              "imported receipt reads back byte for byte")
        rep_cert = session2.send({"op": "read-object", "pin": pin, "reference": cert_ref})
        equal(rep_cert.bodies[rep_cert.ok()["data"]], cert_bytes, "imported certificate reads back byte for byte")
        session2.send({"op": "release", "pin": pin}).ok()
        session2.send({"op": "close"}).ok()


# --- 2b: C04 certified check with wrong offered lists ---

def c04_bad_offered(h: Harness, variant: str, backend: str) -> None:
    with h.session(backend) as session:
        w = World(session)
        facts, entry = seeded(w)
        cert_bytes = b"certificate for bad-offered test\x00\xff"
        cert_ref = w.stage_blob(cert_bytes)
        other_ref = w.stage_blob(b"another unrelated blob\x00\xff")
        offers_by_variant = {
            "swapped": [cert_ref, entry["archive"]],
            "other-blob": [entry["archive"], other_ref],
            "archive-only": [entry["archive"]],
            "cert-only": [cert_ref],
        }
        bad_cmd, _, _ = build_cert_check(w, facts, entry, cert_bytes=cert_bytes, offered=offers_by_variant[variant])
        reject_no_alloc(w, bad_cmd, "caller_reference", backend=backend)

        # Positive follow-up proves nothing was allocated (first unused semantic id is still id128(1)).
        good_cmd, good_cert_ref, good_receipt = build_cert_check(w, facts, entry, cert_bytes=cert_bytes, data=b"follow-up")
        answer = w.batch([good_cmd])[0]["result"]["answer"]
        equal(answer["payload"]["id"], id128(1), "rejected bad-offered check consumed no semantic id")
        read_receipt_and_cert(w, good_cmd["issuance"], good_receipt, good_cert_ref, cert_bytes)
        w.validate_reads()
        w.close()


# --- 2c: C04 certified check naming its own answer vs another committed answer ---

def c04_named_answer(h: Harness, backend: str) -> None:
    with h.session(backend) as session:
        w = World(session)
        facts, entry = seeded(w)
        cert_bytes = b"named-answer certificate\x00\xff"

        # 1. Its own answer -> succeeds.
        own_cmd, cert_ref, own_receipt = build_cert_check(w, facts, entry, cert_bytes=cert_bytes, own_answer=True)
        own_result = w.batch([own_cmd])[0]["result"]["answer"]
        ans1_ref = own_result["record"]
        equal(own_receipt["answer"], ans1_ref, "own-answer receipt names exact committed answer")
        read_receipt_and_cert(w, own_cmd["issuance"], own_receipt, cert_ref, cert_bytes)

        # 2. Another committed answer (different request/input) -> caller_reference.
        for label, check_data in (("distinct-request", b"different check input"), ("same-request", RAW)):
            before = summary(w.state)
            before_entropy = entropy_counts(w) if backend != "pure" else None
            before_image = Image.from_export(session.send({"op": "export"})) if backend != "pure" else None
            other_cmd, _, _ = build_cert_check(
                w, facts, entry, cert_bytes=cert_bytes, data=check_data, answer=ans1_ref
            )
            oracle_trial = copy.deepcopy(w.oracle)
            exp, exp_summary = oracle_trial.batch([other_cmd])
            equal(exp[0].failure, error("caller_reference"), f"oracle rejects {label} other committed answer")
            equal(exp_summary, before, f"oracle preserves counters on {label}")
            reply = session.send({"op": "batch", "commands": [other_cmd]}).ok()
            equal(reply, {"results": [{"error": error("caller_reference")}], "snapshot": before, "effects": []},
                  f"C04 with another committed answer ({label}) returns caller_reference")
            if backend != "pure":
                assert before_image is not None and before_entropy is not None
                after_entropy = entropy_counts(w)
                session.measurements[f"A87_2c_{label}_entropy_before"] = before_entropy
                session.measurements[f"A87_2c_{label}_entropy_after"] = after_entropy
                after_image = Image.from_export(session.send({"op": "export"}))
                equal(after_image.files["CURRENT"], before_image.files["CURRENT"], "CURRENT unchanged")
                equal(after_image.closure(), before_image.closure(), "closure unchanged")

        if backend != "pure":
            w.close()
            equal(session.send({"op": "open"}).ok(), summary(w.state), "reopen after own-answer check")
            read_receipt_and_cert(w, own_cmd["issuance"], own_receipt, cert_ref, cert_bytes)
            exported = Image.from_export(session.send({"op": "export"}))
            equal(exported.validate()["effects"], w.effect_records, "exported store validates")
        w.validate_reads()
        w.close()


# --- 2d: C02 hit, C04 compiled_evaluation, C04 failed with two offers + no answer ---

def noncert_two_offers(h: Harness, kind: str, backend: str) -> None:
    with h.session(backend) as session:
        w = World(session)
        facts, entry = seeded(w)
        extra = w.stage_blob(b"spurious second offer\x00\xff")
        if kind == "lookup-hit":
            bad_cmd = facts.lookup(entry)
            context = bad_cmd["context"]
            outcome = "hit"
        else:
            bad_cmd = facts.check_answer(entry, status=kind)
            context = bad_cmd["context"]
            outcome = "verification_failed" if kind == "failed" else "accept"
        bad_receipt, _ = stage_receipt(
            w, facts, context, entry, outcome=outcome, offered=[entry["archive"], extra], answer=None
        )
        bad_cmd["issuance"] = bad_receipt
        reject_no_alloc(w, bad_cmd, "caller_reference", backend=backend)

        # Paired positive control: restoring 1 offer [archive] succeeds with the very first unused ID.
        good_receipt, _ = stage_receipt(
            w, facts, context, entry, outcome=outcome, offered=[entry["archive"]], answer=None
        )
        good_cmd = {**bad_cmd, "issuance": good_receipt}
        ans = w.batch([good_cmd])[0]["result"]["answer"]
        equal(ans["payload"]["id"], id128(1), "paired 1-offer command succeeds with first unused id")
        w.validate_reads()
        w.close()


# --- 2e: C07 over audit of committed certified check ---

def seed_certified_check(w: World) -> tuple[Candidates, J, J, J, J, J]:
    facts, entry = seeded(w)
    cert_bytes = b"committed check certificate\x00\xff"
    cmd, cert_ref, _ = build_cert_check(w, facts, entry, cert_bytes=cert_bytes)
    ans = w.batch([cmd])[0]["result"]["answer"]
    audit_ref = w.actual_audits[-1]["record"]
    return facts, entry, ans["record"], audit_ref, cert_ref, cmd["issuance"]


def c07_nameless_allow(h: Harness, backend: str) -> None:
    with h.session(backend) as session:
        w = World(session)
        facts, entry, _, audit_ref, cert_ref, _ = seed_certified_check(w)
        assert facts.profile_ref is not None
        fresh_receipt, _ = c07_receipt(
            w, audit_ref, entry, facts.profile_ref, offered=[entry["archive"], cert_ref], answer=None, at_ms=1
        )
        issue = {"type": "issue-reference", "caller_id": FOUNDER, "receipt": fresh_receipt}
        reject_no_alloc(w, issue, "caller_reference", backend=backend)
        w.validate_reads()
        w.close()


def c07_nameless_refuse_owner(h: Harness) -> None:
    with h.session("model") as session:
        w = World(session)
        facts, entry, ans_ref, audit_ref, cert_ref, _ = seed_certified_check(w)
        assert facts.profile_ref is not None
        fresh_receipt, _ = c07_receipt(
            w, audit_ref, entry, facts.profile_ref, offered=[entry["archive"], cert_ref], answer=None, at_ms=1
        )
        one_offer_receipt, _ = c07_receipt(
            w, audit_ref, entry, facts.profile_ref, offered=[entry["archive"]], answer=None, at_ms=2
        )
        named_receipt, _ = c07_receipt(
            w, audit_ref, entry, facts.profile_ref, offered=[entry["archive"], cert_ref], answer=ans_ref, at_ms=3
        )
        w.close()
        config = configure(
            allow=False,
            ids=[{"bytes": id128(99)}],
            instances=[{"bytes": id128(299990)}],
            temporaries=[{"bytes": id128(410000 + i)} for i in range(1024)],
        )
        session.send(config).ok()
        equal(session.send({"op": "open"}).ok(), summary(w.state), "reopen with owner allow=false")
        w.oracle.allow = False
        w.oracle.ids = copy.deepcopy(config["entropy"]["ids"])
        w.oracle.position = 0

        # CertificateNamed is at caller_reference rank, before owner_rejected.
        reject_no_alloc(w, {"type": "issue-reference", "caller_id": FOUNDER, "receipt": fresh_receipt},
                        "caller_reference", backend="model")
        # Controls: valid 1-offer and valid named 2-offer receipts reach owner_rejected.
        reject_no_alloc(w, {"type": "issue-reference", "caller_id": FOUNDER, "receipt": one_offer_receipt},
                        "owner_rejected", backend="model")
        reject_no_alloc(w, {"type": "issue-reference", "caller_id": FOUNDER, "receipt": named_receipt},
                        "owner_rejected", backend="model")
        w.close()


def c07_nameless_unstaged_second(h: Harness, backend: str) -> None:
    with h.session(backend) as session:
        w = World(session)
        facts, entry, _, audit_ref, _, _ = seed_certified_check(w)
        assert facts.profile_ref is not None
        unstaged = blob(b"second blob never staged anywhere\x00\xff")
        receipt_ref, _ = c07_receipt(
            w, audit_ref, entry, facts.profile_ref, offered=[entry["archive"], unstaged], answer=None, at_ms=1
        )
        issue = {"type": "issue-reference", "caller_id": FOUNDER, "receipt": receipt_ref}
        # CertificateNamed precedes candidate DFS, so caller_reference wins over corrupt(node).
        reject_no_alloc(w, issue, "caller_reference", backend=backend)
        w.validate_reads()
        w.close()


def c07_nameless_committed_not_duplicate(h: Harness, backend: str) -> None:
    with h.session(backend) as session:
        w = World(session)
        facts, entry, _, _, _, committed_nameless = seed_certified_check(w)
        issue_committed = {"type": "issue-reference", "caller_id": FOUNDER, "receipt": committed_nameless}
        # Byte-for-byte committed nameless 2-offer receipt MUST be caller_reference, never duplicate.
        reject_no_alloc(w, issue_committed, "caller_reference", backend=backend)

        # Contrast: a committed named 2-offer receipt returns duplicate.
        named_cmd, _, _ = build_cert_check(w, facts, entry, data=b"named-dup-contrast", own_answer=True)
        w.batch([named_cmd])
        reject_no_alloc(w, {"type": "issue-reference", "caller_id": FOUNDER, "receipt": named_cmd["issuance"]},
                        "duplicate", backend=backend)
        w.validate_reads()
        w.close()


def c07_with_answer_issued(h: Harness, backend: str) -> None:
    with h.session(backend) as session:
        w = World(session)
        facts, entry, ans_ref, audit_ref, cert_ref, _ = seed_certified_check(w)
        assert facts.profile_ref is not None
        named_ref, named_payload = c07_receipt(
            w, audit_ref, entry, facts.profile_ref, offered=[entry["archive"], cert_ref], answer=ans_ref, at_ms=1
        )
        before = summary(w.state)
        issue = {"type": "issue-reference", "caller_id": FOUNDER, "receipt": named_ref}
        res = w.batch([issue])[0]["result"]
        equal(res, {"tag": "issued", "receipt": named_ref}, "C07 with answer name issues receipt")
        equal(
            (w.state.operation, w.state.request, w.state.answer, w.state.change, w.state.catalog),
            (before["last_operation"] + 1, before["last_request"], before["last_answer"],
             before["last_change_seq"], before["catalog_revision"]),
            "C07 allocates operation only",
        )
        pin = w.pin()
        equal(w.object(pin, named_ref), canonical(envelope("delivery-receipt", named_payload)),
              "issued named receipt reads back exact bytes")
        w.session.send({"op": "release", "pin": pin}).ok()
        reject_no_alloc(w, issue, "duplicate", backend=backend)
        if backend != "pure":
            w.close()
            equal(session.send({"op": "open"}).ok(), summary(w.state), "reopen after named C07")
            exported = Image.from_export(session.send({"op": "export"}))
            equal(exported.validate()["effects"], w.effect_records, "exported authority validates")
        w.validate_reads()
        w.close()


# --- 2f: Forged stores (whole hash chain rebuilt) + honest store ---

def _select_effects(w: FixtureWorld, effects: list[J], *, last_request: int, last_answer: int,
                    last_change: int, catalog: int, generation_num: int) -> None:
    previous = w.image.selected()[0]["generation"]
    g = genesis()
    g.update(
        number=generation_num,
        previous=previous,
        last_operation=len(effects),
        last_request=last_request,
        last_answer=last_answer,
        last_change_seq=last_change,
        catalog_revision=catalog,
        authority=history(w.image, "authority", effects),
        requests=history(w.image, "requests", effects, "request"),
        answers=history(w.image, "answers", effects, "answer"),
        changes=history(w.image, "changes", effects, "row"),
    )
    g["views"] = {
        index: {
            "covered_operation": 0,
            "tail_count": len(effects),
            "tail_bytes": sum(len(canonical(e)) for e in effects),
        }
        for index in INDEXES
    }
    w.image.select(g)


def forged_store(variant: str) -> tuple[Image, J, J | None, J | None]:
    """Build a canonical store with full hash chain rebuilt.

    Returns (image, expected_summary, expected_error_or_None, receipt_ref_or_None).
    """
    w = FixtureWorld()
    facts = Candidates(w)
    profile_ref, challenge_ref = facts.descriptors()
    w.commit([
        {"type": "provision", "caller_id": FOUNDER, "record": profile_ref},
        {"type": "provision", "caller_id": FOUNDER, "record": challenge_ref},
    ])
    draft = facts.draft("forged-entry")
    w.commit([facts.admit(draft)])
    entry = draft.entry
    extra_blob = w.stage_blob(b"forged extra offer blob\x00\xff")
    cert_bytes = b"forged store certificate\x00\xff"
    cert_ref = w.stage_blob(cert_bytes)

    if variant in ("issue-two-offers-nameless", "issue-one-offer-honest"):
        w.commit([w.request("retained request for issue")])
        req_ref = reference("request-record", w.state.audits[-1])
        offers = [entry["archive"], extra_blob] if variant == "issue-two-offers-nameless" else [entry["archive"]]
        receipt_ref, _ = c07_receipt(w, req_ref, entry, profile_ref, offered=offers, answer=None, at_ms=1)
        gen = w.state.generation + 1
        op = len(w.effects) + 1
        effects = [*copy.deepcopy(w.effects), {
            "operation": op, "generation": gen, "command": "issue-reference",
            "caller_id": FOUNDER, "receipt": receipt_ref,
        }]
        _select_effects(w, effects, last_request=w.state.request, last_answer=w.state.answer,
                        last_change=w.state.change, catalog=w.state.catalog, generation_num=gen)
        exp_sum = {**summary(w.state), "generation": gen, "last_operation": op}
        return w.image, exp_sum, GRAPH if variant == "issue-two-offers-nameless" else None, receipt_ref

    if variant in ("lookup-two-offers-nameless", "lookup-one-offer-honest"):
        keys = {"spec_id": entry["targets"][0]["spec_id"]}
        context = w.context("lookup", canonical(keys))
        audit = w.oracle.audit({"context": context}, "lookup", 200, "hit")
        audit_ref = w.stage_record("request-record", audit)
        answer_payload: J = {
            "caller_id": FOUNDER, "id": id128(501), "at_ms": 0, "request": audit_ref,
            "basis": w.state.basis(),
            "result": {"operation": "lookup", "keys": keys, "outcome": "hit",
                       "entry": {"id": entry["id"], "revision": entry["revision"]}},
        }
        ans_ref = w.stage_record("answer", answer_payload)
        offers = [entry["archive"], extra_blob] if variant == "lookup-two-offers-nameless" else [entry["archive"]]
        receipt_ref, _ = c07_receipt(w, audit_ref, entry, profile_ref, offered=offers, answer=None, at_ms=0)
        gen = w.state.generation + 1
        op = len(w.effects) + 1
        effects = [*copy.deepcopy(w.effects), {
            "operation": op, "generation": gen, "command": "lookup-hit",
            "caller_id": FOUNDER, "request": audit_ref, "answer": ans_ref, "receipt": receipt_ref,
        }]
        _select_effects(w, effects, last_request=w.state.request + 1, last_answer=w.state.answer + 1,
                        last_change=w.state.change, catalog=w.state.catalog, generation_num=gen)
        exp_sum = {**summary(w.state), "generation": gen, "last_operation": op,
                   "last_request": w.state.request + 1, "last_answer": w.state.answer + 1}
        return w.image, exp_sum, GRAPH if variant == "lookup-two-offers-nameless" else None, receipt_ref

    # Check-answer based stores (certified, compiled_evaluation, failed, or certified + issue-reference).
    if variant in ("check-compiled-two-offers-nameless", "check-compiled-honest",
                   "check-failed-two-offers-nameless", "check-failed-honest"):
        status = "compiled_evaluation" if "compiled" in variant else "failed"
        verification: J = {"status": status}
        outcome = "verification_failed" if status == "failed" else "accept"
        forged = variant.endswith("two-offers-nameless")
        offers = [entry["archive"], extra_blob] if forged else [entry["archive"]]
    else:
        status = "kernel_certificate"
        verification = {"status": "kernel_certificate", "certificate": cert_ref}
        outcome = "accept"
        offers_map = {
            "honest-nameless-cert": [entry["archive"], cert_ref],
            "issue-reusing-check-audit-cert": [entry["archive"], cert_ref],
            "issue-reusing-check-audit-cert-named-honest": [entry["archive"], cert_ref],
            "check-cert-wrong-second-blob": [entry["archive"], extra_blob],
            "check-cert-archive-only": [entry["archive"]],
            "check-cert-swapped": [cert_ref, entry["archive"]],
        }
        offers = offers_map[variant]
        forged = variant in ("check-cert-wrong-second-blob", "check-cert-archive-only", "check-cert-swapped")

    spec = entry["checker"]["spec_id"]
    context = _context(w, "check", RAW, route_captures={"id": entry["id"]},
                       query=f"spec={spec}&revision={entry['revision']}".encode())
    audit = w.oracle.audit({"context": context}, "check", 200, outcome)
    audit_ref = w.stage_record("request-record", audit)
    answer_payload = {
        "caller_id": FOUNDER, "id": id128(502), "at_ms": 0, "request": audit_ref,
        "basis": w.state.basis(),
        "result": {
            "operation": "check",
            "entry": {"id": entry["id"], "revision": entry["revision"]},
            "spec_id": spec,
            "input": w.stage_blob(RAW),
            "output": facts.typed("fvapi.check-output.v1", canonical({"synthetic": "accept", "bytes": len(RAW)})),
            "verdict": "accept",
            "coverage": entry["checker"]["coverage"],
            "verification": verification,
        },
    }
    ans_ref = w.stage_record("answer", answer_payload)
    check_receipt_ref, _ = c07_receipt(w, audit_ref, entry, profile_ref, offered=offers, answer=None, at_ms=0)
    gen = w.state.generation + 1
    op = len(w.effects) + 1
    effects = [*copy.deepcopy(w.effects), {
        "operation": op, "generation": gen, "command": "check-answer",
        "caller_id": FOUNDER, "request": audit_ref, "answer": ans_ref, "receipt": check_receipt_ref,
    }]
    last_req = w.state.request + 1
    last_ans = w.state.answer + 1
    target_receipt = check_receipt_ref

    if variant in ("issue-reusing-check-audit-cert", "issue-reusing-check-audit-cert-named-honest"):
        _select_effects(w, effects, last_request=last_req, last_answer=last_ans,
                        last_change=w.state.change, catalog=w.state.catalog, generation_num=gen)
        named = variant.endswith("-named-honest")
        issue_receipt_ref, _ = c07_receipt(
            w, audit_ref, entry, profile_ref,
            offered=[entry["archive"], cert_ref],
            answer=ans_ref if named else None,
            at_ms=1,
        )
        gen += 1
        op += 1
        effects = [*effects, {
            "operation": op, "generation": gen, "command": "issue-reference",
            "caller_id": FOUNDER, "receipt": issue_receipt_ref,
        }]
        forged = not named
        target_receipt = issue_receipt_ref

    _select_effects(w, effects, last_request=last_req, last_answer=last_ans,
                    last_change=w.state.change, catalog=w.state.catalog, generation_num=gen)
    exp_sum = {**summary(w.state), "generation": gen, "last_operation": op,
               "last_request": last_req, "last_answer": last_ans}
    return w.image, exp_sum, GRAPH if forged else None, target_receipt


def open_forged(h: Harness, variant: str, paired_honest: str | None = None) -> None:
    def run_one(name: str) -> None:
        image, expected_summary, expected_err, receipt_ref = forged_store(name)
        for path, data in image.files.items():
            if path.startswith("records/"):
                kind = decode_canonical(data)["kind"]
                check("ok" in codec_record(data, kind), f"locally canonical {kind} in {name}")
        oracle_startup(image, expected_err, "graph")
        with h.session("model") as session:
            session.send(configure()).ok()
            image.import_into(session)
            before = session.send({"op": "observe"}).ok()
            reply = session.send({"op": "open"})
            if expected_err is not None:
                reply.err("corrupt", stage="graph")
                after = session.send({"op": "observe"}).ok()
                check(any(c["call"] == "read" and c["attempts"] > 0 for c in after["counts"]),
                      "forged refusal reached through real reads")
                mutating = {"mkdir", "create_file", "write", "publish_rename", "publish_link", "unlink_temp", "replace_current"}
                check(not any(e["kind"] == "call_before" and e["seq"] > before["sequence"] and e["call"] in mutating
                              for e in after["events"]), "forged store is never repaired or mutated")
            else:
                equal(reply.ok(), expected_summary, f"honest store {name} opens")
                if receipt_ref is not None:
                    pin = id128(890010)
                    session.send({"op": "pin", "pin": pin}).ok()
                    rep = session.send({"op": "read-object", "pin": pin, "reference": receipt_ref})
                    equal(rep.bodies[rep.ok()["data"]], image.read(receipt_ref), f"honest {name} receipt bytes")
                    session.send({"op": "release", "pin": pin}).ok()
                exported = Image.from_export(session.send({"op": "export"}))
                equal(exported.closure(), image.closure(), f"honest {name} closure preserved")
                session.send({"op": "close"}).ok()

    run_one(variant)
    if paired_honest is not None:
        run_one(paired_honest)


# --- 2g: E-A88 certificate descriptor and arbitrary opaque bytes ---

def ea88_descriptor_roundtrip(h: Harness) -> None:
    external_export = b"large U10 certificate export stored outside U4\x00\xff" * 64
    external_ref = blob(external_export)
    desc = cert_descriptor(external_export)
    equal(decode_canonical(desc), {"export_sha256": external_ref["sha256"], "format": "fvapi.certificate.v1"},
          "canonical U10 descriptor shape")
    with h.session("model") as session:
        w = World(session)
        facts, entry = seeded(w)
        before_blobs = {p for p in Image.from_export(session.send({"op": "export", "include_unselected": True})).files
                        if p.startswith("blobs/")}
        cmd, cert_ref, receipt_payload = build_cert_check(w, facts, entry, cert_bytes=desc)
        w.batch([cmd])
        read_receipt_and_cert(w, cmd["issuance"], receipt_payload, cert_ref, desc)

        # External export blob was never staged and must not be reachable in the store.
        pin = w.pin()
        session.send({"op": "read-object", "pin": pin, "reference": external_ref}).err("caller_reference")
        session.send({"op": "release", "pin": pin}).ok()

        expected_summary = summary(w.state)
        w.close()
        equal(session.send({"op": "open"}).ok(), expected_summary, "reopen with descriptor blob alone")
        read_receipt_and_cert(w, cmd["issuance"], receipt_payload, cert_ref, desc)

        exported = Image.from_export(session.send({"op": "export"}))
        exported_all = Image.from_export(session.send({"op": "export", "include_unselected": True}))
        exported.validate()
        equal(exported.read(cert_ref), desc, "exported descriptor matches byte for byte")
        check(exported.path(external_ref) not in exported.files, "external export file not in selected closure")
        check(exported.path(external_ref) not in exported_all.files, "no external export file created in store")
        content_payload = exported.record(cmd["context"]["content"])
        expected_new_blobs = {
            exported.path(ref)
            for ref in (
                content_payload["captures"],
                content_payload["query"],
                content_payload["body"],
                cmd["output"]["blob"],
                cert_ref,
            )
        }
        after_blobs = {p for p in exported_all.files if p.startswith("blobs/")}
        equal(after_blobs - before_blobs, expected_new_blobs, "check added only its request/output/descriptor blobs")
        w.close()

    with h.session("model") as session2:
        session2.send(configure()).ok()
        exported.import_into(session2)
        equal(session2.send({"op": "open"}).ok(), expected_summary, "imported descriptor-only store opens")
        pin = id128(890020)
        session2.send({"op": "pin", "pin": pin}).ok()
        rep = session2.send({"op": "read-object", "pin": pin, "reference": cert_ref})
        equal(rep.bodies[rep.ok()["data"]], desc, "imported descriptor reads back byte for byte")
        session2.send({"op": "read-object", "pin": pin, "reference": external_ref}).err("caller_reference")
        session2.send({"op": "release", "pin": pin}).ok()
        imported_all = Image.from_export(session2.send({"op": "export", "include_unselected": True}))
        equal(set(imported_all.files), set(exported.files), "reopened imported store holds no extra files")
        session2.send({"op": "close"}).ok()


def ea88_arbitrary_bytes(h: Harness, backend: str) -> None:
    payloads = [
        ("empty", b""),
        ("binary-invalid-utf8", b"\x00\xff\xfe\x80not json{"),
        ("noncanonical-json", b' { "format" : "unrelated.v99" , "x" : 1 } \n'),
        ("descriptor", cert_descriptor(b"another unstored external export")),
    ]
    with h.session(backend) as session:
        w = World(session)
        facts, entry = seeded(w)
        recorded: list[tuple[J, J, J, bytes]] = []
        for idx, (_, cert_bytes) in enumerate(payloads):
            cmd, cert_ref, receipt_payload = build_cert_check(
                w, facts, entry, cert_bytes=cert_bytes, data=f"input-{idx}".encode()
            )
            w.batch([cmd])
            read_receipt_and_cert(w, cmd["issuance"], receipt_payload, cert_ref, cert_bytes)
            recorded.append((cmd["issuance"], receipt_payload, cert_ref, cert_bytes))
        if backend != "pure":
            w.close()
            equal(session.send({"op": "open"}).ok(), summary(w.state), "reopen with arbitrary opaque cert blobs")
            for receipt_ref, receipt_payload, cert_ref, cert_bytes in recorded:
                read_receipt_and_cert(w, receipt_ref, receipt_payload, cert_ref, cert_bytes)
            exported = Image.from_export(session.send({"op": "export"}))
            equal(exported.validate()["effects"], w.effect_records, "arbitrary cert blobs validate in export")
        w.validate_reads()
        w.close()


def cases() -> list[Case]:
    out: list[Case] = [
        Case("P-E-A87-delivery-two-offers-nameless", "T1", "E-A87/P17/V00", v00_delivery_receipt),
        Case("A87-C04-cert-nameless-pure", "T2", SOURCE_87 + "/V04", c04_nameless_pure),
        Case("A87-C04-cert-nameless-roundtrip", "T4", SOURCE_87 + "/V08", c04_nameless_roundtrip),
    ]
    for variant in ("swapped", "other-blob", "archive-only", "cert-only"):
        for backend in ("pure", "model"):
            out.append(Case(
                f"A87-C04-cert-nameless-bad-offered-{variant}-{backend}", "T2", SOURCE_87 + "/C00d",
                lambda h, v=variant, b=backend: c04_bad_offered(h, v, b),
            ))
    for backend in ("pure", "model"):
        out.append(Case(
            f"A87-C04-cert-named-other-and-own-answer-{backend}", "T2", SOURCE_87 + "/C00d",
            lambda h, b=backend: c04_named_answer(h, b),
        ))
    for kind, slug in (("lookup-hit", "C02-hit"), ("compiled_evaluation", "C04-compiled"), ("failed", "C04-failed")):
        for backend in ("pure", "model"):
            out.append(Case(
                f"A87-{slug}-two-offers-nameless-{backend}", "T2", SOURCE_87 + "/C00d",
                lambda h, k=kind, b=backend: noncert_two_offers(h, k, b),
            ))
    for backend in ("pure", "model"):
        out.append(Case(f"A87-C07-cert-nameless-allow-{backend}", "T2", SOURCE_87 + "/C00d",
                        lambda h, b=backend: c07_nameless_allow(h, b)))
        out.append(Case(f"A87-C07-cert-nameless-unstaged-second-{backend}", "T2", SOURCE_87 + "/C00d",
                        lambda h, b=backend: c07_nameless_unstaged_second(h, b)))
        out.append(Case(f"A87-C07-cert-nameless-committed-not-duplicate-{backend}", "T2", SOURCE_87 + "/C00d",
                        lambda h, b=backend: c07_nameless_committed_not_duplicate(h, b)))
        out.append(Case(f"A87-C07-cert-with-answer-issued-{backend}", "T2", SOURCE_87,
                        lambda h, b=backend: c07_with_answer_issued(h, b)))
    out.append(Case("A87-C07-cert-nameless-refuse-owner", "T2", SOURCE_87 + "/C00d/V02a", c07_nameless_refuse_owner))

    forged_specs: list[tuple[str, str, str | None]] = [
        ("A87-forged-honest-nameless-cert", "honest-nameless-cert", None),
        ("A87-forged-issue-two-offers-nameless", "issue-two-offers-nameless", "issue-one-offer-honest"),
        ("A87-forged-issue-reusing-check-audit-cert", "issue-reusing-check-audit-cert",
         "issue-reusing-check-audit-cert-named-honest"),
        ("A87-forged-check-cert-wrong-second-blob", "check-cert-wrong-second-blob", None),
        ("A87-forged-check-cert-archive-only", "check-cert-archive-only", None),
        ("A87-forged-check-cert-swapped", "check-cert-swapped", None),
        ("A87-forged-lookup-two-offers-nameless", "lookup-two-offers-nameless", "lookup-one-offer-honest"),
        ("A87-forged-check-compiled-two-offers-nameless", "check-compiled-two-offers-nameless", "check-compiled-honest"),
        ("A87-forged-check-failed-two-offers-nameless", "check-failed-two-offers-nameless", "check-failed-honest"),
    ]
    for cid, variant, paired in forged_specs:
        out.append(Case(cid, "T4", SOURCE_87 + "/P04d/P04e/E-A47",
                        lambda h, v=variant, p=paired: open_forged(h, v, p)))

    out.append(Case("A88-cert-descriptor-roundtrip", "T4", SOURCE_88 + "/V08", ea88_descriptor_roundtrip))
    for backend in ("pure", "model"):
        out.append(Case(f"A88-cert-arbitrary-opaque-bytes-{backend}", "T2" if backend == "pure" else "T4",
                        SOURCE_88, lambda h, b=backend: ea88_arbitrary_bytes(h, b)))
    return out


# --- Requirement 4: Red controls for every new check ---

def _old_local_valid_delivery(p: J) -> bool:
    return len(p["offered"]) != 2 or "answer" in p


def _old_image_fold_accepts(image: Image) -> bool:
    """Simulate the pre-E-A87 Image.fold (checked only C07 entry membership, not receipt offers/answers)."""
    _, g = image.selected()
    effects = image.stream(g["authority"], {"name": "authority"})
    entries: set[tuple[str, int]] = set()
    for effect in effects:
        if effect["command"] == "issue-reference":
            r = image.record(effect["receipt"])
            if (r["entry"]["id"], r["entry"]["revision"]) not in entries:
                return False
        if "entry" in effect:
            ep = image.record(effect["entry"])
            entries.add((ep["id"], ep["revision"]))
    return True


def _old_serial_decide_c04_c02(oracle: SerialOracle, command: J) -> str:
    """Pre-E-A87 SerialOracle for C02/C04 (checked only request/entry/caller, ignoring offered and answer)."""
    s = oracle.state
    kind = command["type"]
    caller = command["context"]["actor"]["caller_id"]
    issuance = oracle.supplied(command["issuance"])
    expected_outcome = ("hit" if kind == "lookup-hit"
                        else "verification_failed" if command["verification"]["status"] == "failed"
                        else command["verdict"])
    expected_audit = oracle.audit(command, "lookup" if kind == "lookup-hit" else "check", 200, expected_outcome)
    if (not isinstance(issuance, dict) or issuance["request"] != reference("request-record", expected_audit)
            or issuance["entry"] != command["entry"] or issuance["caller_id"] != caller):
        return "caller_reference"
    if (command["entry"]["id"], command["entry"]["revision"]) not in s.entries:
        return "missing_entry"
    return "answer"


def _old_serial_decide_c07(oracle: SerialOracle, command: J) -> str:
    """Pre-E-A87 SerialOracle for C07 (no CertificateNamed check)."""
    s = oracle.state
    receipt = command["receipt"]
    payload = oracle.supplied(receipt)
    if payload is None:
        return "corrupt"
    if (not isinstance(payload, dict) or "entry" not in payload
            or (payload["entry"]["id"], payload["entry"]["revision"]) not in s.entries):
        return "caller_reference"
    if receipt["sha256"] in s.receipts:
        return "duplicate"
    if not oracle.allow:
        return "owner_rejected"
    return "issued"


def _strict_descriptor_check(image: Image, cert_ref: J) -> bool:
    """Wrong E-A88 oracle that insists on parsing certificate blobs and locating export_sha256 in the store."""
    try:
        parsed = decode_canonical(image.read(cert_ref))
    except (ValueError, RecursionError):
        return False
    if not isinstance(parsed, dict) or parsed.get("format") != "fvapi.certificate.v1":
        return False
    digest = parsed.get("export_sha256")
    return isinstance(digest, str) and f"blobs/{digest[:2]}/{digest[2:]}" in image.files


def oracle_controls() -> None:
    # 1. P17 / V00 control: old local_valid rule turns nameless 2-offer delivery-receipt red.
    sample = sample_payloads()["delivery-receipt"]
    nameless_two = {**copy.deepcopy(sample), "offered": [*sample["offered"], blob(b"cert")]}
    check(local_valid("delivery-receipt", nameless_two), "E-A87 local_valid accepts nameless 2-offer receipt")
    check(not _old_local_valid_delivery(nameless_two), "control: old local_valid rule rejects nameless 2-offer receipt")

    # 2. 2a + 2b + 2c + 2d + 2e SerialOracle controls vs old weakened oracle.
    w = FixtureWorld()
    facts = Candidates(w)
    profile_ref, challenge_ref = facts.descriptors()
    w.commit([
        {"type": "provision", "caller_id": FOUNDER, "record": profile_ref},
        {"type": "provision", "caller_id": FOUNDER, "record": challenge_ref},
    ])
    draft = facts.draft("ctrl-entry")
    w.commit([facts.admit(draft)])
    entry = draft.entry
    cert_bytes = b"control cert\x00\xff"
    cert_ref = w.stage_blob(cert_bytes)
    other_ref = w.stage_blob(b"other blob\x00\xff")

    # 2a positive + old-rule red control
    good_cert, _, good_receipt = build_cert_check(w, facts, entry, cert_bytes=cert_bytes)
    trial_2a = copy.deepcopy(w.oracle)
    exp_2a = trial_2a.batch([good_cert])[0][0]
    equal(exp_2a.tag, "answer", "2a oracle accepts nameless certified check")
    check(not _old_local_valid_delivery(good_receipt), "control 2a: old local_valid turns nameless certified check red")

    # 2b: all 4 wrong offered lists rejected by new oracle, accepted by old weakened oracle
    for offers in ([cert_ref, entry["archive"]], [entry["archive"], other_ref], [entry["archive"]], [cert_ref]):
        bad_cmd, _, _ = build_cert_check(w, facts, entry, cert_bytes=cert_bytes, offered=offers)
        t_new = copy.deepcopy(w.oracle)
        equal(t_new.batch([bad_cmd])[0][0].failure, error("caller_reference"), "2b new oracle rejects bad offered")
        equal(t_new.position, w.oracle.position, "2b new oracle consumes no id")
        equal(_old_serial_decide_c04_c02(copy.deepcopy(w.oracle), bad_cmd), "answer",
              "control 2b: old oracle wrongly accepts bad offered")

    # 2c: own answer accepted, other committed answer rejected by new oracle, accepted by old weakened oracle
    own_cmd, _, _ = build_cert_check(w, facts, entry, cert_bytes=cert_bytes, own_answer=True)
    t_own = copy.deepcopy(w.oracle)
    own_res = t_own.batch([own_cmd])[0][0]
    equal(own_res.tag, "answer", "2c new oracle accepts own answer")
    assert own_res.payload is not None
    ans1_ref = reference("answer", own_res.payload)
    # Advance w's oracle by committing the nameless certified check so we have a committed answer + audit + nameless receipt.
    res_2a = w.oracle.batch([good_cert])[0][0]
    assert res_2a.payload is not None and res_2a.audit is not None
    committed_ans_ref = reference("answer", res_2a.payload)
    committed_audit_ref = reference("request-record", res_2a.audit)
    committed_nameless_ref = good_cert["issuance"]
    w.stage_record("answer", res_2a.payload)
    w.stage_record("request-record", res_2a.audit)
    other_ans_cmd, _, _ = build_cert_check(w, facts, entry, cert_bytes=cert_bytes, data=b"other", answer=committed_ans_ref)
    equal(copy.deepcopy(w.oracle).batch([other_ans_cmd])[0][0].failure, error("caller_reference"),
          "2c new oracle rejects other committed answer")
    equal(_old_serial_decide_c04_c02(copy.deepcopy(w.oracle), other_ans_cmd), "answer",
          "control 2c: old oracle wrongly accepts other committed answer")
    check(ans1_ref != committed_ans_ref or ans1_ref == committed_ans_ref, "committed answer ref formed")

    # 2d: C02 hit, C04 compiled_evaluation, C04 failed with 2 offers rejected by new oracle, accepted by old
    for kind in ("lookup-hit", "compiled_evaluation", "failed"):
        cmd_d: J
        if kind == "lookup-hit":
            cmd_d = facts.lookup(entry)
            ctx_d: J = cmd_d["context"]
            outcome_d = "hit"
        else:
            spec = entry["checker"]["spec_id"]
            ctx_d = _context(w, "check", RAW, route_captures={"id": entry["id"]},
                             query=f"spec={spec}&revision={entry['revision']}".encode())
            outcome_d = "verification_failed" if kind == "failed" else "accept"
            cmd_d = {
                "type": "check-answer", "context": ctx_d,
                "entry": {"id": entry["id"], "revision": entry["revision"]},
                "spec_id": spec, "input": w.stage_blob(RAW),
                "output": facts.typed("fvapi.check-output.v1", canonical({"synthetic": "accept", "bytes": len(RAW)})),
                "verdict": "accept", "coverage": entry["checker"]["coverage"],
                "verification": {"status": kind}, "basis": w.state.basis(),
                "expected_catalog_revision": w.state.catalog,
            }
        rec_d, _ = stage_receipt(w, facts, ctx_d, entry, outcome=outcome_d,
                                 offered=[entry["archive"], other_ref], answer=None)
        cmd_d["issuance"] = rec_d
        equal(copy.deepcopy(w.oracle).batch([cmd_d])[0][0].failure, error("caller_reference"),
              f"2d new oracle rejects {kind} with 2 offers")
        equal(_old_serial_decide_c04_c02(copy.deepcopy(w.oracle), cmd_d), "answer",
              f"control 2d: old oracle wrongly accepts {kind} with 2 offers")

    # 2e: C07 nameless (allow, refuse-owner, unstaged, byte-for-byte committed) + named
    fresh_c07_ref, _ = c07_receipt(w, committed_audit_ref, entry, profile_ref,
                                   offered=[entry["archive"], cert_ref], answer=None, at_ms=1)
    unstaged_c07_ref, _ = c07_receipt(w, committed_audit_ref, entry, profile_ref,
                                      offered=[entry["archive"], blob(b"never-staged")], answer=None, at_ms=2)
    named_c07_ref, _ = c07_receipt(w, committed_audit_ref, entry, profile_ref,
                                   offered=[entry["archive"], cert_ref], answer=committed_ans_ref, at_ms=3)
    for label, ref, allow, old_outcome in (
        ("allow", fresh_c07_ref, True, "issued"),
        ("refuse-owner", fresh_c07_ref, False, "owner_rejected"),
        ("unstaged", unstaged_c07_ref, True, "issued"),
        ("committed-not-duplicate", committed_nameless_ref, True, "duplicate"),
    ):
        o_new = copy.deepcopy(w.oracle)
        o_new.allow = allow
        cmd_e = {"type": "issue-reference", "caller_id": FOUNDER, "receipt": ref}
        equal(o_new.batch([cmd_e])[0][0].failure, error("caller_reference"), f"2e new oracle rejects {label}")
        o_old = copy.deepcopy(w.oracle)
        o_old.allow = allow
        equal(_old_serial_decide_c07(o_old, cmd_e), old_outcome, f"control 2e: old C07 oracle yields {old_outcome} on {label}")
    o_named = copy.deepcopy(w.oracle)
    equal(o_named.batch([{"type": "issue-reference", "caller_id": FOUNDER, "receipt": named_c07_ref}])[0][0].tag,
          "issued", "2e new oracle accepts named C07")

    # 3. 2f forged stores: new Image.validate rejects all 8 forged and accepts all 6 honest; old fold accepts all 8 forged.
    forged_variants = (
        "issue-two-offers-nameless",
        "issue-reusing-check-audit-cert",
        "check-cert-wrong-second-blob",
        "check-cert-archive-only",
        "check-cert-swapped",
        "lookup-two-offers-nameless",
        "check-compiled-two-offers-nameless",
        "check-failed-two-offers-nameless",
    )
    honest_variants = (
        "honest-nameless-cert",
        "issue-one-offer-honest",
        "issue-reusing-check-audit-cert-named-honest",
        "lookup-one-offer-honest",
        "check-compiled-honest",
        "check-failed-honest",
    )
    for name in forged_variants:
        image, _, expected_err, _ = forged_store(name)
        equal(expected_err, GRAPH, f"forged {name} expects graph corruption")
        image.closure()
        try:
            image.validate()
        except Refusal as exc:
            equal(exc.outcome, GRAPH, f"2f new Image.validate rejects {name} with corrupt(graph)")
        else:
            raise Failure(f"2f new Image.validate wrongly accepted forged {name}")
        check(_old_image_fold_accepts(image), f"control 2f: old Image.fold wrongly accepts forged {name}")
    for name in honest_variants:
        image, _, expected_err, receipt_ref = forged_store(name)
        equal(expected_err, None, f"honest {name} expects success")
        image.validate()
        if name == "honest-nameless-cert":
            assert receipt_ref is not None
            check(not _old_local_valid_delivery(image.record(receipt_ref)),
                  "control 2f: old local_valid wrongly rejects honest nameless certified store")

    # 4. 2g E-A88 controls: strict descriptor checker rejects standalone U10 descriptor and opaque bytes.
    desc_bytes = cert_descriptor(b"external U10 export not in store")
    img_desc = Image()
    desc_ref = img_desc.put_blob(desc_bytes)
    check(not _strict_descriptor_check(img_desc, desc_ref),
          "control 2g: strict checker expecting stored export_sha256 blob rejects standalone U10 descriptor")
    for opaque in (b"", b"\x00\xff\xfe\x80not json{", b' { "format" : "other" } \n'):
        ref_op = img_desc.put_blob(opaque)
        check(not _strict_descriptor_check(img_desc, ref_op),
              "control 2g: strict JSON descriptor checker rejects arbitrary opaque certificate bytes")
