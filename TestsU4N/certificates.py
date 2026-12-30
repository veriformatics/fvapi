"""E-A87 + E-A88 on the engine host: nameless certified C04 + C07 plain/named via submit and submitAlone."""
from __future__ import annotations

from functools import partial
from typing import Any

from TestsU4.candidates import Candidates
from TestsU4.cases_certificates import build_cert_check, c07_receipt, cert_descriptor
from TestsU4.model import summary
from TestsU4.oracle import FOUNDER, blob, canonical, decode_canonical, envelope, error
from TestsU4.transport import check, equal
from TestsU4N.binding import RENAME, Case, J, Trial, disk, tape
from TestsU4N.engine import BIG, alive, one, settled, view
from TestsU4N.host import Host
from TestsU4N.power import reopen
from TestsU4N.reference import Book, source_bytes


def _seed_entry(h: Host, b: Book) -> tuple[Candidates, J]:
    cand = Candidates(b)
    for ref in cand.descriptors():
        one(h, b, ref["kind"], dict(type="provision", caller_id=FOUNDER, record=ref))
    draft = cand.draft()
    one(h, b, "admit", cand.admit(draft), alone=True, now=0, generation=b.state.generation,
        current=b.selector().decode())
    return cand, draft.entry


def _check_view_ref(h: Host, b: Book, ref: J, label: str) -> None:
    got = h.call("view", reference=ref)
    equal(got["snapshot"], summary(b.state), label + " snapshot")
    equal(got["current"], b.selector().decode(), label + " current")
    equal(got["object"], {"sha256": ref["sha256"], "bytes": ref["bytes"]}, label + " object digest/length")


def _record_source(kind: str, payload: J) -> J:
    return dict(kind=kind, hex=source_bytes(kind, payload).hex())


def _cert_c04(t: Trial, *, alone: bool) -> None:
    external_export = b"U10 external certificate export beside engine store\x00\xff" * 16
    external_ref = blob(external_export)
    desc = cert_descriptor(external_export)
    opaque = b"\x00\xff\xfe\x80opaque cert bytes"
    with Host(t) as h:
        h.start(**BIG)
        b = Book(ids=tape(502, 4))
        cand, entry = _seed_entry(h, b)

        # 1. Canonical U10 descriptor + nameless receipt, omitting basis.decision_operation (E-A80)
        #    and omitting the command's own request-record from sources (R8 own-audit).
        h.call("set", tape=[502])
        start = len(b.sources())
        cmd1, cert_ref1, receipt1 = build_cert_check(b, cand, entry, cert_bytes=desc, data=b"engine-desc")
        del cmd1["basis"]["decision_operation"]
        src1 = [s for s in b.sources()[start:] if s["kind"] != "request-record"]
        extra: dict[str, Any] = dict(alone=True, now=0, generation=b.state.generation,
                                     current=b.selector().decode()) if alone else {}
        h.submit("cert-desc", cmd1, src1, **extra)
        got1 = h.answer("cert-desc")
        want1 = b.commit([cmd1])["results"][0]
        if t.plant == "cert/submit":
            got1 = settled({"error": error("caller_reference")}, b.state.generation)
        if t.plant == "cert/alone":
            got1 = settled({"error": error("caller_reference")}, b.state.generation)
        label = "E-A87 lone certified receipt" if alone else "E-A87 nameless certified receipt"
        equal(got1, settled(want1, b.state.generation), label)
        equal(h.call("view"), view(b), "installed before release")
        _check_view_ref(h, b, cmd1["issuance"], "nameless receipt in engine view")
        _check_view_ref(h, b, cert_ref1, "U10 descriptor in engine view")
        equal(h.call("view", reference=external_ref)["object"], {"error": error("caller_reference")},
              "external export absent from engine store")

        # 2. Second check with arbitrary opaque certificate bytes + explicit sources.
        h.call("set", tape=[503])
        start2 = len(b.sources())
        cmd2, cert_ref2, receipt2 = build_cert_check(b, cand, entry, cert_bytes=opaque, data=b"engine-opaque", verdict="reject")
        extra2: dict[str, Any] = dict(alone=True, now=0, generation=b.state.generation,
                                      current=b.selector().decode()) if alone else {}
        one(h, b, "cert-opaque", cmd2, sources=b.sources()[start2:], **extra2)
        _check_view_ref(h, b, cmd2["issuance"], "second nameless receipt in engine view")
        _check_view_ref(h, b, cert_ref2, "opaque certificate bytes in engine view")

        alive(h, b)
        h.close()
        on_disk = disk(h.root)
        b.proves(on_disk)
        equal(on_disk.read(cmd1["issuance"]), canonical(envelope("delivery-receipt", receipt1)),
              "on-disk nameless receipt exact bytes")
        check("answer" not in decode_canonical(on_disk.read(cmd1["issuance"]))["payload"],
              "on-disk nameless receipt omits answer")
        equal(on_disk.read(cert_ref1), desc, "on-disk U10 descriptor exact bytes")
        equal(on_disk.read(cert_ref2), opaque, "on-disk opaque cert exact bytes")
        check(on_disk.path(external_ref) not in on_disk.files, "no external export file on disk")

    # Reopen through a fresh engine Host and through the native driver.
    with Host(t, h.root) as h2:
        h2.start("open", **BIG)
        _check_view_ref(h2, b, cmd1["issuance"], "reopened engine nameless receipt")
        _check_view_ref(h2, b, cert_ref1, "reopened engine U10 descriptor")
        _check_view_ref(h2, b, cert_ref2, "reopened engine opaque cert")
        alive(h2, b)
        h2.close()
    reopen(t, h.root, b, RENAME, deep=True)


def _cert_issue(t: Trial, *, alone: bool) -> None:
    with Host(t) as h:
        h.start(**BIG)
        b = Book(ids=tape(502, 2))
        cand, entry = _seed_entry(h, b)
        assert cand.profile_ref is not None

        # Commit a certified check with nameless receipt first.
        h.call("set", tape=[502])
        start = len(b.sources())
        cmd_check, cert_ref, _ = build_cert_check(b, cand, entry, cert_bytes=cert_descriptor(b"issue-export"))
        res_check = one(h, b, "cert-check", cmd_check, sources=b.sources()[start:])
        ans_ref = res_check["result"]["answer"]["record"]
        audit_ref = b.audits[-1]["record"]
        committed_nameless = cmd_check["issuance"]
        gen_before = b.state.generation

        def submit_c07(key: str, receipt_ref: J, src: list[J]) -> J:
            cmd = dict(type="issue-reference", caller_id=FOUNDER, receipt=receipt_ref)
            extra: dict[str, Any] = dict(alone=True, now=0, generation=b.state.generation,
                                         current=b.selector().decode()) if alone else {}
            h.submit(key, cmd, src, **extra)
            return h.answer(key)

        # 1. Plain nameless 2-offer C07 (fresh at_ms=1) -> caller_reference.
        fresh_ref, fresh_payload = c07_receipt(
            b, audit_ref, entry, cand.profile_ref, offered=[entry["archive"], cert_ref], answer=None, at_ms=1
        )
        got_plain = submit_c07("c07-plain", fresh_ref, [_record_source("delivery-receipt", fresh_payload)])
        want_plain = b.commit([dict(type="issue-reference", caller_id=FOUNDER, receipt=fresh_ref)])["results"][0]
        if t.plant == "cert/issue-alone":
            got_plain = settled({"result": {"tag": "issued", "receipt": fresh_ref}}, gen_before)
        equal(got_plain, settled(want_plain, gen_before), "E-A87 C07 alone nameless rejected")
        equal(want_plain, {"error": error("caller_reference")}, "oracle predicts caller_reference for plain C07")

        # 2. Byte-for-byte committed nameless 2-offer receipt -> caller_reference (NEVER duplicate).
        got_comm = submit_c07("c07-committed", committed_nameless, [])
        want_comm = b.commit([dict(type="issue-reference", caller_id=FOUNDER, receipt=committed_nameless)])["results"][0]
        if t.plant == "cert/issue-submit":
            got_comm = settled({"error": error("duplicate")}, gen_before)
        equal(got_comm, settled(want_comm, gen_before), "E-A87 C07 nameless never duplicate")
        equal(want_comm, {"error": error("caller_reference")}, "oracle predicts caller_reference, never duplicate")

        # 3. Unstaged second blob on EngineHost: R8 wholeness refuses before C07 decide.
        unstaged_ref, unstaged_payload = c07_receipt(
            b, audit_ref, entry, cand.profile_ref, offered=[entry["archive"], blob(b"never-supplied-to-engine")],
            answer=None, at_ms=2
        )
        got_unstaged = submit_c07("c07-unstaged", unstaged_ref, [_record_source("delivery-receipt", unstaged_payload)])
        equal(got_unstaged, {"refused": error("caller_reference")}, "R8 wholeness refuses missing second blob before C07")

        # 4. C07 with its answer's name -> issued, then duplicate on repeat.
        named_ref, named_payload = c07_receipt(
            b, audit_ref, entry, cand.profile_ref, offered=[entry["archive"], cert_ref], answer=ans_ref, at_ms=1
        )
        got_named = submit_c07("c07-named", named_ref, [_record_source("delivery-receipt", named_payload)])
        want_named = b.commit([dict(type="issue-reference", caller_id=FOUNDER, receipt=named_ref)])["results"][0]
        equal(got_named, settled(want_named, b.state.generation), "C07 with answer name issues receipt")
        equal(want_named, {"result": {"tag": "issued", "receipt": named_ref}}, "oracle predicts issued")
        _check_view_ref(h, b, named_ref, "issued named receipt in engine view")

        got_dup = submit_c07("c07-named-dup", named_ref, [])
        want_dup = b.commit([dict(type="issue-reference", caller_id=FOUNDER, receipt=named_ref)])["results"][0]
        equal(got_dup, settled(want_dup, b.state.generation), "repeat named C07 returns duplicate")
        equal(want_dup, {"error": error("duplicate")}, "oracle predicts duplicate")

        alive(h, b)
        h.close()
        b.proves(disk(h.root))
    reopen(t, h.root, b, RENAME, deep=True)


def cases() -> list[Case]:
    return [
        Case("cert/submit", "E-A87,E-A88,R8,E-A80,C04,P17",
             "nameless certified receipt or opaque descriptor rejected through submit",
             partial(_cert_c04, alone=False)),
        Case("cert/alone", "E-A87,E-A88,R8,E-A81,C04,P17",
             "nameless certified receipt or opaque descriptor rejected through submitAlone",
             partial(_cert_c04, alone=True)),
        Case("cert/issue-submit", "E-A87,R8,C07,P17",
             "nameless two-offer C07 accepted or classified as duplicate through submit",
             partial(_cert_issue, alone=False)),
        Case("cert/issue-alone", "E-A87,R8,E-A81,C07,P17",
             "nameless two-offer C07 accepted or classified as duplicate through submitAlone",
             partial(_cert_issue, alone=True)),
    ]


def controls() -> dict[str, tuple[str, str, str]]:
    return {
        "cert/submit": ("cert/submit", "spoil settled nameless certified answer to caller_reference",
                        "E-A87 nameless certified receipt"),
        "cert/alone": ("cert/alone", "spoil lone settled nameless certified answer to caller_reference",
                       "E-A87 lone certified receipt"),
        "cert/issue-submit": ("cert/issue-submit", "spoil committed nameless C07 reply to duplicate",
                              "E-A87 C07 nameless never duplicate"),
        "cert/issue-alone": ("cert/issue-alone", "spoil lone plain nameless C07 reply to issued",
                             "E-A87 C07 alone nameless rejected"),
    }
