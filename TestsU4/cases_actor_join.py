"""E-A53: cross the actor/content join with every contextual branch and guard rank."""

from __future__ import annotations

import copy
import random
from typing import Any

from TestsU4.candidates import Candidates
from TestsU4.cases_commands import _attempt
from TestsU4.cases_diagnostic import NOOP, profile
from TestsU4.cases_prepared_sources import refuse
from TestsU4.cases_queue import one_ticket
from TestsU4.image import Image, audit_history_image
from TestsU4.model import State, World, summary
from TestsU4.oracle import FOUNDER, MAX, TOKEN, blob, canonical, configure, error, id128
from TestsU4.transport import Case, Harness, check, equal, frame

CALLER = error("caller_reference")
INVALID = error("invalid")
FAILURES = [("check", 404, "unknown_entry"), ("check", 409, "no_checker"), ("check", 409, "unknown_entry"),
            *((r, s, o) for r in ("claim", "release", "decline", "resolve")
              for s, o in ((404, "unknown_row"), (409, "bad_transition")))]


def foreign(w: World, source: dict[str, Any], **changes: Any) -> dict[str, Any]:
    command = copy.deepcopy(source)
    context = command["context"]
    p = {**w.oracle.supplied(context["content"]), "caller_id": "foreign", **changes}
    check(p["caller_id"] != context["actor"]["caller_id"], "fixture disagrees only where requested")
    context["content"] = w.stage_record("request-content", p)
    # Preserve all independent P11/P17/resolution references when changing the P10 address.
    if "issuance" in command:
        receipt = copy.deepcopy(w.oracle.supplied(command["issuance"]))
        audit = {**w.oracle.supplied(receipt["request"]), "content": context["content"]}
        receipt["request"] = w.stage_record("request-record", audit)
        command["issuance"] = w.stage_record("delivery-receipt", receipt)
    if command.get("action") == "resolve":
        command["resolved"]["request"] = w.stage_record("request-record", w.oracle.audit(command, "resolve", 200, "row_updated"))
    return command


def pair(w: World, good: dict[str, Any], *, later: str | None = None) -> None:
    bad = foreign(w, good)
    before = w.state.operation
    rejected, control = w.batch([bad, good])
    equal(rejected, {"error": CALLER}, "join failure is not malformed input or a later guard")
    if later:
        equal(control, {"error": error(later)}, "remove only the caller mismatch to expose the later guard")
    else:
        check("result" in control, "matching actor and content allow the very next serial decision")
    equal(w.state.operation, before + int(not later), "misattributed record never consumes an operation")


def requests(h: Harness) -> None:
    with h.session() as s:
        w = World(s)
        command = w.request(statement="exact", idempotency_key="join")
        refuse(w, foreign(w, command), CALLER)
        pair(w, command)
        for received in (0, 1, MAX):
            command["context"]["received_ms"] = received
            pair(w, command)
            changed = w.request(statement="different", idempotency_key="join")
            changed["context"]["received_ms"] = received
            pair(w, changed, later="idempotency_mismatch")
        equal(w.batch([w.request()])[0]["result"]["row"]["payload"]["id"], id128(2), "only two creations consume IDs")
        w.validate_reads()
        equal(Image.from_export(s.send({"op": "export"})).validate()["effects"], w.effect_records, "only matching authorities")
        w.close()


def answers(h: Harness, kind: str) -> None:
    with h.session() as s:
        w = World(s)
        if kind == "miss":
            for _ in range(2):
                pair(w, w.miss({"spec_id": "absent"}))
            equal(w.state.changes[-1]["count"], 2, "only two successful misses coalesced")
        else:
            facts = Candidates(w)
            draft = facts.draft()
            make = facts.lookup if kind == "hit" else facts.check_answer
            pair(w, make(draft.entry), later="missing_entry")
            facts.provision()
            draft = facts.draft()
            w.batch([facts.admit(draft)])
            pair(w, make(draft.entry))
            equal(w.actual_answers[-1]["payload"]["id"], id128(1), "first real answer consumes the first ID")
        w.validate_reads()
        w.close()


def updates(h: Harness, action: str) -> None:
    with h.session() as s:
        w = World(s)
        row = w.batch([w.miss({"spec_id": "row"})])[0]["result"]["row"]["payload"]["id"]
        if action == "release":
            w.batch([w.update(row, action="claim", state="being_proved")])
        fields: dict[str, Any] = {"reason": "closed"} if action == "decline" else {}
        if action == "resolve":
            fields["resolved"] = {"statement": "independent"}
        state = {"claim": "being_proved", "decline": "declined"}.get(action, "queued")
        good = w.update(row, action=action, state=state, **fields)
        if action == "resolve":
            good["resolved"]["request"] = w.stage_record("request-record", w.oracle.audit(good, action, 200, "row_updated"))
        if action == "claim":
            pair(w, {**good, "row": id128(999)}, later="missing_row")
            pair(w, {**good, "expected_revision": 2}, later="revision_conflict")
        pair(w, good)
        w.validate_reads()
        w.close()


def admissions(h: Harness, variant: str) -> None:
    with h.session() as s:
        w = World(s)
        facts = Candidates(w)
        _, challenge = facts.descriptors()
        w.batch([{"type": "provision", "caller_id": FOUNDER, "record": challenge}])
        row: dict[str, Any] | None = None
        if variant != "seed":
            rid = w.batch([w.request(statement=facts.source.decode())])[0]["result"]["row"]["payload"]["id"]
            row = {"id": rid, "expected_revision": 1}
            if variant == "attempt":
                active = _attempt(w, rid, number=1, version=1, event=1)
                w.batch([w.update(rid, action="claim", state="being_proved", attempt=active)])
                row["expected_revision"] = 2
        draft = facts.draft()
        good = facts.admit(draft, row=row)
        if variant == "attempt":
            assert row is not None
            good["attempt"] = _attempt(w, row["id"], number=1, version=2, event=2, state="closed", ended_ms=0)
        bad = foreign(w, good)
        if variant == "seed":
            refuse(w, {**bad, "receipt": facts.draft("other").receipt}, INVALID)
            refuse(w, {**bad, "expected_revision": 1}, CALLER)
        refuse(w, bad, CALLER)
        if variant == "attempt":
            # The generic serial oracle lacks C06's optional closing attempt. Check it from P08/P09.
            result = s.send({"op": "batch", "commands": [good]}).ok()
            equal(set(result["results"][0]), {"result"}, "C06 matching actor admits with its closing attempt")
            post = result["results"][0]["result"]
            equal((post["tag"], post["row"]["payload"]["state"], post["row"]["payload"]["attempt_events"]),
                  ("admitted", "added", 2), "matching caller permits atomic attempt closure")
            image = Image.from_export(s.send({"op": "export"}))
            p = image.record(post["row"]["record"])
            equal(image.stream(p["attempts"], {"name": "attempts", "row": p["id"], "caller_id": FOUNDER})[-1],
                  good["attempt"], "actual selected attempt closure")
        else:
            w.batch([good])
            if variant == "seed":
                pair(w, {**good, "expected_revision": 1}, later="duplicate")
            w.validate_reads()
        w.close()


def semantic(h: Harness) -> None:
    with h.session() as s:
        w = World(s)
        for route, status, outcome in FAILURES:
            command = {"type": "semantic-failure", "context": w.context(route, b"{}"), "route": route,
                       "status": status, "outcome": outcome, "basis": w.state.basis()}
            if not w.state.operation:
                refuse(w, {**foreign(w, command), "status": 200}, INVALID)
            pair(w, command)
        equal(w.state.request, len(FAILURES), "exactly one audit per legal matched triple")
        w.validate_reads()
        w.close()


def earlier(h: Harness) -> None:
    with h.session() as s:
        w = World(s)
        command = w.request()
        bad = foreign(w, command)
        for key, value in (("caller_id", ""), ("principal", "!"), ("credential_id", "x" * 129)):
            malformed = copy.deepcopy(bad)
            malformed["context"]["actor"][key] = value
            refuse(w, malformed, INVALID)
        future = copy.deepcopy(bad)
        future["context"]["received_ms"] = 1
        for earlier_bad in ({**bad, "statement": ""}, future, foreign(w, command, route="claim"), foreign(w, w.miss({}))):
            refuse(w, earlier_bad, INVALID)
        # An actually reached decoder load outranks the pure join. A body read by DFS does not.
        absent = copy.deepcopy(bad)
        absent["context"]["content"]["bytes"] += 1
        refuse(w, absent, error("corrupt", stage="length"))
        refuse(w, foreign(w, command, body=blob(b"not staged")), CALLER)
        pair(w, command)
        w.close()
        s.send({"op": "batch", "commands": [bad]}).err("closed")


def later_guards(h: Harness, variant: str) -> None:
    config = configure(allow=variant != "owner")
    if variant == "entropy":
        config["entropy"]["ids"] = [{"error": "entropy_unavailable"}]
    if variant == "collision":
        config["entropy"]["ids"] = [{"bytes": id128(1)}] * 9
    with h.session() as s:
        w = World(s, configuration=config)
        if variant == "collision":
            w.batch([w.request()])
        if variant in {"basis", "owner"}:
            command = w.miss({"spec_id": "binding"})
            if variant == "basis":
                command["basis"]["decision_operation"] += 1
        else:
            command = w.request()
        refuse(w, foreign(w, command), CALLER)
        pair(w, command, later={"basis": "stale_basis", "owner": "owner_rejected", "entropy": "entropy_unavailable",
                                "collision": "collision_exhausted"}[variant])
        w.close()


def outside(h: Harness) -> None:
    with h.session("pure") as s:
        w = World(s, configuration=profile(batch_retained_bytes=1))
        s.send({"op": "apply", "command": foreign(w, w.request())}).err("busy", resource="batch_retained_bytes")
        w.close()
    with h.session("pure") as s:
        w = World(s, configuration=profile())
        bad = foreign(w, w.request())
        one_ticket(w, NOOP, id128(1))
        s.send({"op": "apply", "command": bad}).err("busy", resource="queue_pending")
        s.send({"op": "drain"}).ok()
        equal(s.send({"op": "apply", "command": bad}).ok(),
              {"outcome": {"error": CALLER}, "snapshot": summary(State()), "effects": []}, "pure applicable caller guard")
        s.misuse(frame({"op": "batch", "commands": [{**bad, "extra": 1}]}))
        s.finish(assert_rc=False)


def audit_image(mismatch: bool) -> Image:
    image, audits = audit_history_image(1)
    _, g = image.selected()
    payload = audits[0]["payload"]
    if mismatch:
        content = {**image.record(payload["content"]), "caller_id": "other"}
        audit = image.put_record("request-record", {**payload, "content": image.put_record("request-content", content)})
        effect = {**image.stream(g["authority"], {"name": "authority"})[0], "request": audit}
        g["authority"] = image.history({"name": "authority"}, [effect])
        g["requests"] = image.history({"name": "requests"}, [audit])
        for view in g["views"].values():
            view["tail_bytes"] = len(canonical(effect))
        image.select(g)
    return image


def audit_startup(h: Harness) -> None:
    for mismatch in (False, True):
        with h.session() as s:
            s.send(configure()).ok()
            audit_image(mismatch).import_into(s)
            reply = s.send({"op": "open"})
            if mismatch:
                reply.err("corrupt", stage="graph")
            else:
                equal(reply.ok(), summary(State(generation=1, operation=1, request=1)), "matching P10/P11 retained audit")
                s.send({"op": "close"}).ok()


def callers() -> list[str]:
    rng = random.Random(0xEA53)
    return ["a", "A", "_" * 128, "_" * 127 + "~", *[id128(rng.getrandbits(128)) for _ in range(8)]]


def generated(h: Harness) -> None:
    with h.session("pure") as s:
        w = World(s)
        values = callers()
        for i, name in enumerate(values):
            good = w.request(statement="guard", caller=name)
            good["context"]["actor"]["principal"] = "p"
            bad = foreign(w, good, caller_id=values[i - 1])
            ticket = id128(1010 - i)
            one_ticket(w, bad, ticket)
            equal(s.send({"op": "drain"}).ok(),
                  {"settled": [{"ticket": ticket, "result": {"error": CALLER}}], "snapshot": summary(w.state)},
                  "queued disagreement settles without an effect")
            equal(w.batch([good])[0]["result"]["row"]["payload"]["id"], id128(i + 1), "exact caller bytes, first unused ID")
        w.close()


def cases() -> list[Case]:
    source = "E-A53/C00d/V04a"
    return [Case("A53-request", "T2", source + "/E-A44", requests),
            *[Case("A53-" + k, "T2", source, lambda h, kind=k: answers(h, kind)) for k in ("miss", "hit", "check")],
            *[Case("A53-update-" + a, "T2", source, lambda h, action=a: updates(h, action))
              for a in ("claim", "release", "decline", "resolve")],
            *[Case("A53-admit-" + v, "T2", source, lambda h, variant=v: admissions(h, variant))
              for v in ("seed", "row", "attempt")],
            Case("A53-semantic-all", "T2", source + "/C00b", semantic), Case("A53-invalid-decode", "T2", source + "/E-A48", earlier),
            *[Case("A53-before-" + v, "T2", source, lambda h, variant=v: later_guards(h, variant))
              for v in ("basis", "owner", "entropy", "collision")],
            Case("A53-outside", "T5", source + "/E-A34", outside), Case("A53-open-audit", "T4", source + "/P11", audit_startup),
            Case("A53-queued-generated-seed-ea53", "T3", source + "/V11", generated)]


def oracle_controls() -> None:
    values = callers()
    check(len(values) == len(set(values)) and all(TOKEN.accepts(v) for v in values), "generated exact distinct caller domain")
    for mismatch in (False, True):
        image = audit_image(mismatch)
        image.closure()
        _, g = image.selected()
        audit = image.record(image.stream(g["requests"], {"name": "requests"})[0])
        equal(audit["caller_id"] != image.record(audit["content"])["caller_id"], mismatch, "only the selected caller join changes")
    equal(len(set(FAILURES)), 3 + 4 * 2, "complete C00b branch product")
