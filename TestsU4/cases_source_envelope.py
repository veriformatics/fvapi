"""E-A54/E-A55: anticipated audits are not publication, future sources are not frozen."""

from __future__ import annotations

import copy
from typing import Any

from TestsU4.cases_diagnostic import NOOP, profile
from TestsU4.cases_queue import one_ticket
from TestsU4.cases_resources import batch_header, entropy_counts, selected, unchanged
from TestsU4.command_plan import batch_plan
from TestsU4.image import Image
from TestsU4.model import World, summary
from TestsU4.oracle import FOUNDER, MAX, blob, canonical, envelope, error, id128, local_valid, reference
from TestsU4.transport import Case, Harness, Session, check, equal, frame

T, U = id128(54102), id128(54101)
LIMIT = 64 * 1024 * 1024
BUSY = {"op": "enqueue", "decision": "error", "error": error("busy", resource="batch_retained_bytes"), "blobs": []}


def absence(s: Session, ticket: str) -> None:
    s.send({"op": "completion", "ticket": ticket}).err("invalid")
    s.send({"op": "cancel", "ticket": ticket}).err("invalid")


def settle(s: Session, tickets: list[str], normal: dict[str, Any]) -> None:
    expected = [{"ticket": t, "result": r} for t, r in zip(tickets, normal["results"], strict=True)]
    equal(s.send({"op": "drain"}).ok(), {"settled": expected, "snapshot": normal["snapshot"]}, "no late busy or lost FIFO prefix")
    for item in expected:
        equal(s.send({"op": "completion", "ticket": item["ticket"]}).ok(), item, "stable charged terminal variant")


def own_audit(h: Harness, backend: str, mode: str) -> None:
    with h.session(backend) as s:
        w = World(s, configuration=profile(batch_commands=1 if mode == "split" else 2))
        row = w.batch([w.miss({"spec_id": "resolve"})])[0]["result"]["row"]["payload"]
        first = w.update(row["id"], action="resolve", state="queued", resolved={"statement": "independent λ"})
        audit = w.oracle.audit(first, "resolve", 200, "row_updated")
        ref = reference("request-record", audit)
        first["resolved"]["request"] = ref
        second = w.update(row["id"], action="claim", state="being_proved", expected_revision=2,
                          resolved=copy.deepcopy(first["resolved"]))
        check(w.oracle.supplied(ref) is None, "no supplied audit: V04a generates these exact bytes")
        before, entropy = selected(w), entropy_counts(w)
        pin = w.pin()
        if mode == "apply":
            control, _ = batch_header(w.oracle, [first])
            normal = control["result"]
            equal(s.send({"op": "apply", "command": first}).ok(),
                  {"outcome": normal["results"][0], "snapshot": normal["snapshot"], "effects": normal["effects"]},
                  "exact proposal without installing the generated audit")
            unchanged(w, before, entropy)
            s.send({"op": "read-object", "pin": pin, "reference": ref}).err("caller_reference")
            w.batch([first])
        elif mode == "batch":
            w.batch([first, second])
        else:
            one_ticket(w, first, T)
            equal(s.send({"op": "cancel", "ticket": T}).ok(), {"state": "detached_accepted"}, "detached producer still precedes consumer")
            one_ticket(w, second, U)
            unchanged(w, before, entropy)
            s.send({"op": "read-object", "pin": pin, "reference": ref}).err("caller_reference")
            groups = [[(T, first)], [(U, second)]] if mode == "split" else [[(T, first), (U, second)]]
            for group in groups:
                normal, w.oracle = batch_header(w.oracle, [command for _, command in group])
                settle(s, [t for t, _ in group], normal["result"])
                w.effect_records.extend(normal["result"]["effects"])
        s.send({"op": "read-object", "pin": pin, "reference": ref}).err("caller_reference")
        s.send({"op": "release", "pin": pin}).ok()
        image = selected(w)
        equal(image.validate()["effects"], w.effect_records, "only actual serial successes select an audit")
        equal(image.read(ref), canonical(envelope("request-record", audit)), "exact anticipated own audit")
        equal(image.record(w.effect_records[-1]["row"])["resolved"], first["resolved"], "first resolution retained across real prefixes")
        w.close()


def descriptor(first: dict[str, Any], second: dict[str, Any]) -> dict[str, Any]:
    return {"caller_id": FOUNDER, "format": "synthetic.challenge.v1", "version": 1,
            "challenge": first, "expected_source": second, "snapshot_sha256": second["sha256"],
            "provenance": "founder_provisioned", "provisioned_ms": 0}


def command(p: dict[str, Any]) -> dict[str, Any]:
    return {"type": "provision", "caller_id": FOUNDER, "record": reference("challenge", p)}


def direct_error(w: World, cmd: dict[str, Any], stage: str) -> None:
    failed = {"error": error("corrupt", stage=stage)}
    base = {"snapshot": summary(w.state), "effects": []}
    if w.session.backend == "pure":
        equal(w.session.send({"op": "apply", "command": cmd}).ok(), {**base, "outcome": failed}, "reached direct source error")
    equal(w.session.send({"op": "batch", "commands": [cmd, NOOP]}).ok(),
          {**base, "results": [failed, {"result": {"tag": "noop"}}]}, "first actual read error; later sibling still executes")


def pending_source(h: Harness, backend: str, arrival: str) -> None:
    data = b"later immutable source\x00\xff" * 256
    p = descriptor(blob(data), blob(data))
    cmd = command(p)
    with h.session(backend) as s:
        w = World(s, configuration=profile(batch_retained_bytes=LIMIT))
        if arrival != "record":
            w.stage_record("challenge", p)
        before, entropy = selected(w), entropy_counts(w)
        direct_error(w, cmd, "node")
        if arrival == "record":
            # A missing record could open an uncertified closure; retry after staging it.
            req = {"op": "enqueue", "ticket": T, "command": cmd}
            equal(s.send({**req, "cancelled": True}).ok(), {"state": "cancelled_before_accept"}, "cancellation precedes analysis")
            for _ in range(2):
                equal(s.send(req).header, BUSY, "uncertified record has no accepted ticket")
                absence(s, T)
            equal(w.stage_record("challenge", p), cmd["record"], "same command, now with an explicit record source")
        one_ticket(w, cmd, T)
        if arrival != "never":
            equal(w.stage_blob(data), p["challenge"], "late availability remains legal after acceptance")
        unchanged(w, before, entropy)
        if arrival == "never":
            outcome = {"results": [{"error": error("corrupt", stage="node")}], "snapshot": summary(w.state)}
        else:
            outcome, w.oracle = batch_plan(w.oracle, [cmd])
        settle(s, [T], outcome)
        if arrival != "never":
            equal(selected(w).read(p["challenge"]), data, "selected exact source that did not exist at admission")
        else:
            unchanged(w, before, entropy)
        w.close()


def future_length(h: Harness, backend: str, variant: str) -> None:
    raw = b"matching bytes\x00\xff"
    small = blob(raw)
    # The first absent reference need not be the largest one, or remain absent.
    large = {**(blob(b"other sibling") if variant == "sibling" else small), "bytes": MAX}
    p = descriptor(large, small) if variant == "first" else descriptor(small, large)
    cmd = command(p)
    with h.session(backend) as s:
        w = World(s, configuration=profile(batch_retained_bytes=LIMIT))
        w.stage_record("challenge", p)
        before, entropy = selected(w), entropy_counts(w)
        direct_error(w, cmd, "node")
        req = {"op": "enqueue", "ticket": T, "command": cmd}
        equal(s.send(req).header, BUSY, "reached maximum asserted length cannot fit this finite active envelope")
        absence(s, T)
        unchanged(w, before, entropy)
        w.stage_blob(raw)
        if variant == "sibling":
            direct_error(w, cmd, "node")
            equal(s.send(req).header, BUSY, "supplying the first source does not certify a still-absent sibling")
            absence(s, T)
            w.stage_blob(b"other sibling")
        # No payload or loan is needed merely to compare the already-staged length.
        direct_error(w, cmd, "length")
        one_ticket(w, cmd, T)
        outcome = {"results": [{"error": error("corrupt", stage="length")}], "snapshot": summary(w.state)}
        settle(s, [T], outcome)
        unchanged(w, before, entropy)
        good = descriptor(small, small)
        w.stage_record("challenge", good)
        w.batch([command(good)])
        equal(selected(w).read(small), raw, "same backing remains usable under exact lengths")
        w.close()


def priorities(h: Harness, variant: str) -> None:
    with h.session("pure") as s:
        limits = profile(queue_commands=1, batch_commands=1, batch_retained_bytes=LIMIT)
        if variant == "driver":
            limits["limits"]["reply_bytes"] = 1
        w = World(s, configuration=limits)
        ref = blob(b"unseen")
        p = descriptor(ref, {**ref, "bytes": MAX})
        w.stage_record("challenge", p)
        req = {"op": "enqueue", "ticket": U, "command": command(p)}
        equal(s.send({**req, "cancelled": True}).ok(), {"state": "cancelled_before_accept"}, "earlier cancellation")
        if variant == "driver":
            equal(s.send(req).header, BUSY, "E-A63 active fit precedes the configured reply arena")
            absence(s, U)
            s.send({**req, "command": NOOP}).err("busy", resource="driver_reply")
            absence(s, U)
        else:
            one_ticket(w, NOOP, T)
            if variant == "usage":
                s.misuse(frame({**req, "ticket": T}))
                s.finish(assert_rc=False)
                return
            equal(s.send(req).header, BUSY, "active fit before later queue capacity")
            absence(s, U)
            s.send({**req, "command": NOOP}).err("busy", resource="queue_commands")
            settle(s, [T], {"results": [{"result": {"tag": "noop"}}], "snapshot": summary(w.state)})
        w.close()


def reopen(w: World, limit: int, *, slots: int = 2) -> None:
    w.close()
    settings = profile(batch_retained_bytes=limit, batch_commands=1, queue_commands=slots)
    settings["entropy"]["instances"] = [{"bytes": id128(555000 + w.session.instance_epoch)}]
    w.session.send(settings).ok()
    equal(w.session.send({"op": "open"}).ok(), summary(w.state), "same actual selected base under a fresh profile")


def no_effect(w: World, ticket: str, outcome: dict[str, Any]) -> None:
    settle(w.session, [ticket], {"snapshot": summary(w.state), "results": [{"result": outcome}]})


def resident(h: Harness) -> None:
    with h.session() as s:
        w = World(s, configuration=profile(batch_commands=1))
        backing = w.stage_blob(b"shared resident bytes" * 4096)
        p = descriptor(backing, backing)
        ref = w.stage_record("challenge", p)
        cmd = command(p)
        w.batch([cmd])
        exact = {"tag": "provisioned", "record": ref}
        request = {"op": "enqueue", "ticket": U, "command": cmd}

        def fits(limit: int) -> bool:
            reopen(w, limit)
            reply = s.send(request)
            if reply.header["decision"] == "pending":
                no_effect(w, U, exact)
                return True
            equal(reply.header, BUSY, "head admission isolates only active fit")
            absence(s, U)
            return False

        # E-A19 leaves coefficients to the owner; calibrate B for a head
        # naming one already-selected backing twice, not from its wire size.
        low, high = 1, LIMIT
        check(fits(high), "ordinary selected C09 fits with ample resources")
        while low < high:
            mid = (low + high) // 2
            if fits(mid):
                high = mid
            else:
                low = mid + 1
        check(low > 1 and not fits(low - 1) and fits(low), "isolated adjacent head thresholds")
        s.measurements["E-A55-head"] = low
        for slots in (1, 2):
            reopen(w, low, slots=slots)
            one_ticket(w, NOOP, T)
            equal(s.send(request).header, BUSY, "no enqueue-time residency discount after an accepted predecessor")
            absence(s, U)
            equal(s.send({"op": "cancel", "ticket": T}).ok(), {"state": "detached_accepted"}, "waiter detached, not terminal")
            equal(s.send(request).header, BUSY, "detachment does not restore that discount")
            absence(s, U)
            no_effect(w, T, {"tag": "noop"})
            one_ticket(w, cmd, U)
            no_effect(w, U, exact)
            equal(s.send({"op": "completion", "ticket": T}).ok(), {"ticket": T, "result": {"result": {"tag": "noop"}}},
                  "terminal ownership retained but not a semantic predecessor")
        # Larger active envelope, same predecessor. Charge and execute the two
        # individually fitting prefixes on their actual installed bases.
        reopen(w, LIMIT)
        one_ticket(w, NOOP, T)
        one_ticket(w, cmd, U)
        no_effect(w, T, {"tag": "noop"})
        no_effect(w, U, exact)
        equal(selected(w).validate()["effects"], w.effect_records, "no duplicate provisioning or hidden publication")
        w.close()


def visibility(h: Harness, backend: str) -> None:
    with h.session(backend) as s:
        w = World(s, configuration=profile())
        row = w.batch([w.miss({"spec_id": "view"})])[0]["result"]["row"]["payload"]
        producer = w.update(row["id"], action="resolve", state="queued", resolved={"statement": "first"})
        audit = w.oracle.audit(producer, "resolve", 200, "row_updated")
        ref = reference("request-record", audit)
        producer["resolved"]["request"] = ref
        # P04 keys by namespace/digest, not asserted kind. The same raw load
        # distinguishes absent bytes from an available P11 with the wrong kind.
        probe = {"type": "provision", "caller_id": FOUNDER, "record": {**ref, "kind": "challenge"}}
        normal, trial = batch_header(w.oracle, [producer])
        expected = normal["result"]
        expected["results"].insert(0, {"error": error("corrupt", stage="node")})
        equal(s.send({"op": "batch", "commands": [probe, producer]}).ok(), expected,
              "an admission view containing the future audit is not the earlier command's source")
        w.oracle = trial
        equal(selected(w).record(ref), audit, "the producer alone actually selected the anticipated audit")
        direct_error(w, probe, "expected_kind")
        w.close()


def uncertified(h: Harness, backend: str) -> None:
    with h.session(backend) as s:
        w = World(s, configuration=profile(batch_commands=1, batch_retained_bytes=LIMIT))
        producer = w.request(statement="future source")
        ref = reference("request-record", w.oracle.audit(producer, "request", 202, "queued"))
        probe = {"type": "provision", "caller_id": FOUNDER, "record": {**ref, "kind": "challenge"}}
        one_ticket(w, producer, T)
        reply = s.send({"op": "enqueue", "ticket": U, "command": probe})
        # E-A54 permits a stronger analyzer to certify predecessor-generated
        # non-resolution records. Its acceptance still owes the terminal result.
        admitted = reply.header["decision"] == "pending"
        if admitted:
            equal(reply.header, {"op": "enqueue", "decision": "pending", "ticket": U, "blobs": []}, "actual ticket")
        else:
            equal(reply.header, BUSY, "unbounded future record closure gets the preaccept active-work refusal")
            absence(s, U)
        s.measurements["predecessor_certified"] = admitted
        normal, w.oracle = batch_header(w.oracle, [producer])
        settle(s, [T], normal["result"])
        if not admitted:
            one_ticket(w, probe, U)
        settle(s, [U], {"results": [{"error": error("corrupt", stage="expected_kind")}], "snapshot": summary(w.state)})
        equal(selected(w).validate()["effects"], normal["result"]["effects"], "predecessor alone installs a root")
        w.close()


def instance(h: Harness) -> None:
    # The first prefix installs a generation. The second references the same
    # newly selected key, so its exact-existing decision uses a newer base.
    with h.session() as s:
        w = World(s, configuration=profile(batch_commands=1))
        data = w.stage_blob(b"freshly selected candidate")
        p = descriptor(data, data)
        ref = w.stage_record("challenge", p)
        cmd = command(p)
        old = w.pin()
        one_ticket(w, cmd, T)
        one_ticket(w, cmd, U)
        s.send(w.configuration).err("invalid")
        s.send({"op": "init", "store_id": id128(77), "founder": "different"}).err("exists")
        for op in ("open", "recover"):
            equal(s.send({"op": op}).header["decision"], "error", "no second instance may install a root before the FIFO")
        nodes, bodies = Image(files={"LOCK": b""}).nodes()
        equal(s.send({"op": "import", "nodes": nodes, "acknowledgments": []}, bodies).header["decision"], "error",
              "a fixture cannot replace an existing open root")
        s.send({"op": "batch", "commands": [cmd]}).err("busy", resource="queue_pending")
        s.send({"op": "read-object", "pin": old, "reference": ref}).err("caller_reference")
        for ticket in (T, U):
            normal, w.oracle = batch_plan(w.oracle, [cmd])
            settle(s, [ticket], normal)
            equal(w.state.operation, 1, "one installation; the later prefix sees the first command as selected")
            s.send({"op": "read-object", "pin": old, "reference": ref}).err("caller_reference")
            current = w.pin()
            equal(w.object(current, ref), canonical(envelope("challenge", p)), "the actual current descriptor is selected")
            s.send({"op": "release", "pin": current}).ok()
        s.send({"op": "release", "pin": old}).ok()
        w.close()


def cases() -> list[Case]:
    source = "E-A54/E-A40/E-A48/V04a"
    out = [Case(f"A54-own-{b}-{m}", "T3", source + "/E-A33", lambda h, b=b, m=m: own_audit(h, b, m))
           for b, modes in (("pure", ("apply", "batch", "joint", "split")), ("model", ("batch", "joint", "split"))) for m in modes]
    for backend in ("pure", "model"):
        out.append(Case(f"A54-visibility-{backend}", "T3", source + "/P04", lambda h, b=backend: visibility(h, b)))
        out.append(Case(f"A54-predecessor-{backend}", "T3", source + "/P04", lambda h, b=backend: uncertified(h, b)))
        out.extend(Case(f"A54-arrival-{backend}-{v}", "T3", source,
                        lambda h, b=backend, v=v: pending_source(h, b, v)) for v in ("record", "blob", "never"))
        out.extend(Case(f"A54-future-{backend}-{v}", "T3", source,
                        lambda h, b=backend, v=v: future_length(h, b, v)) for v in ("first", "last", "sibling"))
    out.extend(Case(f"A54-priority-{v}", "T5" if v == "usage" else "T3", source + "/E-A55",
                    lambda h, v=v: priorities(h, v)) for v in ("usage", "driver", "queue"))
    out.append(Case("A55-instance-serialization", "T3", "E-A55/E-A34/C20/V03/V08", instance))
    out.append(Case("A55-head-detached-terminal-fit", "T3", "E-A55/E-A19/E-A40/C21", resident, slow=True))
    return out


def oracle_controls() -> None:
    sample = b"bounded source"
    raw = blob(sample)
    for asserted in (0, len(sample) - 1, len(sample), len(sample) + 1, MAX):
        other = {**raw, "bytes": asserted}
        for a, b in ((other, raw), (raw, other)):
            p = descriptor(a, b)
            check(local_valid("challenge", p), "one physical key may have contradictory but locally valid references")
            refs = [p["challenge"], p["expected_source"]]
            equal(len({Image().path(ref) for ref in refs}), 1, "payload assertions do not distinguish physical addresses")
            equal(max(ref["bytes"] for ref in refs), max(asserted, len(sample)), "both occurrence orders see the larger length")
            equal(len(sample) == asserted, a == b, "matching exact bytes is the positive control")
