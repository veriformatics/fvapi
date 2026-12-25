"""E-A40 bounded preaccept analysis; no implementation-owned charge coefficient oracle."""

from __future__ import annotations

import copy
from types import SimpleNamespace
from typing import Any

from TestsU4.candidates import Candidates, Draft
from TestsU4.cases_diagnostic import profile
from TestsU4.cases_resources import batch_header, entropy_counts, selected, unchanged
from TestsU4.image import Image, Refusal, genesis_image
from TestsU4.model import State, World, captures, summary
from TestsU4.oracle import FOUNDER, INDEXES, MAX, canonical, codec_record, decode_canonical, genesis, id128, sha, target
from TestsU4.transport import Case, Failure, Harness, check, equal


def deep_candidate(world: Any, defect: str, depth: int = 64) -> tuple[Candidates, Draft]:
    facts = Candidates(world)
    draft = facts.draft(targets=[target("a", 1)])
    receipt = copy.deepcopy(world.oracle.supplied(draft.receipt))
    leaf = copy.deepcopy(world.oracle.supplied(receipt["evidence"]["root"]))
    if defect == "length":
        leaf["children"][0]["object"]["bytes"] += 1
    else:
        equal(defect, "graph", "named deep candidate defect")
    child = world.stage_record("history-node", leaf)
    # Locally valid nonroot unary nodes; their repeated level is a cross-object defect.
    for _ in range(depth):
        child = world.stage_record("history-node", {"caller_id": FOUNDER, "stream": leaf["stream"], "level": 1,
                "first": 1, "last": 1, "count": 1, "blocks": 1,
                "children": [{"first": 1, "last": 1, "count": 1, "blocks": 1, "object": child}]})
    receipt["evidence"]["root"] = child
    draft.receipt = world.stage_record("admission-receipt", receipt)
    draft.entry["admission"] = draft.receipt
    draft.record = world.stage_record("entry-revision", draft.entry)
    return facts, draft


def analysis_image(defect: str, depth: int) -> tuple[Image, dict[str, Any]]:
    image = genesis_image()
    previous = image.selected()[0]["generation"]
    buffers = SimpleNamespace(state=State(), stage_blob=image.put_blob, stage_record=image.put_record,
                              oracle=SimpleNamespace(supplied=image.record))
    _, draft = deep_candidate(buffers, defect, depth)
    content = image.put_record("request-content", {"caller_id": FOUNDER, "route": "admit", "body_mode": "json",
                  "captures": image.put_blob(captures()), "query": image.put_blob(b""), "body": image.put_blob(b"{}")})
    audit = image.put_record("request-record", {"caller_id": FOUNDER, "principal": "principal", "credential_id": "credential",
                 "scope": image.put_blob(b"scope"), "policy": image.put_blob(b"policy"), "route": "admit", "received_ms": 0,
                 "status": 200, "outcome": "admitted", "retention": "retained", "content": content})
    effect = {"caller_id": FOUNDER, "command": "admit", "operation": 1, "generation": 1,
              "request": audit, "entry": draft.record, "receipt": draft.receipt}
    generation = genesis()
    generation.update(number=1, previous=previous, last_operation=1, last_request=1, catalog_revision=1,
                      authority=image.history({"name": "authority"}, [effect]), requests=image.history({"name": "requests"}, [audit]))
    generation["views"] = {index: {"covered_operation": 0, "tail_count": 1, "tail_bytes": len(canonical(effect))} for index in INDEXES}
    image.select(generation)
    return image, image.record(draft.receipt)["evidence"]


def configure_open(w: World, budget: int, tag: int) -> None:
    config = profile(batch_retained_bytes=budget, batch_commands=1)
    config["entropy"]["ids"] = [{"bytes": id128(value)} for value in range(2, 1026)]
    config["entropy"]["instances"] = [{"bytes": id128(610000 + tag)}]
    config["entropy"]["temporaries"] = [{"bytes": id128(1000000 + tag * 2048 + offset)} for offset in range(1024)]
    w.session.send(config).ok()
    w.configuration = config
    w.oracle.ids = copy.deepcopy(config["entropy"]["ids"])
    w.oracle.position = 0
    equal(w.session.send({"op": "open"}).ok(), summary(w.state), "closed cleanup/refill opens the same selected authority")


def bounded_analysis(h: Harness, defect: str) -> None:
    with h.session() as session:
        w = World(session, configuration=profile(batch_commands=1))
        facts = Candidates(w)
        for record in facts.descriptors():
            w.batch([{"type": "provision", "caller_id": FOUNDER, "record": record}])
        w.batch([w.request(statement="selected seed", idempotency_key="analysis-seed")])
        w.close()
        configure_open(w, 1, 1)
        facts, draft = deep_candidate(w, defect)
        command = facts.admit(draft)
        before = selected(w)
        entropy = entropy_counts(w)
        ticket = id128(693001)
        check(len(canonical({"op": "enqueue", "ticket": ticket, "command": command, "blobs": []})) <= 16777216,
              "small active-budget refusal still has a fully fitting canonical transport envelope")
        for _ in range(3):
            session.send({"op": "enqueue", "ticket": ticket, "command": command}).err("busy", resource="batch_retained_bytes")
            session.send({"op": "completion", "ticket": ticket}).err("invalid")
            unchanged(w, before, entropy)
        probe = w.pin()
        session.send({"op": "release", "pin": probe}).ok()
        w.close()
        configure_open(w, MAX, 2)
        facts, draft = deep_candidate(w, defect)
        admitted_command = facts.admit(draft)
        equal(admitted_command, command, "same exact candidate graph/command across active-work profiles")
        following = w.request(statement="FIFO successor after analyzed graph", idempotency_key="analysis-successor")
        tickets = [ticket, id128(693000)]
        for ident, candidate in zip(tickets, [admitted_command, following], strict=True):
            equal(session.send({"op": "enqueue", "ticket": ident, "command": candidate}).header,
                  {"op": "enqueue", "decision": "pending", "ticket": ident, "blobs": []}, "sufficient headroom performs real bounded admission")
        equal(session.send({"op": "cancel", "ticket": ticket}).ok(), {"state": "detached_accepted"}, "accepted analysis ownership survives waiter detachment")
        expected_error = {"tag": "caller_reference"} if defect == "graph" else {"tag": "corrupt", "stage": defect}
        failed = {"ticket": ticket, "result": {"error": expected_error}}
        equal(session.send({"op": "drain"}).ok(), {"settled": [failed], "snapshot": summary(w.state)}, "admitted graph follows full canonical traversal, never late busy/stopped/rc70")
        equal(session.send({"op": "completion", "ticket": ticket}).ok(), failed, "canonical terminal error is stable")
        session.send({"op": "release-completion", "ticket": ticket}).ok()
        predicted, trial = batch_header(w.oracle, [following])
        success = {"ticket": tickets[1], "result": predicted["result"]["results"][0]}
        equal(session.send({"op": "drain"}).ok(), {"settled": [success], "snapshot": predicted["result"]["snapshot"]}, "ready FIFO successor progresses after error/analysis cleanup")
        equal(success["result"]["result"]["row"]["payload"]["id"], id128(2), "refusals/canonical error consume no semantic generated id")
        w.oracle = trial
        session.send({"op": "release-completion", "ticket": tickets[1]}).ok()
        equal(session.send({"op": "drain"}).ok(), {"settled": [], "snapshot": summary(w.state)}, "all accepted work releases its terminal ownership")
        image = selected(w).validate()
        equal(image["generation"]["catalog_revision"], 0, "invalid candidate never admits an entry")
        equal(image["projection"]["entries"], [], "an analyzed defect is not a successful smaller admission")
        w.close()


def cases() -> list[Case]:
    return [Case(f"A40-deep-analysis-active-refusal-headroom-FIFO-{defect}", "T3", "E-A40/E-A19/E-A21/P04/C21",
                 lambda h, d=defect: bounded_analysis(h, d)) for defect in ("graph", "length")]


def oracle_controls() -> None:
    for depth in (1, 16, 64, 128):
        for defect in ("graph", "length"):
            image, head = analysis_image(defect, depth)
            for path, raw in image.files.items():
                if path.startswith("records/"):
                    value = decode_canonical(raw)
                    equal(codec_record(raw, value["kind"], {"kind": value["kind"], "bytes": len(raw), "sha256": sha(raw)}),
                          {"ok": value["payload"]}, "deep graph records remain canonical/locally valid")
            if defect == "length":
                try:
                    image.closure()
                except Refusal as exc:
                    equal(exc.outcome, {"tag": "corrupt", "stage": "length"}, "deep canonical child length precedes the known outer graph defect")
                else:
                    raise Failure("deep canonical traversal skipped the wrong-length child")
            else:
                image.closure()
                try:
                    image.stream(head, {"name": "evidence", "entry": {"id": "synthetic", "revision": 1}})
                except Failure:
                    pass
                else:
                    raise Failure("locally valid deep cross-object graph unexpectedly satisfied history relations")
