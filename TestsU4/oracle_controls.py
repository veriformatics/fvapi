"""Positive/negative controls for the test-owned K01 observation and authority oracles."""

from __future__ import annotations

from typing import Any

from TestsU4.candidates import Candidates, assert_identities
from TestsU4.image import genesis_image
from TestsU4.model import State
from TestsU4.oracle import FOUNDER, INDEXES, canonical, genesis, local_valid
from TestsU4.request_fixture import profile_image, request_image
from TestsU4.transport import Failure, check, equal


def run() -> None:
    image, generation, _ = request_image()
    before = image.validate()
    equal(len(before["projection"]["rows"]), 1, "independent request fixture retains row")
    equal(len(before["projection"]["idempotency"]), 1, "independent request fixture retains binding")
    checkpoint = image.put_record("index-checkpoint", {
        "caller_id": "founder", "index": "rows", "source": {"operation": 1, "authority": generation["authority"]},
        "chunks": {"count": 0, "blocks": 0},
    })
    generation["views"]["rows"] = {"checkpoint": checkpoint, "covered_operation": 1, "tail_count": 0, "tail_bytes": 0}
    image.select(generation)
    try:
        image.validate()
    except Failure as exc:
        check("checkpoint" in str(exc), "independent authority oracle detects an omitted candidate binding")
    else:
        raise Failure("oracle accepted omitted authoritative row")
    candidate_graph_controls()
    for variation in (None, "raw-pretty"):
        profile_image(variation)[0].validate()
    for variation in ("build-label", "build-binary", "runtime", "comparator-executable", "comparator-source", "targets",
                      "targets-extra", "targets-noncanonical", "execution-profile", "execution-extra", "execution-noncanonical", "raw-id", "raw-version"):
        try:
            profile_image(variation)[0].validate()
        except Failure:
            pass
        else:
            raise Failure(f"oracle accepted profile identity substitution {variation}")


def candidate_graph_controls() -> None:
    class Memory:
        def __init__(self) -> None:
            self.image = genesis_image()
            self.state = State()

        def stage_blob(self, data: bytes) -> dict[str, Any]:
            return self.image.put_blob(data)

        def stage_record(self, kind: str, payload: dict[str, Any]) -> dict[str, Any]:
            check(local_valid(kind, payload), f"synthetic candidate has valid local {kind} schema")
            return self.image.put_record(kind, payload)
    memory = Memory()
    facts = Candidates(memory)
    profile, challenge = facts.descriptors()
    assert_identities(memory.image, profile)
    provisions = [
        {"operation": 1, "generation": 1, "command": "provision", "caller_id": FOUNDER, "descriptor": profile},
        {"operation": 2, "generation": 1, "command": "provision", "caller_id": FOUNDER, "descriptor": challenge},
    ]
    g1 = genesis()
    g1.update(number=1, previous=memory.image.selected()[0]["generation"], last_operation=2,
              authority=memory.image.history({"name": "authority"}, provisions))
    g1["views"] = {index: {"covered_operation": 0, "tail_count": 2,
                            "tail_bytes": sum(len(canonical(effect)) for effect in provisions)} for index in INDEXES}
    memory.image.select(g1)
    memory.state.generation = 1
    memory.state.operation = 2
    memory.state.effects = provisions
    draft = facts.draft()
    empty = memory.stage_blob(b"")
    body = memory.stage_blob(b"opaque original admission body")
    content = memory.stage_record("request-content", {"caller_id": FOUNDER, "route": "admit", "body_mode": "json",
                                                       "captures": empty, "query": empty, "body": body})
    audit = memory.stage_record("request-record", {"caller_id": FOUNDER, "principal": "principal", "credential_id": "credential",
                                                    "scope": empty, "policy": empty, "route": "admit", "received_ms": 0,
                                                    "status": 200, "outcome": "admitted", "retention": "retained", "content": content})
    effects = [*provisions, {"operation": 3, "generation": 2, "command": "admit", "caller_id": FOUNDER,
                             "request": audit, "entry": draft.record, "receipt": draft.receipt}]
    previous = memory.image.selected()[0]["generation"]
    g = genesis()
    g.update(number=2, previous=previous, last_operation=3, last_request=1, catalog_revision=1,
             authority=memory.image.history({"name": "authority"}, effects),
             requests=memory.image.history({"name": "requests"}, [audit], generation=2))
    g["views"] = {index: {"covered_operation": 0, "tail_count": 3,
                           "tail_bytes": sum(len(canonical(effect)) for effect in effects)} for index in INDEXES}
    memory.image.select(g)
    result = memory.image.validate()
    equal(len(result["projection"]["entries"]), 1, "synthetic complete admission graph authority")
    evidence = memory.image.record(draft.receipt)["evidence"]
    refs = memory.image.stream(evidence, {"name": "evidence", "entry": {"id": "synthetic", "revision": 1}})
    equal(refs, draft.evidence, "independent admission evidence stream completeness")
