"""E-A39 canonical three-generation miss histories; only the illegal prefix differs."""

from __future__ import annotations

import copy
from typing import Any

from TestsU4.image import Image, genesis_image
from TestsU4.model import captures
from TestsU4.oracle import FOUNDER, INDEXES, STORE_ID, canonical, empty_head, genesis, id128


def history(image: Image, name: str, effects: list[dict[str, Any]], member: str | None = None) -> dict[str, Any]:
    stream = {"name": name}
    edges = []
    ordinal = 0
    for effect in effects:
        if member is not None and member not in effect:
            continue
        ordinal += 1
        item = effect if member is None else effect[member]
        segment = image.put_record("segment", {"caller_id": FOUNDER, "stream": stream, "generation": effect["generation"],
                                               "first": ordinal, "last": ordinal, "count": 1, "items": [item]})
        edges.append({"first": ordinal, "last": ordinal, "count": 1, "blocks": 1, "object": segment})
    if not edges:
        return empty_head()
    root = image.put_record("history-node", {"caller_id": FOUNDER, "stream": stream, "level": 0,
                                            "first": 1, "last": ordinal, "count": ordinal, "blocks": len(edges), "children": edges})
    return {"count": ordinal, "blocks": len(edges), "level": 0, "root": root}


def miss_prefix_image(*, illegal: bool, first_keys: dict[str, str] | None = None, second_keys: dict[str, str] | None = None,
                      second_caller: str = FOUNDER) -> tuple[Image, list[dict[str, Any]], dict[str, Any]]:
    image = genesis_image()
    previous = image.selected()[0]["generation"]
    scope = image.put_blob(b"synthetic received scope")
    policy = image.put_blob(b"synthetic received policy")
    keys = copy.deepcopy(first_keys if first_keys is not None else {"spec_id": "prefix"})
    other_keys = copy.deepcopy(second_keys if second_keys is not None else keys)
    first_id, second_id = id128(1), id128(3)
    rows: dict[str, dict[str, Any]] = {}

    def audit(route: str, operation: int, body: dict[str, Any], row: str | None = None, *, caller: str = FOUNDER) -> dict[str, Any]:
        content = image.put_record("request-content", {"caller_id": caller, "route": route, "body_mode": "json",
                 "captures": image.put_blob(captures({"id": row} if row else {})), "query": image.put_blob(b""),
                 "body": image.put_blob(canonical(body))})
        return image.put_record("request-record", {"caller_id": caller, "principal": caller + ".principal", "credential_id": "credential",
                 "scope": scope, "policy": policy, "route": route, "received_ms": operation,
                 "status": 404 if route == "lookup" else 200, "outcome": "miss" if route == "lookup" else "row_updated",
                 "retention": "retained", "content": content})

    def miss(row_id: str, answer_id: str, operation: int, *, caller: str = FOUNDER,
             lookup_keys: dict[str, str] | None = None) -> dict[str, Any]:
        actual_keys = keys if lookup_keys is None else lookup_keys
        request = audit("lookup", operation, actual_keys, caller=caller)
        origin = image.put_record("row-origin", {"caller_id": caller, "id": row_id, "origin": "miss", "keys": actual_keys,
                                                 "created_ms": operation, "request": request})
        payload = {"caller_id": caller, "id": row_id, "revision": 1, "origin": origin, "state": "queued", "count": 1,
                   "attempts": empty_head(), "attempt_count": 0, "attempt_events": 0, "seq": operation, "updated_ms": operation}
        rows[row_id] = payload
        row_ref = image.put_record("row-revision", payload)
        answer = image.put_record("answer", {"caller_id": caller, "id": answer_id, "at_ms": operation, "request": request,
                  "basis": {"store_id": STORE_ID, "generation": operation - 1, "operation": operation - 1,
                            "decision_operation": operation - 1, "catalog_revision": 0},
                  "result": {"operation": "lookup", "keys": actual_keys, "outcome": "miss"}})
        return {"caller_id": caller, "operation": operation, "generation": operation, "command": "lookup-miss-new",
                "request": request, "origin": origin, "row": row_ref, "answer": answer}

    def close(operation: int) -> dict[str, Any]:
        request = audit("decline", operation, {"reason": "closed"}, first_id)
        payload = {**copy.deepcopy(rows[first_id]), "revision": 2, "state": "declined", "reason": "closed",
                   "seq": operation, "updated_ms": operation}
        rows[first_id] = payload
        return {"caller_id": FOUNDER, "operation": operation, "generation": operation, "command": "row-update",
                "request": request, "row": image.put_record("row-revision", payload)}

    effects = [miss(first_id, id128(2), 1)]
    if illegal:
        effects.extend([miss(second_id, id128(4), 2, caller=second_caller, lookup_keys=other_keys), close(3)])
    else:
        effects.extend([close(2), miss(second_id, id128(4), 3, caller=second_caller, lookup_keys=other_keys)])
    for count in range(1, 4):
        prefix = effects[:count]
        generation = genesis()
        generation.update(number=count, previous=previous, last_operation=count, last_request=count,
                          last_answer=sum("answer" in effect for effect in prefix), last_change_seq=count, created_ms=count,
                          authority=history(image, "authority", prefix), requests=history(image, "requests", prefix, "request"),
                          answers=history(image, "answers", prefix, "answer"), changes=history(image, "changes", prefix, "row"))
        generation["views"] = {index: {"covered_operation": 0, "tail_count": count,
                                      "tail_bytes": sum(len(canonical(effect)) for effect in prefix)} for index in INDEXES}
        previous = image.select(generation)
    final = {"caller_id": second_caller, "keys": other_keys, "id": second_id, "record": image.put_record("row-revision", rows[second_id])}
    return image, effects, final
