"""C01 single-request selected image, assembled from frozen bytes/relations only."""

from __future__ import annotations

from typing import Any

from TestsU4.image import Image, genesis_image
from TestsU4.model import captures
from TestsU4.oracle import FOUNDER, INDEXES, canonical, empty_head, genesis, id128


def request_image() -> tuple[Image, dict[str, Any], dict[str, Any]]:
    image = genesis_image()
    previous = image.selected()[0]["generation"]
    scope = image.put_blob(b"synthetic received scope")
    policy = image.put_blob(b"synthetic received policy")
    content = image.put_record("request-content", {
        "caller_id": FOUNDER, "route": "request", "body_mode": "json",
        "captures": image.put_blob(captures()), "query": image.put_blob(b""),
        "body": image.put_blob(canonical({"statement": "synthetic challenge", "idempotency_key": "key"})),
    })
    audit = image.put_record("request-record", {
        "caller_id": FOUNDER, "principal": "principal", "credential_id": "credential", "scope": scope,
        "policy": policy, "route": "request", "received_ms": 0, "status": 202, "outcome": "queued",
        "retention": "retained", "content": content,
    })
    origin = image.put_record("row-origin", {
        "caller_id": FOUNDER, "id": id128(1), "origin": "request", "keys": {}, "created_ms": 0,
        "request": audit, "statement": "synthetic challenge", "idempotency_key": "key",
    })
    row = image.put_record("row-revision", {
        "caller_id": FOUNDER, "id": id128(1), "revision": 1, "origin": origin, "state": "queued", "count": 1,
        "attempts": empty_head(), "attempt_count": 0, "attempt_events": 0, "seq": 1, "updated_ms": 0,
    })
    effect = {"operation": 1, "generation": 1, "command": "request-created", "caller_id": FOUNDER,
              "request": audit, "origin": origin, "row": row}
    g = genesis()
    g.update(number=1, previous=previous, last_operation=1, last_request=1, last_change_seq=1,
             authority=image.history({"name": "authority"}, [effect]), requests=image.history({"name": "requests"}, [audit]),
             changes=image.history({"name": "changes"}, [row]))
    g["views"] = {index: {"covered_operation": 0, "tail_count": 1, "tail_bytes": len(canonical(effect))} for index in INDEXES}
    image.select(g)
    return image, g, row


def profile_image(variation: str | None = None) -> tuple[Image, dict[str, Any]]:
    import json
    from types import SimpleNamespace

    from TestsU4.candidates import Candidates
    from TestsU4.model import State
    from TestsU4.oracle import decode_canonical, decode_json, local_valid
    from TestsU4.transport import check

    image = genesis_image()
    previous = image.selected()[0]["generation"]
    buffers = SimpleNamespace(state=State(), stage_blob=image.put_blob, stage_record=image.put_record)
    facts = Candidates(buffers)
    profile, _ = facts.descriptors()
    p = image.record(profile)
    if variation == "build-label":
        p["build"]["label"] = "different-build"
    elif variation == "build-binary":
        p["build"]["binary"] = image.put_blob(b"different exact service binary")
    elif variation == "runtime":
        p["build"]["runtime"] = image.put_blob(b"different exact runtime manifest")
    elif variation in ("comparator-executable", "comparator-source"):
        field = "executable" if variation.endswith("executable") else "source"
        p["comparator"][field] = image.put_blob(b"different comparator identity")
    elif variation in ("targets", "targets-extra", "targets-noncanonical"):
        value = decode_canonical(image.read(p["comparator"]["targets"]["blob"]))
        if variation == "targets":
            value["targets"] = value["targets"][1:]
        elif variation == "targets-extra":
            value["unexpected"] = 0
        data = canonical(value) + (b"\n" if variation == "targets-noncanonical" else b"")
        p["comparator"]["targets"]["blob"] = image.put_blob(data)
    elif variation in ("execution-profile", "execution-extra", "execution-noncanonical"):
        value = decode_canonical(image.read(p["execution"]["blob"]))
        if variation == "execution-profile":
            value["profile_id"] = "sha256:" + "f" * 64
        elif variation == "execution-extra":
            value["unexpected"] = 0
        data = canonical(value) + (b"\n" if variation == "execution-noncanonical" else b"")
        p["execution"]["blob"] = image.put_blob(data)
    elif variation in ("raw-id", "raw-version", "raw-pretty"):
        value = decode_json(image.read(p["profile"]["blob"]))
        if variation == "raw-id":
            value["id"] = "sha256:" + "f" * 64
        elif variation == "raw-version":
            value["version"] = 1
        data = json.dumps(value, indent=2, ensure_ascii=False).encode() if variation == "raw-pretty" else canonical(value)
        p["profile"]["blob"] = image.put_blob(data)
    else:
        check(variation is None, "named profile fixture variation")
    check(local_valid("verification-profile", p), "profile variation keeps exact outer local schema")
    profile = image.put_record("verification-profile", p)
    effect = {"operation": 1, "generation": 1, "command": "provision", "caller_id": FOUNDER, "descriptor": profile}
    g = genesis()
    g.update(number=1, previous=previous, last_operation=1, authority=image.history({"name": "authority"}, [effect]))
    g["views"] = {index: {"covered_operation": 0, "tail_count": 1, "tail_bytes": len(canonical(effect))} for index in INDEXES}
    image.select(g)
    return image, profile
