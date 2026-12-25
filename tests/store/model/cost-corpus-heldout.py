#!/usr/bin/env python3
"""E-A40 held-out record corpus: a second store image from flows the putRecord twin was never fitted
to (blind `TestsU4.model.World`, used read-only): requests (unicode, escapes, long), a miss per key,
a coalesced repeat, claim/release/decline updates and a resolved miss, then `export`; every regular
file written under OUT at its store path; prints the file count. argv: DRIVER OUT [BLIND_DIR]."""

from __future__ import annotations

import importlib
import sys
from pathlib import Path

driver, out = Path(sys.argv[1]), Path(sys.argv[2])
# The blind suite lives outside this tree until U4A close: load it by path, never by static import.
sys.path.insert(0, sys.argv[3] if len(sys.argv) > 3 else ".lake/blind")
World = importlib.import_module("TestsU4.model").World
canonical = importlib.import_module("TestsU4.oracle").canonical
configure = importlib.import_module("TestsU4.oracle").configure
Harness = importlib.import_module("TestsU4.transport").Harness

STATEMENTS = ["théorème : ∀ n : Nat, n + 0 = n", 'a\r\nb\t"quoted" \\ back', "😀 " * 200,
              "x" * 4096, "example : 1 + 1 = 2 := rfl"]
KEYS = [{"artifact_sha256": "a" * 64}, {"spec_id": "spec.held-out"},
        {"statement_digest": "sd1:" + "b" * 64}]


def row(result: dict) -> dict:
    return result["result"]["row"]["payload"]


def main() -> int:
    with Harness(driver, timeout=600.0).session() as session:
        w = World(session, configuration=configure())
        rows = [row(r) for r in w.batch([w.request(statement=s) for s in STATEMENTS])]
        w.batch([w.miss(keys) for keys in KEYS])
        missed = row(w.batch([w.miss(KEYS[0])])[0])
        w.batch([w.update(rows[0]["id"], action="claim", state="being_proved")])
        w.batch([w.update(rows[0]["id"], action="release", state="queued")])
        w.batch([w.update(rows[1]["id"], action="decline", state="declined", reason="held out")])
        statement = "resolved λ\r\nstatement"
        context = w.context("resolve", canonical({"statement": statement}),
                            route_captures={"id": missed["id"]})
        command = {"type": "row-update", "context": context, "row": missed["id"],
                   "expected_revision": missed["revision"], "action": "resolve", "state": "queued"}
        audit = w.stage_record("request-record", w.oracle.audit(command, "resolve", 200, "row_updated"))
        command["resolved"] = {"statement": statement, "request": audit}
        w.batch([command])
        reply = session.send({"op": "export"})
        count = 0
        for node in reply.ok()["fixture"]["nodes"]:
            if node["kind"] != "regular":
                continue
            target = out / node["path"].lstrip("/")
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(reply.bodies[node["data"]])
            count += 1
    print(f"cost-corpus-heldout: {count} files under {out}")
    return 0 if count else 1


if __name__ == "__main__":
    sys.exit(main())
