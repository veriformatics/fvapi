#!/usr/bin/env python3
"""C01 receipt timestamps are audit metadata; only new rows need created≤updated."""

from __future__ import annotations

import copy
import json
import runpy
from pathlib import Path

Session = runpy.run_path(str(Path(__file__).with_name("handoff-smoke.py")))["Session"]


def main() -> None:
    session = Session("pure")
    try:
        command: dict = {**session.setup(batch_commands=1024), "idempotency_key": "receipt"}

        def batch(value: dict) -> dict:
            reply, _ = session.send({"op": "batch", "commands": [value]})
            assert reply["decision"] == "ok", reply
            return reply["result"]

        first = batch(command)
        row = first["results"][0]["result"]["row"]
        snapshot = first["snapshot"]
        checks = 1
        for index, (clock, received) in enumerate(((0, 10), (20, 20), (20, 5), (1, 30)), 1):
            clocked, _ = session.send({"op": "clock", "clock_ms": clock, "monotonic_ms": index})
            assert clocked["decision"] == "ok", clocked
            replay = copy.deepcopy(command)
            replay["context"]["received_ms"] = received
            result = batch(replay)
            assert result["results"] == [{"result": {"tag": "replay", "row": row}}], result
            expected = {**snapshot, "generation": snapshot["generation"] + 1,
                        "last_operation": snapshot["last_operation"] + 1,
                        "last_request": snapshot["last_request"] + 1}
            assert result["snapshot"] == expected, result
            assert len(result["effects"]) == 1 and result["effects"][0]["command"] == "request-replay"
            pin = f"{1000 + index:032x}"
            assert session.send({"op": "pin", "pin": pin})[0]["decision"] == "ok"
            audit, bodies = session.send({"op": "read-object", "pin": pin,
                                         "reference": result["effects"][0]["request"]})
            assert json.loads(bodies[audit["result"]["data"]])["payload"]["received_ms"] == received
            assert session.send({"op": "release", "pin": pin})[0]["decision"] == "ok"
            snapshot = result["snapshot"]
            checks += 1

        for changed, tag in (("intent", "idempotency_mismatch"), ("new-row", "invalid"),
                             ("scalar", "invalid")):
            value = copy.deepcopy(command)
            value["context"]["received_ms"] = 50
            if changed == "intent":
                value["statement"] = "different otherwise-valid request"
            elif changed == "new-row":
                value["idempotency_key"] = "not-yet-bound"
            else:
                value["context"]["received_ms"] = -1
            result = batch(value)
            assert result["results"] == [{"error": {"tag": tag}}], result
            assert result["snapshot"] == snapshot and result["effects"] == [], result
            checks += 1

        fresh = copy.deepcopy(command)
        fresh["idempotency_key"] = "fresh-valid"
        fresh["context"]["received_ms"] = 1
        result = batch(fresh)
        created = result["results"][0]["result"]["row"]["payload"]
        assert created["id"] == f"{2:032x}" and created["count"] == 1, result
        assert result["snapshot"]["last_change_seq"] == 2, result
        commands = [{**command, "context": {**command["context"], "received_ms": 100 + index}}
                    for index in range(1024)]
        bulk, _ = session.send({"op": "batch", "commands": commands})
        assert bulk["decision"] == "ok", bulk
        assert bulk["result"]["results"] == [{"result": {"tag": "replay", "row": row}}] * 1024
        expected = {**result["snapshot"], "generation": result["snapshot"]["generation"] + 1,
                    "last_operation": result["snapshot"]["last_operation"] + 1024,
                    "last_request": result["snapshot"]["last_request"] + 1024}
        assert bulk["result"]["snapshot"] == expected, bulk["result"]["snapshot"]
        assert len(bulk["result"]["effects"]) == 1024
        assert session.send({"op": "close"})[0]["decision"] == "ok"
        print(f"store replay time: {checks + 1025} decisions, {session.finish()} frames PASS")
    finally:
        if session.process.poll() is None:
            session.process.kill()
            session.process.wait(timeout=30)


if __name__ == "__main__":
    main()
