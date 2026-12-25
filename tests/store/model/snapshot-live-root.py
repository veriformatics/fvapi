#!/usr/bin/env python3
"""A continuation keeps its captured root even after the model writer publishes another root."""

from __future__ import annotations

import runpy
from pathlib import Path

Session = runpy.run_path(str(Path(__file__).with_name("handoff-smoke.py")))["Session"]


def main() -> None:
    session = Session()
    try:
        command = session.setup()
        first, _ = session.send({"op": "batch", "commands": [command, command]})
        captured = first["result"]["snapshot"]
        session.send({"op": "pin", "pin": "a" * 32})
        page, _ = session.send({"op": "page", "pin": "a" * 32, "collection": "rows",
            "caller": "founder", "filter": {}, "limit": 1, "byte_budget": 1048576})
        token = page["result"]["next_cursor"]
        changed, _ = session.send({"op": "batch", "commands": [command]})
        assert changed["result"]["snapshot"]["generation"] == captured["generation"] + 1
        continuation, _ = session.send({"op": "page", "cursor": token, "collection": "rows",
            "caller": "founder", "filter": {}, "limit": 1, "byte_budget": 1048576})
        body = continuation["result"]
        assert body["snapshot"] == captured, ("snapshot-live-root", body, captured)
        assert body["total"] == 2 and len(body["items"]) == 1 and "next_cursor" not in body, body
        session.send({"op": "close"})
        print(f"store snapshot live root: {session.finish()} frames PASS")
    finally:
        if session.process.poll() is None:
            session.process.kill()
            session.process.wait()


if __name__ == "__main__":
    main()
