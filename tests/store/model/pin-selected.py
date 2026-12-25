#!/usr/bin/env python3
"""A read pin retains selected bytes, not an unrelated staged/orphan byte arena."""

from __future__ import annotations

import runpy
from pathlib import Path

Session = runpy.run_path(str(Path(__file__).with_name("handoff-smoke.py")))["Session"]


def main() -> None:
    session = Session("pure")
    try:
        command = session.setup()
        orphan = session.stage(b"unselected\x00\xff" * 100000)
        committed, _ = session.send({"op": "batch", "commands": [command]})
        assert committed["result"]["results"][0]["result"]["tag"] == "created", committed
        pinned, _ = session.send({"op": "pin", "pin": "a" * 32})
        assert pinned["decision"] == "ok", ("selected-only pin", pinned)
        page, _ = session.send({"op": "read", "pin": "a" * 32, "caller": "founder",
                                "collection": "rows_index", "filter": {}})
        assert page["result"]["total"] == 1, page
        refused, _ = session.send({"op": "read-object", "pin": "a" * 32,
                                   "reference": orphan})
        assert refused.get("error") == {"tag": "caller_reference"}, refused
        released, _ = session.send({"op": "release", "pin": "a" * 32})
        assert released["decision"] == "ok", released
        assert session.send({"op": "close"})[0]["decision"] == "ok"
        print(f"store selected pin: {session.finish()} frames PASS")
    finally:
        if session.process.poll() is None:
            session.process.kill()
            session.process.wait(timeout=30)


if __name__ == "__main__":
    main()
