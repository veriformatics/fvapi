#!/usr/bin/env python3
"""P02/V04c: CURRENT shape/node defects use current; real IO keeps its own identity."""

from __future__ import annotations

import runpy
from pathlib import Path

HELPERS = runpy.run_path(str(Path(__file__).with_name("handoff-smoke.py")))
Session = HELPERS["Session"]
configure = runpy.run_path(str(Path(__file__).with_name("open-smoke.py")))["configure"]


def base_fixture() -> tuple[dict, dict]:
    session = Session()
    try:
        session.setup()
        exported, attachments = session.send({"op": "export"})
        session.send({"op": "close"})
        session.finish()
        return exported["result"]["fixture"], attachments
    finally:
        if session.process.poll() is None:
            session.process.kill()
            session.process.wait()


def run(fixture: dict, attachments: dict, mode: str) -> int:
    session = Session()
    try:
        configure(session)
        nodes = fixture["nodes"]
        blobs = dict(attachments)
        if mode in ["missing", "symlink", "directory"]:
            current = next(node for node in nodes if node["path"] == "CURRENT")
            blobs.pop(current["data"])
            nodes = [node for node in nodes if node["path"] != "CURRENT"]
            if mode == "symlink":
                nodes.append({"path": "CURRENT", "kind": "symlink", "target": "records"})
            elif mode == "directory":
                nodes.append({"path": "CURRENT", "kind": "directory"})
        imported, _ = session.send({"op": "import", "nodes": nodes,
                                   "acknowledgments": fixture["acknowledgments"]}, blobs)
        assert imported["decision"] == "ok", imported
        if mode == "io":
            session.send({"op": "faults", "script": [{"call": "read_file", "role": "current",
                "occurrence": 1, "result": {"errno": 5}}]})
        opened, _ = session.send({"op": "open"})
        if mode == "valid":
            assert opened["decision"] == "ok" and opened["result"]["generation"] == 0, opened
            session.send({"op": "close"})
        elif mode == "io":
            assert opened["error"] == {"tag": "io", "operation": "read_file",
                                       "cause": "errno", "errno": 5}, opened
        else:
            assert opened["error"] == {"tag": "corrupt", "stage": "current"}, (mode, opened)
            observed, _ = session.send({"op": "observe"})
            assert not any(event.get("hook") == "open.adopted" for event in observed["result"]["events"])
        return session.finish()
    finally:
        if session.process.poll() is None:
            session.process.kill()
            session.process.wait()


def main() -> None:
    fixture, attachments = base_fixture()
    counts = [run(fixture, attachments, mode) for mode in ["valid", "missing", "symlink", "directory", "io"]]
    print(f"store current: {len(counts)} imported sessions, {sum(counts)} frames PASS")


if __name__ == "__main__":
    main()
