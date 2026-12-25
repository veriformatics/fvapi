#!/usr/bin/env python3
"""K04: a successful root fsync seals CURRENT before its after-syscall cut."""

from __future__ import annotations

import runpy
from pathlib import Path

HELPERS = runpy.run_path(str(Path(__file__).with_name("handoff-smoke.py")))
Session = HELPERS["Session"]
choice = HELPERS["choice"]
configure = runpy.run_path(str(Path(__file__).with_name("open-smoke.py")))["configure"]


def run(crash: bool) -> int:
    session = Session()
    try:
        command = session.setup()
        before, _ = session.send({"op": "observe"})
        roots = sum(count["attempts"] for count in before["result"]["counts"]
                    if count["call"] == "sync_directory" and count["role"] == "root")
        session.send({"op": "cut", "hook": "after.sync_directory", "role": "root",
                      "occurrence": roots + 1})
        stopped, _ = session.send({"op": "batch", "commands": [command]})
        assert stopped["decision"] == "pending", stopped
        selector = stopped["observation"]["model"]["selector"]
        assert selector["root_barrier"] is True, selector
        assert selector["durable"]["number"] == 1 and "replacement" not in selector, selector
        stop = stopped["stopped"]["stop_id"]
        if crash:
            crashed, _ = session.send({"op": "crash", "stop_id": stop,
                "persistence": choice(stopped["observation"], "old")})
            assert crashed["result"]["state"] == "crashed", crashed
            configure(session)
            recovered, _ = session.send({"op": "recover"})
            assert recovered["decision"] == "ok" and recovered["result"]["generation"] == 1, recovered
        else:
            continued, _ = session.send({"op": "continue", "stop_id": stop})
            response = continued["result"]["response"]
            assert response["decision"] == "ok" and response["result"]["snapshot"]["generation"] == 1
        session.send({"op": "close"})
        return session.finish()
    finally:
        if session.process.poll() is None:
            session.process.kill()
            session.process.wait()


def main() -> None:
    counts = [run(False), run(True)]
    print(f"store root barrier: {len(counts)} sessions, {sum(counts)} frames PASS")


if __name__ == "__main__":
    main()
