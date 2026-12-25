#!/usr/bin/env python3
"""Driver-v1 lifecycle: a session ending by EOF between frames, a framing error or a trap exits with its code in time
independent of the state it retains (a capability trap leaves serve through the transport trap's arm, the state handed
back; the loop's own capability arm is checked in the IR, not timed). A legal session may retain a large model image
(I3's 1,025 generations keep every stored byte), while a caller's termination window is fixed (the blind harness waits
3 s). Imports a model fixture carrying 128 MiB of extra regular-file bytes, ends the session each way and compares the
exit latency with an empty session's. EOF, malformed frame and transport trap are timed; a wrong exit code, diagnostic
or timeout aborts the run, timing misses are collected across completed legs (rc 0 = all pass, 1 = a route failed).
FVAPI_DRIVER = the driver under test (default: the workspace build)."""

from __future__ import annotations

import runpy
import sys
import time
from pathlib import Path

HELPERS = runpy.run_path(str(Path(__file__).with_name("handoff-smoke.py")))
Session = HELPERS["Session"]
encode_frame = HELPERS["encode_frame"]
configure = runpy.run_path(str(Path(__file__).with_name("open-smoke.py")))["configure"]

CHUNK = 16777216
FILES = 8
SLACK = 0.5
# route -> (exit code, stderr diagnostic, bytes sent to end the session; None = close stdin)
ROUTES: dict[str, tuple[int, str, bytes | None]] = {
    "eof": (0, "", None),
    "frame": (2, "store: invalid_frame", b"x\n"),
    "transport": (2, "store: invalid_transport", encode_frame({"op": "batch", "commands": []})),
}


def end_seconds(session, route: str) -> float:
    code_want, message, ending = ROUTES[route]
    stdin = session.process.stdin
    assert stdin is not None
    start = time.monotonic()
    if ending is None:
        stdin.close()
    else:
        stdin.write(ending)
        stdin.flush()
    code = session.process.wait(timeout=600)
    elapsed = time.monotonic() - start
    assert code == code_want, (route, "exit code", code)
    if message:
        assert session.process.stderr is not None
        diagnostic = session.process.stderr.read().decode()
        assert message in diagnostic, (route, diagnostic)
    return elapsed


def closed(session) -> None:
    if session.process.poll() is None:
        session.process.kill()
        session.process.wait()


def base_fixture() -> tuple[dict, dict]:
    session = Session()
    try:
        session.setup()
        exported, attachments = session.send({"op": "export"})
        session.send({"op": "close"})
        session.finish()
        return exported["result"]["fixture"], attachments
    finally:
        closed(session)


def empty(route: str) -> float:
    session = Session()
    try:
        configure(session)
        return end_seconds(session, route)
    finally:
        closed(session)


def large(fixture: dict, attachments: dict, route: str) -> float:
    session = Session()
    try:
        configure(session)
        payload = bytes(range(256)) * (CHUNK // 256)
        extra = {f"{0xE0000 + index:032x}": payload for index in range(FILES)}
        nodes = fixture["nodes"] + [{"path": f"tmp/.fvapi-tmp-{key}", "kind": "regular",
                                     "data": key} for key in extra]
        imported, _ = session.send({"op": "import", "nodes": nodes,
                                    "acknowledgments": fixture["acknowledgments"]},
                                   {**attachments, **extra})
        assert imported["decision"] == "ok", imported
        return end_seconds(session, route)
    finally:
        closed(session)


def main() -> int:
    fixture, attachments = base_fixture()
    failed = 0
    for route in ROUTES:
        small = empty(route)
        big = large(fixture, attachments, route)
        verdict = "PASS" if big < small + SLACK else "FAIL"
        failed += verdict == "FAIL"
        print(f"store exit latency {route}: empty {small:.3f}s, {FILES * CHUNK >> 20} MiB image {big:.3f}s: "
              f"{verdict}", flush=True)
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
