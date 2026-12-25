#!/usr/bin/env python3
"""SW-N26 driver cases (contract docs/contracts/U4A-storewalk-n26.md, pairs). N26-H held limits: a capture route refuses
with rc70 observation_limit while the held capture state exceeds the observation limits (E-A25b "All V15 limits stay
real"). R4-a held windows: configure windows = 1 (model backend), import an empty fixture (it installs 2 file + 2
directory windows), then observe: forced paged (T1) and ordinary inline (T2) refuse; T3 = the positive control:
windows = 4 captures (paged) + releases. R4-b held events: one queued command, close, then a closed reconfigure that
lowers events to the retained count - 1 (the count read from a paged capture, aborted before the reconfigure), then
observe: inline mode (T4) and epoch-paged (T5) refuse; T6 = the control at the retained count itself: capture +
release. A refusal case passes only when setup completed, the observe send got no reply, the driver ended rc70 and its
diagnostic names `observation_limit` (scientist-28: a bare rc70 check also accepted a setup failure). Red on the frozen
driver 714bf6de: T1 + T5 return a descriptor, T2 + T4 an inline value.
Usage (vflab, repo root): python3 -I tests/store/model/n26-cases.py DRIVER BLIND [T1 ... T6]. rc 0 = every selected
case passed; 1 = a case failed (its error printed); 2 = usage."""
from __future__ import annotations

import copy
import importlib
import sys
import traceback
from collections.abc import Callable
from pathlib import Path
from typing import Any


class Ctx:
    def __init__(self, blind: str) -> None:
        sys.path.insert(0, blind)
        self.oracle = importlib.import_module("TestsU4.oracle")
        self.transport = importlib.import_module("TestsU4.transport")
        self.diagnostic = importlib.import_module("TestsU4.cases_diagnostic")
        self.model = importlib.import_module("TestsU4.model")


def observe(s: Any, paged: bool) -> Any:
    return s.send({"op": "observe", "paged": True} if paged else {"op": "observe"})


def release(ctx: Any, s: Any, reply: Any) -> None:
    """Abort-release the transfer a capture reply started (E-A25b explicit release)."""
    ident = reply.header["result"]["transfer"]["id"]
    result = s.send({"op": "diagnostic-release", "transfer_id": ident, "ack": False}).header.get("result")
    ctx.transport.equal(result, {"transfer_id": ident, "state": "aborted"}, "aborted release")


def captured(ctx: Any, s: Any, reply: Any) -> None:
    header = reply.header
    ctx.transport.check(header.get("decision") == "ok" and "transfer" in (header.get("result") or {}),
                        f"held limits met => capture: {str(header)[:200]}")
    release(ctx, s, reply)


def windows(ctx: Any, s: Any, limit: int) -> None:
    """R4-a setup: windows = limit, then an empty import (4 model windows)."""
    cfg = ctx.oracle.configure()
    cfg["observation_limits"] = {**cfg["observation_limits"], "windows": limit}
    ctx.transport.equal(s.send(cfg).header.get("decision"), "ok", "configure ok")
    ctx.transport.equal(s.send({"op": "import", "nodes": [], "acknowledgments": []}).header.get("decision"), "ok",
                        "import ok")


def events(ctx: Any, s: Any, mode: str | None, drop: int) -> None:
    """R4-b setup: a held epoch (one queued command, closed), then a closed reconfigure, events = retained - drop."""
    cfg = ctx.diagnostic.profile()
    if mode:
        cfg["capture_mode"] = mode
    w = ctx.model.World(s, configuration=cfg)
    w.batch([w.request(statement="n26-h held events")])
    w.close()
    probe = observe(s, True)
    sections = {item["name"]: item["total"] for item in probe.header["result"]["transfer"]["sections"]}
    release(ctx, s, probe)
    low = {key: value for key, value in copy.deepcopy(w.configuration).items() if key != "capture_mode"}
    low["observation_limits"] = {**low["observation_limits"], "events": sections["events"] - drop}
    ctx.transport.check(sections["events"] - drop >= 1, f"retained events {sections['events']}")
    ctx.transport.equal(s.send(low).header.get("decision"), "ok", "closed reconfigure ok")


def refused(ctx: Any, driver: str, setup: Callable[[Any], None], paged: bool, what: str) -> None:
    """setup, then observe: the driver must end rc70 `observation_limit` AT the observe send — setup completed, no
    reply to the observe, the driver's own diagnostic naming the trap (a rc70 from setup or after a reply fails)."""
    harness = ctx.transport.Harness(Path(driver), timeout=120.0)
    stage = "setup"
    error = "no error"
    try:
        with harness.session("model") as s:
            setup(s)
            stage = "observe"
            reply = observe(s, paged)
            stage = f"reply {str(reply.header)[:160]}"
    except Exception as e:  # rc70 ends the driver: the transport raises (at the send, then at the session's end)
        error = f"{type(e).__name__}: {e}"
    invocations = harness.evidence.invocations
    stderr = invocations[-1]["stderr"] if invocations else ""
    rc = invocations[-1]["rc"] if invocations else None
    ctx.transport.check(stage == "observe" and rc == 70 and "store: unavailable observation_limit" in stderr,
                        f"{what}: rc70 observation_limit at the observe send, no reply; stage={stage} rc={rc} "
                        f"error={error[:120]} stderr={stderr[:160]!r}")


def control(ctx: Any, driver: str, setup: Callable[[Any], None], paged: bool) -> None:
    with ctx.transport.Harness(Path(driver), timeout=120.0).session("model") as s:
        setup(s)
        captured(ctx, s, observe(s, paged))


def t1(ctx: Any, driver: str) -> None:
    refused(ctx, driver, lambda s: windows(ctx, s, 1), True, "R4-a forced paged observe")


def t2(ctx: Any, driver: str) -> None:
    refused(ctx, driver, lambda s: windows(ctx, s, 1), False, "R4-a inline observe")


def t3(ctx: Any, driver: str) -> None:
    control(ctx, driver, lambda s: windows(ctx, s, 4), True)


def t4(ctx: Any, driver: str) -> None:
    refused(ctx, driver, lambda s: events(ctx, s, None, 1), False, "R4-b inline observe")


def t5(ctx: Any, driver: str) -> None:
    refused(ctx, driver, lambda s: events(ctx, s, "epoch-paged", 1), False, "R4-b epoch-paged observe")


def t6(ctx: Any, driver: str) -> None:
    control(ctx, driver, lambda s: events(ctx, s, "epoch-paged", 0), False)


CASES = {"T1": t1, "T2": t2, "T3": t3, "T4": t4, "T5": t5, "T6": t6}


def main(argv: list[str]) -> int:
    if len(argv) < 2 or any(name not in CASES for name in argv[2:]):
        print(__doc__, file=sys.stderr)
        return 2
    driver, blind, names = argv[0], argv[1], argv[2:] or list(CASES)
    ctx = Ctx(blind)
    bad = 0
    for name in names:
        try:
            CASES[name](ctx, driver)
            print(f"n26-case {name} PASS")
        except Exception as e:  # a failed check or a driver error = this case's FAIL
            bad += 1
            print(f"n26-case {name} FAIL: {type(e).__name__}: {e}")
            traceback.print_exc(limit=2)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
