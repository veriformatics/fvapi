#!/usr/bin/env python3
"""SW-A3 targeted cases (contract `| SW-A3 |` test clauses the blind suite of record leaves undriven: C6 reloaded
overlay, C7 prior refusal then success, C8 model acquisition pause between updates, C10 post-introduction coalesce).
Every batch goes through the blind suite's oracle-checked World (TestsU4 from BLIND), so each reply equals the
independent serial oracle's; the cases add their own distinguishing checks.
  T1 = C6 + C10 (model): miss A, an attempt-bearing claim, one coalesce (a later generation); close + open (startup
       rebuilds the writer-only indexes); a same-key miss coalesces A; the next batch, without another reload, ends
       A's attempt (an attempt-bearing release: the build re-validates the old attempt positions at their generations).
  T2 = C7 (pure): A at revision 2; one batch [claim A at revision 1, claim A at revision 2] → revision_conflict, then
       revision 3.
  T3 = C8 (model): one batch [claim A, a fresh request, release A at the claim's revision] with a cut before the
       request's id draw → a stop, CURRENT unchanged; continue → the uninterrupted serial result.
These pass on every driver whose decisions equal the frozen chain (A3 is a proved refactor): their credit is the
mutants each one kills (`.scratch/u4/w3/storewalk/sw-a3-plan.md` § A3c targeted cases).
Usage (vflab, repo root): python3 -I tests/store/model/a3-cases.py DRIVER BLIND [T1 T2 T3]. rc 0 = every selected
case passed; 1 = a case failed (its error printed); 2 = usage."""
from __future__ import annotations

import importlib
import importlib.util
import sys
import traceback
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent


def _load(name: str, path: Path) -> Any:
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod


hp = _load("hist_probe", HERE / "hist-probe.py")


def attempt(w: Any, row: str, number: int, version: int, event: int, **extra: Any) -> dict[str, Any]:
    payload = {"caller_id": w.actor()["caller_id"], "row": row, "number": number, "version": version,
               "event": event, "state": "active", "claimed_ms": 0, "expires_ms": 100, **extra}
    return w.stage_record("row-attempt", payload)


def miss_row(w: Any, keys: dict[str, str]) -> dict[str, Any]:
    return w.batch([w.miss(keys)])[0]["result"]["row"]["payload"]


def t1(ctx: Any, driver: str) -> None:
    eq = ctx.transport.equal
    with ctx.transport.Harness(Path(driver), timeout=600.0).session("model") as session:
        w = ctx.model.World(session)
        keys = {"spec_id": "a3-t1"}
        a = miss_row(w, keys)["id"]
        w.batch([w.update(a, action="claim", state="being_proved", attempt=attempt(w, a, 1, 1, 1))])
        eq(miss_row(w, keys)["revision"], 3, "a pre-reload coalesce commits revision 3")
        w.close()
        eq(session.send({"op": "open"}).header.get("decision"), "ok", "startup reopens the sealed root")
        row = miss_row(w, keys)
        eq((row["id"], row["revision"], row["count"]), (a, 4, 3), "post-reload miss coalesces A (same row, next revision)")
        released = attempt(w, a, 1, 2, 2, state="released", ended_ms=10)
        out = w.batch([w.update(a, action="release", state="queued", attempt=released)])[0]["result"]["row"]["payload"]
        eq((out["revision"], out["attempts"]["count"]), (5, 2), "successor writer after the reload: revision 5, 2 events")
        w.close()


def t2(ctx: Any, driver: str) -> None:
    eq = ctx.transport.equal
    with ctx.transport.Harness(Path(driver), timeout=600.0).session("pure") as session:
        w = ctx.model.World(session)
        keys = {"spec_id": "a3-t2"}
        a = miss_row(w, keys)["id"]
        eq(miss_row(w, keys)["revision"], 2, "A at revision 2")
        got = w.batch([w.update(a, action="claim", state="being_proved", expected_revision=1),
                       w.update(a, action="claim", state="being_proved", expected_revision=2)])
        eq(got[0], {"error": ctx.oracle.error("revision_conflict")}, "the stale claim is refused")
        eq(got[1]["result"]["row"]["payload"]["revision"], 3, "the valid claim after it commits revision 3")
        w.close()


def t3(ctx: Any, driver: str) -> None:
    eq = ctx.transport.equal
    resources = importlib.import_module("TestsU4.cases_resources")
    crash = importlib.import_module("TestsU4.crash_oracle")
    with ctx.transport.Harness(Path(driver), timeout=600.0).session("model") as session:
        w = ctx.model.World(session)
        a = miss_row(w, {"spec_id": "a3-t3"})["id"]
        commands = [w.update(a, action="claim", state="being_proved", expected_revision=1),
                    w.request(statement="a3 t3 fresh allocation"),
                    w.update(a, action="release", state="queued", expected_revision=2)]
        expected, trial = resources.batch_header(w.oracle, commands)
        before, _ = crash.observation(session.send({"op": "observe"}))
        first = crash.count(before, "entropy", "store") + 1
        session.send({"op": "cut", "hook": "before.entropy", "role": "store", "occurrence": first}).ok()
        stop = crash.stopped(session.send({"op": "batch", "commands": commands}), hook="before.entropy",
                             occurrence=first)
        continued = session.send({"op": "continue", "stop_id": stop["stop_id"]}).ok()
        eq(continued["response"], {"decision": "ok", "result": expected["result"]},
           "the resumed batch = the uninterrupted serial result (release sees the claim's revision)")
        w.oracle = trial
        w.effect_records.extend(expected["result"]["effects"])
        eq(w.batch([w.request(statement="a3 t3 canary")])[0]["result"]["tag"], "created",
           "the store continues from the resumed batch's state")
        w.close()


CASES = {"T1": t1, "T2": t2, "T3": t3}


def main(argv: list[str]) -> int:
    if len(argv) < 2 or any(name not in CASES for name in argv[2:]):
        print(__doc__, file=sys.stderr)
        return 2
    driver, blind, names = argv[0], argv[1], argv[2:] or list(CASES)
    ctx = hp.Ctx(blind)
    bad = 0
    for name in names:
        try:
            CASES[name](ctx, driver)
            print(f"a3-case {name} PASS")
        except Exception as e:  # a failed check or a driver error = this case's FAIL
            bad += 1
            print(f"a3-case {name} FAIL {type(e).__name__}: {e}")
            traceback.print_exc(limit=3)
    print(f"a3-cases bad={bad}")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
