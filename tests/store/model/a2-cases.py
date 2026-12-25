#!/usr/bin/env python3
"""SW-A2 targeted cases (contract `| SW-A2 |` test clauses the blind suite of record leaves undriven: C12 a retained
answer id, C14 a same-batch accepted id, C15 a refused command's id, C16 ids after a reload, C21 another caller's id).
Every batch goes through the blind suite's oracle-checked World (TestsU4 from BLIND), so each reply equals the
independent serial oracle's; the cases add their own distinguishing checks.
  T1 = C12 + C16 (model): tape [x, y, x, y, z]; a miss takes row x + answer y; close + open (startup rebuilds the
       writer-only id sets from the reconstructed state); a fresh request skips x (a row id) and y (an answer id) and
       takes z.
  T2 = C14 + C21 (pure): tape [x, x, y]; one batch [request as caller A, request as caller B]: A takes x; B's first
       candidate x collides with A's id from the same batch (another caller) and B takes y.
  T3 = C15 (pure): tape [x, unavailable, x]; one batch [miss, request]: the miss draws row x, then fails on its answer
       (entropy unavailable) and reserves nothing; the request takes x.
These pass on every driver whose decisions equal the frozen chain (SW-A2 is a proved refactor): their credit is the
mutants each one kills (`.scratch/u4/w3/storewalk/sw-a2-plan.md` § A2c targeted cases).
Usage (vflab, repo root): python3 -I tests/store/model/a2-cases.py DRIVER BLIND [T1 T2 T3]. rc 0 = every selected
case passed; 1 = a case failed (its error printed); 2 = usage."""
from __future__ import annotations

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


def tape(ctx: Any, *entries: int | str) -> list[dict[str, Any]]:
    return [{"error": entry} if isinstance(entry, str) else {"bytes": ctx.oracle.id128(entry)} for entry in entries]


def t1(ctx: Any, driver: str) -> None:
    eq, ids = ctx.transport.equal, ctx.oracle.id128
    with ctx.transport.Harness(Path(driver), timeout=600.0).session("model") as session:
        w = ctx.model.World(session, configuration=ctx.oracle.configure(ids=tape(ctx, 1, 2, 1, 2, 3)))
        result = w.batch([w.miss({"spec_id": "a2-t1"})])[0]["result"]
        eq((result["row"]["payload"]["id"], result["answer"]["payload"]["id"]), (ids(1), ids(2)),
           "the miss takes row x and answer y")
        w.close()
        eq(session.send({"op": "open"}).ok(), ctx.model.summary(w.state), "startup reopens the sealed root")
        row = w.batch([w.request(statement="a2 t1 fresh")])[0]["result"]["row"]["payload"]
        eq(row["id"], ids(3), "after the reload a fresh request skips the row id x and the answer id y")
        eq(w.oracle.position, 5, "the request consumed exactly x, y and z")
        w.close()


def t2(ctx: Any, driver: str) -> None:
    eq, ids = ctx.transport.equal, ctx.oracle.id128
    with ctx.transport.Harness(Path(driver), timeout=600.0).session("pure") as session:
        w = ctx.model.World(session, configuration=ctx.oracle.configure(ids=tape(ctx, 1, 1, 2)))
        got = w.batch([w.request(statement="a2 t2 first", caller="callerA"),
                       w.request(statement="a2 t2 second", caller="callerB")])
        eq([value["result"]["row"]["payload"]["id"] for value in got], [ids(1), ids(2)],
           "caller B's candidate x collides with caller A's id from the same batch")
        w.close()


def t3(ctx: Any, driver: str) -> None:
    eq, ids = ctx.transport.equal, ctx.oracle.id128
    with ctx.transport.Harness(Path(driver), timeout=600.0).session("pure") as session:
        w = ctx.model.World(session, configuration=ctx.oracle.configure(
            ids=tape(ctx, 1, "entropy_unavailable", 1)))
        got = w.batch([w.miss({"spec_id": "a2-t3"}), w.request(statement="a2 t3 after refusal")])
        eq(got[0], {"error": ctx.oracle.error("entropy_unavailable")}, "the miss fails on its answer")
        eq(got[1]["result"]["row"]["payload"]["id"], ids(1), "the refused miss reserved nothing: the request takes x")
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
            print(f"a2-case {name} PASS")
        except Exception as e:  # a failed check or a driver error = this case's FAIL
            bad += 1
            print(f"a2-case {name} FAIL {type(e).__name__}: {e}")
            traceback.print_exc(limit=3)
    print(f"a2-cases bad={bad}")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
