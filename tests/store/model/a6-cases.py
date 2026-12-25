#!/usr/bin/env python3
"""SW-A6 targeted cases (contract `| SW-A6 |` test clauses the blind suite of record leaves undriven; researcher-33
map T7: an association beyond byte availability = an admit whose staged entry names a second, fully valid admission
receipt R′ for the same tuple + committed challenge while the command carries R — the NEW `.entry` root's
`admission` field ≠ the bound `.admission` ref, every other check passes). R′ = R with its evidence head replaced by
one whose first evidence record differs in its first kernel's `wall_ms` alone (no check equates it).
  T1 (pure) = the mismatch admit (entry → R′, command R) → caller_reference; then the plain admit (R → R) of the same
       identity → admitted (the refusal published nothing).
  T2 (pure) = the control: entry → R′, command R′ → admitted (R′ is valid alone: T1's refusal = the binding).
  T3 (model) = T1 on the model backend (batchEvaluation's checker site).
These pass on every driver whose decisions equal the frozen chain (A6 is a proved refactor): their credit is the
mutants each one kills (`.scratch/u4/w3/storewalk/sw-a6-plan.md` § A6c).
Usage (vflab, repo root): python3 -I tests/store/model/a6-cases.py DRIVER BLIND [T1 T2 T3]. rc 0 = every selected case
passed; 1 = a case failed (its error printed); 2 = usage."""
from __future__ import annotations

import copy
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


def raw(session: Any, command: dict[str, Any]) -> dict[str, Any]:
    reply = session.send({"op": "batch", "commands": [command]}).ok()
    return reply["results"][0]


def tag(result: dict[str, Any]) -> str:
    if "result" not in result:
        return "error:" + str((result.get("error") or {}).get("tag"))
    return str(result["result"].get("tag"))


def twin_receipt(w: Any, facts: Any, d: Any) -> dict[str, Any]:
    """R′ for draft `d`: R's payload with an evidence head whose first record's first kernel `wall_ms` is + 1."""
    objects = w.oracle.objects
    ev = copy.deepcopy(objects[("evidence", d.evidence[0]["sha256"])])
    ev["kernels"][0]["wall_ms"] += 1
    head = facts.head({"name": "evidence", "entry": {"id": d.entry["id"], "revision": d.entry["revision"]}},
                      [w.stage_record("evidence", ev), *d.evidence[1:]])
    return w.stage_record("admission-receipt", {**objects[("admission-receipt", d.receipt["sha256"])],
                                                "evidence": head})


def staged(ctx: Any, session: Any, name: str) -> tuple[Any, Any, Any, dict[str, Any]]:
    w = ctx.model.World(session)
    cand = importlib.import_module("TestsU4.candidates")
    facts = cand.Candidates(w)
    facts.provision()
    d = facts.draft(name)
    r2 = twin_receipt(w, facts, d)
    e2 = {**d.entry, "admission": r2}
    return w, facts, d, {"draft": cand.Draft(e2, w.stage_record("entry-revision", e2), d.receipt, d.evidence),
                         "r2": r2, "cand": cand}


def mismatch(ctx: Any, driver: str, mode: str, name: str) -> None:
    eq = ctx.transport.equal
    with ctx.transport.Harness(Path(driver), timeout=600.0).session(mode) as session:
        _, facts, d, s = staged(ctx, session, name)
        eq(tag(raw(session, facts.admit(s["draft"]))), "error:caller_reference",
           "an entry naming R′ under a command carrying R is refused at the NEW entry meaning")
        eq(tag(raw(session, facts.admit(d))), "admitted", "the refused admit published nothing: R → R admits")


def t1(ctx: Any, driver: str) -> None:
    mismatch(ctx, driver, "pure", "a6-t1")


def t2(ctx: Any, driver: str) -> None:
    eq = ctx.transport.equal
    with ctx.transport.Harness(Path(driver), timeout=600.0).session("pure") as session:
        _, facts, d, s = staged(ctx, session, "a6-t2")
        control = s["cand"].Draft(s["draft"].entry, s["draft"].record, s["r2"], d.evidence)
        eq(tag(raw(session, facts.admit(control))), "admitted", "R′ is a valid receipt alone: R′ → R′ admits")


def t3(ctx: Any, driver: str) -> None:
    mismatch(ctx, driver, "model", "a6-t3")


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
            print(f"a6-case {name} PASS")
        except Exception as e:  # a failed check or a driver error = this case's FAIL
            bad += 1
            print(f"a6-case {name} FAIL {type(e).__name__}: {e}")
            traceback.print_exc(limit=3)
    print(f"a6-cases bad={bad}")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
