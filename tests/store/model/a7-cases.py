#!/usr/bin/env python3
"""SW-A7 targeted cases (contract `| SW-A7 |` test clauses the blind suite of record leaves undriven; researcher-32
map: non-head event, refused → accepted append, same-row append pair (plain + through a cut), refusal rank, attached
admit with an attempt, post-reopen append; reviewer-42 N2: an append refused after its construction). Oracle-checked batches go through the blind suite's World (TestsU4 from
BLIND); the rank + admit cases send raw batches with contract-derived expectations (the blind SerialOracle checks
caller + CAS before attempt evolution and ignores an admit's attempt).
  T1 (pure) = non-head event: 1v1, 1v2, 2v1; then 1v2' carrying number 2's claimed/expires (accepted iff the lookup
       answers the head) → invalid; 1v3 → accepted, attempt_count 2, attempt_events 4.
  T2 (pure) = refused → accepted in one batch: [1v2 at event 3 (gap) → invalid, 1v2 → accepted]; then 2v1.
  T3 (pure) = same-number pair in one batch: [1v2, 1v3] (the second reads the first's event through the overlay).
  T4 (model) = the pair through a cut: [1v2, a fresh request, 1v3] stopped before the request's id draw; continue =
       the same batch run uninterrupted in a fresh session (the oracle's header fits attempt-free rows alone).
  T5 (pure, raw) = rank: an evolution-invalid attempt + a stale CAS → invalid (structure before conflicts); + a
       content/actor caller mismatch → invalid (structure before caller binding); a schema-valid attempt on a missing
       row → missing_row (the append quantifier is vacuous).
  T6 (model, raw) = attached admit with an attempt: a version gap → invalid; the next version → added, 1 / 2.
  T7 (model) = post-reopen: 1v1, 1v2; close + open (startup rebuilds the facts from the row heads); 1v2 again →
       invalid; 2v1 → 2 / 3; 1v3 (non-head after reopen) → 2 / 4.
  T8 (pure) = a late refusal in one batch: [an admission attached to the row with attempt 1v2, whose entry names a
       second valid receipt (a6-cases) ⇒ every guard passes, the construction check refuses it → caller_reference;
       1v2 at the row's own revision → 1 / 2]; then 2v1.
  T9 (model) = T8's pair with a fresh request between them, stopped before the request's id draw + continued.
These pass on every driver whose decisions equal the frozen chain (A7 is a proved refactor): their credit is the
mutants each one kills (`.scratch/u4/w3/storewalk/sw-a7-plan.md` § A7c).
Usage (vflab, repo root): python3 -I tests/store/model/a7-cases.py DRIVER BLIND [T1 … T9]. rc 0 = every selected case
passed; 1 = a case failed (its error printed); 2 = usage."""
from __future__ import annotations

import contextlib
import copy
import importlib
import importlib.util
import sys
import traceback
from collections.abc import Callable, Generator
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
a6 = _load("a6_cases", HERE / "a6-cases.py")
OTHER = {"claimed_ms": 20, "expires_ms": 30}


def attempt(w: Any, row: str, number: int, version: int, event: int, **extra: Any) -> dict[str, Any]:
    payload = {"caller_id": w.actor()["caller_id"], "row": row, "number": number, "version": version,
               "event": event, "state": "active", "claimed_ms": 0, "expires_ms": 100, **extra}
    return w.stage_record("row-attempt", payload)


def ended(w: Any, row: str, number: int, version: int, event: int, **extra: Any) -> dict[str, Any]:
    return attempt(w, row, number, version, event, state="released", ended_ms=extra.pop("ended_ms", 10), **extra)


def miss_row(w: Any, keys: dict[str, str]) -> str:
    return w.batch([w.miss(keys)])[0]["result"]["row"]["payload"]["id"]


def claim(w: Any, row: str, att: dict[str, Any], **kw: Any) -> dict[str, Any]:
    return w.update(row, action="claim", state="being_proved", attempt=att, **kw)


def release(w: Any, row: str, att: dict[str, Any], **kw: Any) -> dict[str, Any]:
    return w.update(row, action="release", state="queued", attempt=att, **kw)


def counts(reply: dict[str, Any]) -> tuple[int, int]:
    p = reply["result"]["row"]["payload"]
    return p["attempt_count"], p["attempt_events"]


def raw(session: Any, command: dict[str, Any]) -> dict[str, Any]:
    reply = session.send({"op": "batch", "commands": [command]}).ok()
    return reply["results"][0]


@contextlib.contextmanager
def resumed(ctx: Any, driver: str, setup: Callable[[Any], tuple[list[dict[str, Any]], Any]]) -> Generator[Any]:
    """SETUP(session) = (a batch, what the caller needs). The batch stopped before its first id draw + continued = the
    same batch uninterrupted in a fresh session of the same driver (the oracle's batch header builds row references from
    logical attempt rows: attempt-free fixtures alone). Yields the continued session, SETUP's second part, the results."""
    crash = importlib.import_module("TestsU4.crash_oracle")
    with ctx.transport.Harness(Path(driver), timeout=600.0).session("model") as session:
        plain = session.send({"op": "batch", "commands": setup(session)[0]}).ok()
    with ctx.transport.Harness(Path(driver), timeout=600.0).session("model") as session:
        commands, needed = setup(session)
        before, _ = crash.observation(session.send({"op": "observe"}))
        first = crash.count(before, "entropy", "store") + 1
        session.send({"op": "cut", "hook": "before.entropy", "role": "store", "occurrence": first}).ok()
        stop = crash.stopped(session.send({"op": "batch", "commands": commands}), hook="before.entropy",
                             occurrence=first)
        continued = session.send({"op": "continue", "stop_id": stop["stop_id"]}).ok()
        ctx.transport.equal(continued["response"], {"decision": "ok", "result": plain},
                            "the resumed batch = the uninterrupted run of the same batch")
        yield session, needed, continued["response"]["result"]["results"]


def late_refusal(ctx: Any, session: Any, name: str) -> tuple[Any, str, int, dict[str, Any]]:
    """A row holding attempt 1v1, its revision + an admission attached to it with attempt 1v2: refused once built."""
    candidates = importlib.import_module("TestsU4.candidates")
    w = ctx.model.World(session)
    facts = candidates.Candidates(w)
    facts.provision()
    row = w.batch([w.request(statement=facts.source.decode())])[0]["result"]["row"]["payload"]["id"]
    w.batch([claim(w, row, attempt(w, row, 1, 1, 1))])
    r = w.state.rows[(w.actor()["caller_id"], row)]["revision"]
    d = facts.draft(name)
    entry = {**d.entry, "admission": a6.twin_receipt(w, facts, d)}
    draft = candidates.Draft(entry, w.stage_record("entry-revision", entry), d.receipt, d.evidence)
    refused = facts.admit(draft, row={"id": row, "expected_revision": r})
    refused["attempt"] = attempt(w, row, 1, 2, 2, state="closed", ended_ms=10)
    return w, row, r, refused


def t1(ctx: Any, driver: str) -> None:
    eq, invalid = ctx.transport.equal, {"error": ctx.oracle.error("invalid")}
    with ctx.transport.Harness(Path(driver), timeout=600.0).session("pure") as session:
        w = ctx.model.World(session)
        a = miss_row(w, {"spec_id": "a7-t1"})
        w.batch([claim(w, a, attempt(w, a, 1, 1, 1))])
        w.batch([release(w, a, ended(w, a, 1, 2, 2))])
        w.batch([claim(w, a, attempt(w, a, 2, 1, 3, **OTHER))])
        eq(w.batch([release(w, a, ended(w, a, 1, 2, 4, ended_ms=25, **OTHER))])[0], invalid,
           "number 1's newest = v2: a v2 carrying the head number's times is refused")
        eq(counts(w.batch([release(w, a, attempt(w, a, 1, 3, 4, state="closed", ended_ms=10))])[0]), (2, 4),
           "1v3 after 2v1: the non-head number's newest event answers")
        w.close()


def t2(ctx: Any, driver: str) -> None:
    eq, invalid = ctx.transport.equal, {"error": ctx.oracle.error("invalid")}
    with ctx.transport.Harness(Path(driver), timeout=600.0).session("pure") as session:
        w = ctx.model.World(session)
        a = miss_row(w, {"spec_id": "a7-t2"})
        w.batch([claim(w, a, attempt(w, a, 1, 1, 1))])
        got = w.batch([release(w, a, ended(w, a, 1, 2, 3)), release(w, a, ended(w, a, 1, 2, 2))])
        eq(got[0], invalid, "an event gap is refused")
        eq(counts(got[1]), (1, 2), "its successor in the same batch appends event 2")
        eq(counts(w.batch([claim(w, a, attempt(w, a, 2, 1, 3, **OTHER))])[0]), (2, 3),
           "the refused attempt never counted")
        w.close()


def t3(ctx: Any, driver: str) -> None:
    eq = ctx.transport.equal
    with ctx.transport.Harness(Path(driver), timeout=600.0).session("pure") as session:
        w = ctx.model.World(session)
        a = miss_row(w, {"spec_id": "a7-t3"})
        w.batch([claim(w, a, attempt(w, a, 1, 1, 1))])
        r = w.state.rows[(w.actor()["caller_id"], a)]["revision"]
        got = w.batch([release(w, a, ended(w, a, 1, 2, 2), expected_revision=r),
                       release(w, a, ended(w, a, 1, 3, 3), expected_revision=r + 1)])
        eq([counts(g) for g in got], [(1, 2), (1, 3)], "the second append reads the first's event (same number)")
        w.close()


def t4(ctx: Any, driver: str) -> None:
    eq = ctx.transport.equal

    def setup(session: Any) -> tuple[list[dict[str, Any]], tuple[Any, str, int]]:
        w = ctx.model.World(session)
        a = miss_row(w, {"spec_id": "a7-t4"})
        w.batch([claim(w, a, attempt(w, a, 1, 1, 1))])
        r = w.state.rows[(w.actor()["caller_id"], a)]["revision"]
        return [release(w, a, ended(w, a, 1, 2, 2), expected_revision=r),
                w.request(statement="a7 t4 fresh allocation"),
                release(w, a, ended(w, a, 1, 3, 3), expected_revision=r + 1)], (w, a, r)

    with resumed(ctx, driver, setup) as (session, (w, a, r), results):
        eq([counts(results[0]), counts(results[2])], [(1, 2), (1, 3)],
           "the third command reads the first's event (same number) across the cut")
        eq(counts(raw(session, claim(w, a, attempt(w, a, 2, 1, 4, **OTHER), expected_revision=r + 2))),
           (2, 4), "the store continues from the resumed batch's state")


def t5(ctx: Any, driver: str) -> None:
    eq, err = ctx.transport.equal, ctx.oracle.error
    with ctx.transport.Harness(Path(driver), timeout=600.0).session("pure") as session:
        w = ctx.model.World(session)
        a = miss_row(w, {"spec_id": "a7-t5"})
        w.batch([claim(w, a, attempt(w, a, 1, 1, 1))])
        w.batch([release(w, a, ended(w, a, 1, 2, 2))])
        r = w.state.rows[(w.actor()["caller_id"], a)]["revision"]
        bad = attempt(w, a, 2, 1, 5, **OTHER)  # shape-valid; event 5 ≠ 3
        eq(raw(session, claim(w, a, bad, expected_revision=r - 1)), {"error": err("invalid")},
           "an invalid attempt + a stale expected revision: structure before conflicts")
        mismatch = claim(w, a, bad)
        content = copy.deepcopy(w.oracle.objects[("request-content", mismatch["context"]["content"]["sha256"])])
        content["caller_id"] = "a7-intruder"
        mismatch["context"]["content"] = w.stage_record("request-content", content)
        eq(raw(session, mismatch), {"error": err("invalid")},
           "an invalid attempt + a content/actor caller mismatch: structure before caller binding")
        gone = ctx.oracle.id128(997)
        eq(raw(session, claim(w, gone, attempt(w, gone, 1, 1, 1))), {"error": err("missing_row")},
           "an attempt on a missing row: the append check is vacuous")
        eq(counts(w.batch([claim(w, a, attempt(w, a, 2, 1, 3, **OTHER))])[0]), (2, 3),
           "the refused batches left the row unchanged")
        w.close()


def t6(ctx: Any, driver: str) -> None:
    eq, err = ctx.transport.equal, ctx.oracle.error
    candidates = importlib.import_module("TestsU4.candidates")
    with ctx.transport.Harness(Path(driver), timeout=600.0).session("model") as session:
        w = ctx.model.World(session)
        facts = candidates.Candidates(w)
        facts.provision()
        created = w.batch([w.request(statement=facts.source.decode())])[0]["result"]["row"]["payload"]
        row = created["id"]
        w.batch([claim(w, row, attempt(w, row, 1, 1, 1))])
        r = w.state.rows[(w.actor()["caller_id"], row)]["revision"]
        command = facts.admit(facts.draft(), row={"id": row, "expected_revision": r})
        gap = copy.deepcopy(command)
        gap["attempt"] = attempt(w, row, 1, 3, 2, state="closed", ended_ms=10)
        eq(raw(session, gap), {"error": err("invalid")}, "an admission attempt with a version gap is refused")
        command["attempt"] = attempt(w, row, 1, 2, 2, state="closed", ended_ms=10)
        added = raw(session, command)["result"]["row"]["payload"]
        eq((added["state"], added["attempt_count"], added["attempt_events"]), ("added", 1, 2),
           "the attached admission appends its attempt")
        # The blind oracle ignores an admission's attempt: the World is out of step from here on.


def t7(ctx: Any, driver: str) -> None:
    eq, invalid = ctx.transport.equal, {"error": ctx.oracle.error("invalid")}
    with ctx.transport.Harness(Path(driver), timeout=600.0).session("model") as session:
        w = ctx.model.World(session)
        a = miss_row(w, {"spec_id": "a7-t7"})
        w.batch([claim(w, a, attempt(w, a, 1, 1, 1))])
        w.batch([release(w, a, ended(w, a, 1, 2, 2))])
        w.close()
        eq(session.send({"op": "open"}).header.get("decision"), "ok", "startup reopens the sealed root")
        eq(w.batch([release(w, a, ended(w, a, 1, 2, 3))])[0], invalid, "a reused version after reopen is refused")
        eq(counts(w.batch([claim(w, a, attempt(w, a, 2, 1, 3, **OTHER))])[0]), (2, 3),
           "a new number after reopen = the stored maximum + 1")
        eq(counts(w.batch([release(w, a, attempt(w, a, 1, 3, 4, state="closed", ended_ms=10))])[0]), (2, 4),
           "a non-head number after reopen reads its stored newest event")
        w.close()


def t8(ctx: Any, driver: str) -> None:
    eq = ctx.transport.equal
    with ctx.transport.Harness(Path(driver), timeout=600.0).session("pure") as session:
        w, row, r, refused = late_refusal(ctx, session, "a7-t8")
        commands = [refused, release(w, row, ended(w, row, 1, 2, 2), expected_revision=r)]
        got = session.send({"op": "batch", "commands": commands}).ok()["results"]
        eq(got[0], {"error": ctx.oracle.error("caller_reference")}, "the construction check refuses the admission")
        eq(counts(got[1]), (1, 2), "the next command finds the row + its attempts as the refused one found them")
        eq(counts(raw(session, claim(w, row, attempt(w, row, 2, 1, 3, **OTHER), expected_revision=r + 1))), (2, 3),
           "the refused attempt never counted")


def t9(ctx: Any, driver: str) -> None:
    eq = ctx.transport.equal

    def setup(session: Any) -> tuple[list[dict[str, Any]], None]:
        w, row, r, refused = late_refusal(ctx, session, "a7-t9")
        return [refused, w.request(statement="a7 t9 fresh allocation"),
                release(w, row, ended(w, row, 1, 2, 2), expected_revision=r)], None

    with resumed(ctx, driver, setup) as (_, _, results):
        eq(results[0], {"error": ctx.oracle.error("caller_reference")}, "the construction check refuses the admission")
        eq(counts(results[2]), (1, 2), "across the cut the row + its attempts are as the refused command found them")


CASES = {"T1": t1, "T2": t2, "T3": t3, "T4": t4, "T5": t5, "T6": t6, "T7": t7, "T8": t8, "T9": t9}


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
            print(f"a7-case {name} PASS")
        except Exception as e:  # a failed check or a driver error = this case's FAIL
            bad += 1
            print(f"a7-case {name} FAIL {type(e).__name__}: {e}")
            traceback.print_exc(limit=3)
    print(f"a7-cases bad={bad}")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
