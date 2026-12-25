#!/usr/bin/env python3
"""SW-A1 targeted cases (contract `| SW-A1 |` test clauses the blind suite of record leaves partial; researcher-34 map
T1, T4, T6, T7, T9, T10; T8's raw tuples = the seam `tests/store/model/A1Seam.lean`). Setup + every accepted command go
through the blind suite's oracle-checked World; refused commands are raw sends (a refusal changes no state), except
T6's one oracle-checked batch.
  T1 (pure) = real oldest-retained revision: revisions 1 + 2 of one id admitted; a lookup + a check naming revision 1,
       then revision 2, each answer; an issue-reference for (id, 1) after revision 2 → issued.
  T4 (pure) = P17-only mismatch: an issue-reference whose receipt names a retained tuple (C07 passes) with other terms
       → caller_reference; with another offered archive → caller_reference; the exact receipt → issued (control).
  T6 (pure) = one batch over the serial prestate (E-A47 + the overlay's NEW effects): an issue naming e@1 before
       its admit → caller_reference (no forward match); admit e@1; issue R → issued (C07 + P17 read the same-batch
       entry); R again → duplicate (the same-batch receipt); admit e@2 at expected 1 → admitted (the CAS reads the
       same-batch head); a stale-CAS admit of f@1 → revision_conflict, then an issue naming f@1 → caller_reference (no
       refused match).
  T7 (model) = reopened root: admit + issue receipt R; close + open; a lookup → answer; R again → duplicate; a new
       receipt → issued; an unretained tuple → caller_reference.
  T9 (pure) = admission CAS vs duplicate: (id, 1) again at expected 0 → revision_conflict (CAS outranks duplicate); at
       expected 1 → duplicate; a new id at expected 0 → admitted; (id, 2) at expected MAX (2^53 − 1) →
       revision_conflict.
  T10 (pure) = refusal rank at a miss (contract: "not-found `entryAt` remains vacuous in its caller-binding
       quantifiers before `.missingEntry`"): a lookup with other terms | a check offering another archive → at the
       retained tuple caller_reference (control: the binding is checked), at an absent revision of that id
       missing_entry (vacuous); an absent revision whose issuance names another tuple → caller_reference (a guard
       outside the entry quantifiers still outranks missing_entry).
These pass on every driver whose decisions equal the frozen chain (A1 is a proved refactor): their credit is the
mutants each one kills (`.scratch/u4/w3/storewalk/sw-a1-plan.md` § A1c).
Usage (vflab, repo root): python3 -I tests/store/model/a1-cases.py DRIVER BLIND [T1 T4 T6 T7 T9 T10]. rc 0 = every
selected case passed; 1 = a case failed (its error printed); 2 = usage."""
from __future__ import annotations

import importlib
import importlib.util
import sys
import traceback
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
MAX = 9007199254740991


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


def scene(ctx: Any, session: Any) -> tuple[Any, Any, Any]:
    """A provisioned World + its candidate facts + the retained request every issue-reference binds."""
    w = ctx.model.World(session)
    facts = importlib.import_module("TestsU4.candidates").Candidates(w)
    facts.provision()
    w.batch([w.request(statement="a1-cases retained request")])
    return w, facts, w.actual_audits[-1]["record"]


def issue(w: Any, facts: Any, r0: Any, entry: dict[str, Any], at_ms: int) -> dict[str, Any]:
    receipt = importlib.import_module("TestsU4.issue_fixture").delivery(w, r0, entry, facts.profile_ref, at_ms=at_ms)
    return {"type": "issue-reference", "caller_id": w.actor()["caller_id"], "receipt": receipt}


def accepted(w: Any, command: dict[str, Any]) -> str:
    return tag(w.batch([command])[0])


def t1(ctx: Any, driver: str) -> None:
    eq = ctx.transport.equal
    with ctx.transport.Harness(Path(driver), timeout=600.0).session("pure") as session:
        w, facts, r0 = scene(ctx, session)
        d1 = facts.draft("a1-t1")
        eq(accepted(w, facts.admit(d1)), "admitted", "revision 1 admitted")
        d2 = facts.draft("a1-t1", 2)  # a draft's evidence segment stamps the next generation: draft right before
        eq(accepted(w, facts.admit(d2)), "admitted", "revision 2 admitted over it")
        for d in (d1, d2):
            n = d.entry["revision"]
            eq(accepted(w, facts.lookup(d.entry)), "answer", f"a lookup naming revision {n} answers")
            eq(accepted(w, facts.check_answer(d.entry)), "answer", f"a check naming revision {n} answers")
        eq(accepted(w, issue(w, facts, r0, d1.entry, 1)), "issued", "C07 + P17 for the older tuple after revision 2")
        w.close()


def t4(ctx: Any, driver: str) -> None:
    eq = ctx.transport.equal
    with ctx.transport.Harness(Path(driver), timeout=600.0).session("pure") as session:
        w, facts, r0 = scene(ctx, session)
        d = facts.draft("a1-t4")
        eq(accepted(w, facts.admit(d)), "admitted", "the entry is retained")
        other = w.stage_blob(b"a1-cases another archive\x00")
        eq(tag(raw(session, issue(w, facts, r0, {**d.entry, "terms": "a1-cases other terms"}, 1))),
           "error:caller_reference", "a retained tuple with other terms is refused at P17")
        eq(tag(raw(session, issue(w, facts, r0, {**d.entry, "archive": other}, 2))), "error:caller_reference",
           "a retained tuple offering another archive is refused at P17")
        eq(accepted(w, issue(w, facts, r0, d.entry, 3)), "issued", "the exact receipt is issued (control)")
        w.close()


def t6(ctx: Any, driver: str) -> None:
    eq = ctx.transport.equal
    with ctx.transport.Harness(Path(driver), timeout=600.0).session("pure") as session:
        w, facts, r0 = scene(ctx, session)
        # every draft stamps the next generation = this batch's one generation
        d1, d2, f = facts.draft("a1-t6"), facts.draft("a1-t6", 2), facts.draft("a1-t6-f")
        early = issue(w, facts, r0, d1.entry, 0)
        first = issue(w, facts, r0, d1.entry, 1)
        stale = facts.admit(f)
        stale["expected_revision"] = 1
        got = w.batch([early, facts.admit(d1), first, first, facts.admit(d2), stale, issue(w, facts, r0, f.entry, 2)])
        eq([tag(r) for r in got], ["error:caller_reference", "admitted", "issued", "error:duplicate", "admitted",
                                   "error:revision_conflict", "error:caller_reference"],
           "one batch: no forward match, the same-batch entry + receipt + head, no refused match")
        w.close()


def t7(ctx: Any, driver: str) -> None:
    eq = ctx.transport.equal
    with ctx.transport.Harness(Path(driver), timeout=600.0).session("model") as session:
        w, facts, r0 = scene(ctx, session)
        d = facts.draft("a1-t7")
        eq(accepted(w, facts.admit(d)), "admitted", "the entry is retained")
        first = issue(w, facts, r0, d.entry, 0)
        eq(accepted(w, first), "issued", "receipt R issued before the reopen")
        w.close()
        eq(session.send({"op": "open"}).header.get("decision"), "ok", "startup reopens the sealed root")
        eq(accepted(w, facts.lookup(d.entry)), "answer", "the reopened root's entry map answers the lookup")
        eq(tag(raw(session, first)), "error:duplicate", "the reopened root's receipt set holds R")
        eq(accepted(w, issue(w, facts, r0, d.entry, 1)), "issued", "a new receipt after the reopen is issued")
        eq(tag(raw(session, issue(w, facts, r0, facts.draft("a1-t7-ghost").entry, 2))), "error:caller_reference",
           "an unretained tuple stays refused after the reopen")
        w.close()


def t9(ctx: Any, driver: str) -> None:
    eq = ctx.transport.equal
    with ctx.transport.Harness(Path(driver), timeout=600.0).session("pure") as session:
        w, facts, _ = scene(ctx, session)
        d = facts.draft("a1-t9")
        eq(accepted(w, facts.admit(d)), "admitted", "revision 1 admitted")
        stale, same = facts.admit(d), facts.admit(d)
        stale["expected_revision"], same["expected_revision"] = 0, 1
        eq(tag(raw(session, stale)), "error:revision_conflict", "a stale CAS outranks the duplicate identity")
        eq(tag(raw(session, same)), "error:duplicate", "the existing identity at the right CAS is a duplicate")
        eq(accepted(w, facts.admit(facts.draft("a1-t9-new"))), "admitted", "a new id's CAS reads 0")
        top = facts.admit(facts.draft("a1-t9", 2))
        top["expected_revision"] = MAX
        eq(tag(raw(session, top)), "error:revision_conflict", "expected = MAX against a latest revision of 1")
        w.close()


def t10(ctx: Any, driver: str) -> None:
    eq = ctx.transport.equal
    with ctx.transport.Harness(Path(driver), timeout=600.0).session("pure") as session:
        w, facts, _ = scene(ctx, session)
        d = facts.draft("a1-t10")
        eq(accepted(w, facts.admit(d)), "admitted", "revision 1 retained")
        terms = {**d.entry, "terms": "a1-cases other terms"}
        offer = {**d.entry, "archive": w.stage_blob(b"a1-cases another archive\x00")}
        eq(tag(raw(session, facts.lookup(terms))), "error:caller_reference",
           "control: a lookup of the retained tuple with other terms fails its binding")
        eq(tag(raw(session, facts.lookup({**terms, "revision": 9}))), "error:missing_entry",
           "the same terms at an absent revision: the binding quantifiers are vacuous")
        eq(tag(raw(session, facts.check_answer(offer))), "error:caller_reference",
           "control: a check of the retained tuple offering another archive fails its binding")
        eq(tag(raw(session, facts.check_answer({**offer, "revision": 9}))), "error:missing_entry",
           "the same offer at an absent revision: missing_entry")
        miss = facts.lookup({**d.entry, "revision": 9})
        miss["issuance"] = facts.issuance(miss["context"], {**d.entry, "revision": 8}, outcome="hit")
        eq(tag(raw(session, miss)), "error:caller_reference",
           "an absent revision whose issuance names another tuple: that guard outranks missing_entry")
        w.close()


CASES = {"T1": t1, "T4": t4, "T6": t6, "T7": t7, "T9": t9, "T10": t10}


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
            print(f"a1-case {name} PASS")
        except Exception as e:  # a failed check or a driver error = this case's FAIL
            bad += 1
            print(f"a1-case {name} FAIL {type(e).__name__}: {e}")
            traceback.print_exc(limit=3)
    print(f"a1-cases bad={bad}")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
