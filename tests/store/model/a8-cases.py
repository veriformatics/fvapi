#!/usr/bin/env python3
"""SW-A8 targeted cases (contract `| SW-A8 |` test clauses the blind suite of record leaves partial or undriven;
researcher-36 map T4 T5 T7 T8 T10 T11 + the direct same-batch pair T2 (with T3's later commit) + the repeat T6;
T12's broken closure on an exact repeat (rows repeat-*) + T13's C09 aliases = the seam `tests/store/model/A8Seam.lean`: physical
validation refuses them before the membership test). Setup + every accepted command go through the blind suite's
oracle-checked World (its serial oracle models C06's committed-challenge rule + C09's no-op); a refusal the World
is not asked to model is a raw send (a refusal changes no state: the next oracle-checked batch exposes an effect).
  T2 (pure) = one batch [C09 of a staged challenge, C06 naming it] → provisioned, caller_reference (a batch's own
       provision never qualifies C06); the next batch's C06 → admitted (a later committed C09).
  T4 (pure) = a staged-only challenge: C06 → caller_reference; its C09 → provisioned with ONE new authority effect
       (not a no-op); then the C06 → admitted.
  T5 (pure) = receipt challenge misses on an otherwise valid C06 tuple (the entry + receipt restaged around the
       altered ref): (a) a never-seen sha256; (b) the committed PROFILE's digest + length under kind challenge;
       (c) the committed challenge's digest with length + 1 → caller_reference each; control: the exact ref →
       admitted.
  T6 (pure) = C09 repeat across batches: the committed profile and the committed challenge again → provisioned,
       no new authority effect.
  T7 (pure) = C09 exact repeat within ONE batch → provisioned, provisioned with one effect; a non-founder repeat in
       the batch that provisions the ref → provisioned, caller_reference (the founder guard runs on a repeat).
  T8 (pure) = a refused C09 (non-founder) leaves the ref absent: C06 naming it → caller_reference; the valid C09 →
       one effect; then the C06 → admitted.
  T10 (model) = after close + open: a committed challenge still qualifies C06 → admitted; its C09 repeat → no
       effect; a staged-only challenge → caller_reference.
  T11 (pure) = refusal rank: a staged-only challenge + a stale CAS → caller_reference (provenance precedes the
       CAS); the committed challenge + the same stale CAS → revision_conflict.
These pass on every driver whose decisions equal the frozen predicates (A8 is a proved refactor): their credit is
the mutants each one kills (`.claude/rules/a8-cases.md`).
Usage (vflab, repo root): python3 -I tests/store/model/a8-cases.py DRIVER BLIND [T2 T4 T5 T6 T7 T8 T10 T11].
rc 0 = every selected case passed; 1 = a case failed (its error printed); 2 = usage."""
from __future__ import annotations

import hashlib
import importlib
import importlib.util
import sys
import traceback
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
FOUNDER, STRANGER = "founder", "another-founder"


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


def tags(results: list[dict[str, Any]]) -> list[str]:
    return [tag(r) for r in results]


def candidates(w: Any) -> Any:
    return importlib.import_module("TestsU4.candidates").Candidates(w)


def scene(ctx: Any, session: Any) -> tuple[Any, Any]:
    """A World whose profile + challenge are committed (ops 1–2 = generation 1) + its candidate facts."""
    w = ctx.model.World(session)
    facts = candidates(w)
    facts.provision()
    return w, facts


def other(w: Any, label: str) -> Any:
    """Candidates over another challenge source: its challenge is staged, never provisioned (the same profile)."""
    c = candidates(w)
    c.source = f"a8-cases staged challenge {label}\n".encode()
    c.descriptors()
    return c


def provision(record: dict[str, Any], caller: str = FOUNDER) -> dict[str, Any]:
    return {"type": "provision", "caller_id": caller, "record": record}


def altered(w: Any, d: Any, challenge: dict[str, Any]) -> Any:
    """d's admission tuple restaged around another challenge ref: the receipt names it, the entry names that
    receipt (every other field kept: the typed guards before C06's challenge conjunct pass as for d)."""
    draft = importlib.import_module("TestsU4.candidates").Draft
    payload = w.oracle.objects[("admission-receipt", d.receipt["sha256"])]
    receipt = w.stage_record("admission-receipt", {**payload, "challenge": challenge})
    entry = {**d.entry, "admission": receipt}
    return draft(entry, w.stage_record("entry-revision", entry), receipt, d.evidence)


def harness(ctx: Any, driver: str, backend: str) -> Any:
    return ctx.transport.Harness(Path(driver), timeout=600.0).session(backend)


def t2(ctx: Any, driver: str) -> None:
    eq = ctx.transport.equal
    with harness(ctx, driver, "pure") as session:
        w, _ = scene(ctx, session)
        o = other(w, "t2")
        eq(tags(w.batch([provision(o.challenge_ref), o.admit(o.draft("a8-t2"))])),
           ["provisioned", "error:caller_reference"], "a batch's own provision never qualifies C06")
        eq(tags(w.batch([o.admit(o.draft("a8-t2"))])), ["admitted"], "the committed provision qualifies C06")
        w.close()


def t4(ctx: Any, driver: str) -> None:
    eq = ctx.transport.equal
    with harness(ctx, driver, "pure") as session:
        w, _ = scene(ctx, session)
        o = other(w, "t4")
        eq(tag(raw(session, o.admit(o.draft("a8-t4")))), "error:caller_reference",
           "a staged-only challenge does not qualify C06")
        before = w.state.operation
        eq(tags(w.batch([provision(o.challenge_ref)])), ["provisioned"], "C09 of the staged ref")
        eq(w.state.operation, before + 1, "the staged ref's C09 = one new authority effect (not a no-op)")
        eq(tags(w.batch([o.admit(o.draft("a8-t4"))])), ["admitted"], "the committed provision qualifies C06")
        w.close()


def t5(ctx: Any, driver: str) -> None:
    eq = ctx.transport.equal
    with harness(ctx, driver, "pure") as session:
        w, facts = scene(ctx, session)
        d = facts.draft("a8-t5")
        c, p = facts.challenge_ref, facts.profile_ref
        unseen = {**c, "sha256": hashlib.sha256(b"a8-cases never-seen challenge").hexdigest()}
        for label, ref in (("(a) a never-seen sha256", unseen),
                           ("(b) the profile's digest + length under kind challenge",
                            {"kind": "challenge", "sha256": p["sha256"], "bytes": p["bytes"]}),
                           ("(c) the challenge's digest with length + 1", {**c, "bytes": c["bytes"] + 1})):
            eq(tag(raw(session, facts.admit(altered(w, d, ref)))), "error:caller_reference", label)
        eq(tags(w.batch([facts.admit(d)])), ["admitted"], "control: the exact committed ref")
        w.close()


def t6(ctx: Any, driver: str) -> None:
    eq = ctx.transport.equal
    with harness(ctx, driver, "pure") as session:
        w, facts = scene(ctx, session)
        before = w.state.operation
        eq(tags(w.batch([provision(facts.profile_ref)])), ["provisioned"], "the committed profile again")
        eq(tags(w.batch([provision(facts.challenge_ref)])), ["provisioned"], "the committed challenge again")
        eq(w.state.operation, before, "a repeat C09 across batches = no authority effect")
        w.close()


def t7(ctx: Any, driver: str) -> None:
    eq = ctx.transport.equal
    with harness(ctx, driver, "pure") as session:
        w, _ = scene(ctx, session)
        o = other(w, "t7")
        before = w.state.operation
        eq(tags(w.batch([provision(o.challenge_ref), provision(o.challenge_ref)])),
           ["provisioned", "provisioned"], "the same C09 twice in one batch")
        eq(w.state.operation, before + 1, "one authority effect: the second = a no-op")
        o2 = other(w, "t7b")
        eq(tags(w.batch([provision(o2.challenge_ref), provision(o2.challenge_ref, STRANGER)])),
           ["provisioned", "error:caller_reference"], "a non-founder repeat in the same batch is refused")
        eq(w.state.operation, before + 2, "the founder's provision alone took effect")
        w.close()


def t8(ctx: Any, driver: str) -> None:
    eq = ctx.transport.equal
    with harness(ctx, driver, "pure") as session:
        w, _ = scene(ctx, session)
        o = other(w, "t8")
        eq(tag(raw(session, provision(o.challenge_ref, STRANGER))), "error:caller_reference", "a refused C09")
        eq(tag(raw(session, o.admit(o.draft("a8-t8")))), "error:caller_reference",
           "the refused C09 left the ref absent")
        before = w.state.operation
        eq(tags(w.batch([provision(o.challenge_ref)])), ["provisioned"], "the valid retry")
        eq(w.state.operation, before + 1, "the retry = one authority effect")
        eq(tags(w.batch([o.admit(o.draft("a8-t8"))])), ["admitted"], "the committed provision qualifies C06")
        w.close()


def t10(ctx: Any, driver: str) -> None:
    eq = ctx.transport.equal
    with harness(ctx, driver, "model") as session:
        w, _ = scene(ctx, session)
        o = other(w, "t10")
        eq(tags(w.batch([provision(o.challenge_ref)])), ["provisioned"], "a second committed challenge")
        w.close()
        eq(session.send({"op": "open"}).header.get("decision"), "ok", "startup reopens the sealed root")
        eq(tags(w.batch([o.admit(o.draft("a8-t10"))])), ["admitted"],
           "after reopen the committed challenge qualifies C06")
        before = w.state.operation
        eq(tags(w.batch([provision(o.challenge_ref)])), ["provisioned"], "its C09 repeat after reopen")
        eq(w.state.operation, before, "the repeat = no authority effect")
        staged = other(w, "t10b")
        eq(tag(raw(session, staged.admit(staged.draft("a8-t10b")))), "error:caller_reference",
           "a staged-only challenge stays unqualified after reopen")
        w.close()


def t11(ctx: Any, driver: str) -> None:
    eq = ctx.transport.equal
    with harness(ctx, driver, "pure") as session:
        w, facts = scene(ctx, session)
        o = other(w, "t11")
        staged = o.admit(o.draft("a8-t11"))
        staged["expected_revision"] = 1
        eq(tag(raw(session, staged)), "error:caller_reference", "provenance precedes the CAS")
        committed = facts.admit(facts.draft("a8-t11c"))
        committed["expected_revision"] = 1
        eq(tag(raw(session, committed)), "error:revision_conflict", "the committed challenge reaches the CAS")
        w.close()


CASES = {"T2": t2, "T4": t4, "T5": t5, "T6": t6, "T7": t7, "T8": t8, "T10": t10, "T11": t11}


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
            print(f"a8-case {name} PASS")
        except Exception as e:  # a failed check or a driver error = this case's FAIL
            bad += 1
            print(f"a8-case {name} FAIL {type(e).__name__}: {e}")
            traceback.print_exc(limit=3)
    print(f"a8-cases bad={bad}")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
