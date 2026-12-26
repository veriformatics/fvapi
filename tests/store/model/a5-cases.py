#!/usr/bin/env python3
"""SW-A5 targeted cases (contract `| SW-A5 |` test clauses the blind suite of record leaves partial or undriven;
researcher-35 map T1 T3 T5 T6 T7 T11 T12 T13 T14 + advisor 1201a's reopen case TR; T8's malformed groups + T9's MAX
= the seam `tests/store/model/A5Seam.lean`). Setup + every accepted command go through the blind suite's
oracle-checked World (its SerialOracle models historical + working bases); refused commands are raw sends (a refusal
changes no state).
  T1 (pure) = genesis basis: before any entry a genesis basis passes (an absent entry → missing_entry); after a
       successful admit the genesis basis relabelled to the current catalog → stale_basis.
  T3 (pure) = an accepted HISTORICAL committed boundary: the basis saved right after an admit, then a catalog-neutral
       group, then a lookup + a check at the saved basis (decision op = current) → answer, answer.
  T5 (pure) = an earlier working op in one batch: [request, request, lookup at (generation + 1, the first request's
       op, decision = the second's)] → created, created, answer.
  T6 (pure) = stale after a successful admit: (a) next batch, the old basis + the old expected catalog → stale_basis;
       (b) next batch, the old op relabelled to the current catalog → stale_basis (the seal's last-entry advance);
       (c) one batch [admit, lookup at the pre-admit head relabelled to the post-admit catalog] → admitted,
       stale_basis (the overlay's last-entry advance).
  T7 (pure) = a refused admit does not advance: the saved basis, a refused admit (stale CAS), the saved basis again
       → answer.
  T11 (pure) = absent groups: (a) generation G + 2 at the current op → stale_basis; (b) the working label G + 1 on
       the committed boundary op → stale_basis (the working range is strict).
  T12 (pure) = an older committed group (ops 4–7 of group 3, one later group): (a) its interior op 6 → stale_basis;
       (b) its boundary op 7 → answer; (c) its first op 4 → stale_basis.
  T13 (pure) = C08's exact-current requirement: (a) a semantic failure at the committed head after a committed batch
       → recorded_failure; (b) at a lookup-valid older boundary → stale_basis; (c) [request, a semantic failure at
       the working op] → created, recorded_failure.
  T14 (pure) = refusal rank: a stale basis + an issuance naming another tuple → caller_reference (the binding guard
       precedes the basis); a stale basis + an absent revision → stale_basis (the basis precedes missing_entry).
  TR (model) = the startup-built index past the head: admit, a neutral group (saved boundary), another group; close +
       open; (i) the saved older boundary → answer; (ii) its interior op → stale_basis; (iii) group 1's boundary
       (op 2, before the entry) relabelled to the current catalog → stale_basis; (iv) the current head → answer.
These pass on every driver whose decisions equal the frozen guard (A5 is a proved refactor): their credit is the
mutants each one kills (`.scratch/u4/w3/storewalk/sw-a5-plan.md` § A5c).
  E80 (pure + model) = E-A80: one session of answers + failures at genesis, at a committed head, behind an effect, behind
       a noop, behind an admission, in a batch + in a queue, played twice: with each serial position supplied, then with
       those members left out → the same replies, records + effects. Any other omission or a null there = a usage exit.
Usage (vflab, repo root): python3 -I tests/store/model/a5-cases.py DRIVER BLIND [T1 T3 T5 T6 T7 T11 T12 T13 T14 TR E80].
rc 0 = every selected case passed; 1 = a case failed (its error printed); 2 = usage."""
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


def tags(results: list[dict[str, Any]]) -> list[str]:
    return [tag(r) for r in results]


def scene(ctx: Any, session: Any) -> tuple[Any, Any]:
    """A provisioned World (group 1 = the provision's 2 events) + its candidate facts."""
    w = ctx.model.World(session)
    facts = importlib.import_module("TestsU4.candidates").Candidates(w)
    facts.provision()
    return w, facts


def neutral(w: Any, n: int, label: str) -> None:
    """One committed catalog-neutral group of n requests."""
    w.batch([w.request(statement=f"a5-cases {label} {i}") for i in range(n)])


def at(facts: Any, w: Any, entry: dict[str, Any], basis: dict[str, Any], *, check: bool = False) -> dict[str, Any]:
    """A lookup (or a check) of entry at an explicit basis; decision op + expected catalog = the current ones."""
    command = facts.check_answer(entry) if check else facts.lookup(entry)
    command["basis"] = {**basis, "decision_operation": w.state.operation}
    command["expected_catalog_revision"] = w.state.catalog
    return command


def failure(w: Any, basis: dict[str, Any]) -> dict[str, Any]:
    context = w.context("check", b"\x00\xff\x0a", route_captures={"id": "missing"})
    return {"type": "semantic-failure", "context": context, "route": "check", "status": 404,
            "outcome": "unknown_entry", "basis": basis}


def harness(ctx: Any, driver: str, backend: str) -> Any:
    return ctx.transport.Harness(Path(driver), timeout=600.0).session(backend)


def t1(ctx: Any, driver: str) -> None:
    eq = ctx.transport.equal
    with harness(ctx, driver, "pure") as session:
        w, facts = scene(ctx, session)
        d = facts.draft("a5-t1")
        genesis = {**w.state.basis(), "generation": 0, "operation": 0}
        eq(tag(raw(session, at(facts, w, d.entry, genesis))), "error:missing_entry",
           "before any entry the genesis basis passes (the absent entry is refused after it)")
        eq(tag(w.batch([facts.admit(d)])[0]), "admitted", "the entry is retained")
        eq(tag(raw(session, at(facts, w, d.entry, {**genesis, "catalog_revision": w.state.catalog}))),
           "error:stale_basis", "after a successful admit the genesis basis is superseded")
        w.close()


def t3(ctx: Any, driver: str) -> None:
    eq = ctx.transport.equal
    with harness(ctx, driver, "pure") as session:
        w, facts = scene(ctx, session)
        d = facts.draft("a5-t3")
        eq(tag(w.batch([facts.admit(d)])[0]), "admitted", "the entry is retained")
        saved = w.state.basis()
        neutral(w, 3, "t3")
        eq(tags(w.batch([at(facts, w, d.entry, saved)])), ["answer"], "a lookup at the saved older boundary")
        eq(tags(w.batch([at(facts, w, d.entry, saved, check=True)])), ["answer"], "a check at the saved boundary")
        w.close()


def t5(ctx: Any, driver: str) -> None:
    eq = ctx.transport.equal
    with harness(ctx, driver, "pure") as session:
        w, facts = scene(ctx, session)
        d = facts.draft("a5-t5")
        eq(tag(w.batch([facts.admit(d)])[0]), "admitted", "the entry is retained")
        cur = w.state.basis()
        working = {**cur, "generation": cur["generation"] + 1, "operation": cur["operation"] + 1,
                   "decision_operation": cur["operation"] + 2}
        look = facts.lookup(d.entry)
        look["basis"] = working
        eq(tags(w.batch([w.request(statement="a5-cases t5 1"), w.request(statement="a5-cases t5 2"), look])),
           ["created", "created", "answer"], "an earlier working op in the same batch")
        w.close()


def t6(ctx: Any, driver: str) -> None:
    eq = ctx.transport.equal
    with harness(ctx, driver, "pure") as session:
        w, facts = scene(ctx, session)
        d1 = facts.draft("a5-t6-1")
        eq(tag(w.batch([facts.admit(d1)])[0]), "admitted", "e1 retained")
        old = w.state.basis()
        eq(tag(w.batch([facts.admit(facts.draft("a5-t6-2"))])[0]), "admitted", "e2 retained (next batch)")
        stale = at(facts, w, d1.entry, old)
        stale["expected_catalog_revision"] = old["catalog_revision"]
        eq(tag(raw(session, stale)), "error:stale_basis", "(a) the old basis + the old expected catalog")
        eq(tag(raw(session, at(facts, w, d1.entry, {**old, "catalog_revision": w.state.catalog}))),
           "error:stale_basis", "(b) the old op relabelled to the current catalog (next batch)")
        cur = w.state.basis()
        look = facts.lookup(d1.entry)
        look["basis"] = {**cur, "catalog_revision": cur["catalog_revision"] + 1,
                         "decision_operation": cur["operation"] + 1}
        look["expected_catalog_revision"] = cur["catalog_revision"] + 1
        eq(tags(w.batch([facts.admit(facts.draft("a5-t6-3")), look])), ["admitted", "error:stale_basis"],
           "(c) one batch: the pre-admit head relabelled to the post-admit catalog")
        w.close()


def t7(ctx: Any, driver: str) -> None:
    eq = ctx.transport.equal
    with harness(ctx, driver, "pure") as session:
        w, facts = scene(ctx, session)
        d = facts.draft("a5-t7")
        eq(tag(w.batch([facts.admit(d)])[0]), "admitted", "the entry is retained")
        saved = w.state.basis()
        refused = facts.admit(facts.draft("a5-t7-x"))
        refused["expected_revision"] = 1
        eq(tag(raw(session, refused)), "error:revision_conflict", "a refused admit (stale CAS)")
        eq(tags(w.batch([at(facts, w, d.entry, saved)])), ["answer"], "the saved basis still answers")
        w.close()


def t11(ctx: Any, driver: str) -> None:
    eq = ctx.transport.equal
    with harness(ctx, driver, "pure") as session:
        w, facts = scene(ctx, session)
        d = facts.draft("a5-t11")
        eq(tag(w.batch([facts.admit(d)])[0]), "admitted", "the entry is retained")
        cur = w.state.basis()
        eq(tag(raw(session, at(facts, w, d.entry, {**cur, "generation": cur["generation"] + 2}))),
           "error:stale_basis", "(a) generation G + 2")
        eq(tag(raw(session, at(facts, w, d.entry, {**cur, "generation": cur["generation"] + 1}))),
           "error:stale_basis", "(b) the working label on the committed boundary op")
        w.close()


def t12(ctx: Any, driver: str) -> None:
    eq = ctx.transport.equal
    with harness(ctx, driver, "pure") as session:
        w, facts = scene(ctx, session)
        d = facts.draft("a5-t12")
        eq(tag(w.batch([facts.admit(d)])[0]), "admitted", "the entry is retained (group 2, op 3)")
        neutral(w, 4, "t12a")
        group3 = w.state.basis()
        eq((group3["generation"], group3["operation"]), (3, 7), "group 3 = ops 4–7")
        neutral(w, 2, "t12b")
        eq(tag(raw(session, at(facts, w, d.entry, {**group3, "operation": 6}))), "error:stale_basis",
           "(a) an older group's interior op")
        eq(tags(w.batch([at(facts, w, d.entry, group3)])), ["answer"], "(b) its boundary op")
        eq(tag(raw(session, at(facts, w, d.entry, {**group3, "operation": 4}))), "error:stale_basis",
           "(c) its first op")
        w.close()


def t13(ctx: Any, driver: str) -> None:
    eq = ctx.transport.equal
    with harness(ctx, driver, "pure") as session:
        w, facts = scene(ctx, session)
        d = facts.draft("a5-t13")
        eq(tag(w.batch([facts.admit(d)])[0]), "admitted", "the entry is retained")
        older = w.state.basis()
        neutral(w, 2, "t13")
        eq(tags(w.batch([failure(w, w.state.basis())])), ["recorded_failure"], "(a) at the committed head")
        eq(tag(raw(session, failure(w, {**older, "decision_operation": w.state.operation}))), "error:stale_basis",
           "(b) at a lookup-valid older boundary")
        cur = w.state.basis()
        working = {**cur, "generation": cur["generation"] + 1, "operation": cur["operation"] + 1,
                   "decision_operation": cur["operation"] + 1}
        eq(tags(w.batch([w.request(statement="a5-cases t13"), failure(w, working)])),
           ["created", "recorded_failure"], "(c) at the working op")
        w.close()


def t14(ctx: Any, driver: str) -> None:
    eq = ctx.transport.equal
    with harness(ctx, driver, "pure") as session:
        w, facts = scene(ctx, session)
        d = facts.draft("a5-t14")
        eq(tag(w.batch([facts.admit(d)])[0]), "admitted", "the entry is retained")
        stale = {**w.state.basis(), "operation": w.state.operation - 1}
        bound = at(facts, w, d.entry, stale)
        bound["issuance"] = facts.issuance(bound["context"], {**d.entry, "revision": 8}, outcome="hit")
        eq(tag(raw(session, bound)), "error:caller_reference", "the binding guard precedes the basis")
        eq(tag(raw(session, at(facts, w, {**d.entry, "revision": 9}, stale))), "error:stale_basis",
           "the basis precedes missing_entry")
        w.close()


def tr(ctx: Any, driver: str) -> None:
    eq = ctx.transport.equal
    with harness(ctx, driver, "model") as session:
        w, facts = scene(ctx, session)
        d = facts.draft("a5-tr")
        eq(tag(w.batch([facts.admit(d)])[0]), "admitted", "the entry is retained (group 2, op 3)")
        neutral(w, 4, "tr-a")
        group3 = w.state.basis()
        neutral(w, 2, "tr-b")
        w.close()
        eq(session.send({"op": "open"}).header.get("decision"), "ok", "startup reopens the sealed root")
        eq(tags(w.batch([at(facts, w, d.entry, group3)])), ["answer"], "(i) the saved older boundary")
        eq(tag(raw(session, at(facts, w, d.entry, {**group3, "operation": 6}))), "error:stale_basis",
           "(ii) its interior op")
        eq(tag(raw(session, at(facts, w, d.entry, {**group3, "generation": 1, "operation": 2}))),
           "error:stale_basis", "(iii) group 1's boundary relabelled to the current catalog")
        eq(tags(w.batch([at(facts, w, d.entry, w.state.basis())])), ["answer"], "(iv) the current head")
        w.close()


def moved(command: dict[str, Any], steps: int) -> dict[str, Any]:
    """The command as decided STEPS effects behind the committed head it was built at."""
    basis = command["basis"]
    if command["type"] == "semantic-failure" and steps:
        basis = {**basis, "generation": basis["generation"] + 1, "operation": basis["operation"] + steps}
    return {**command, "basis": {**basis, "decision_operation": basis["decision_operation"] + steps}}


def unplace(command: dict[str, Any]) -> None:
    """Takes out what the command's serial position decides."""
    if command["type"] == "semantic-failure":
        del command["basis"]
    else:
        del command["basis"]["decision_operation"]


def positions(ctx: Any, session: Any) -> list[str]:
    """Every kind of position, each reply checked by the World's oracle; the tags of a queue's answers."""
    fresh = ctx.model.World(session)
    eq = ctx.transport.equal
    eq(tags(fresh.batch([failure(fresh, fresh.state.basis())])), ["recorded_failure"], "a failure at genesis")
    facts = importlib.import_module("TestsU4.candidates").Candidates(fresh)
    facts.provision()
    w = fresh
    d = facts.draft("a5-e80")
    eq(tag(w.batch([facts.admit(d)])[0]), "admitted", "the entry is retained")
    keys = {"spec_id": "a5-e80-unknown"}
    commands = [facts.lookup(d.entry), facts.check_answer(d.entry), w.miss(keys), w.miss(keys),
                failure(w, w.state.basis())]
    w.batch([moved(command, steps) for steps, command in enumerate(commands)])
    noop = {"type": "noop", "caller_id": ctx.oracle.FOUNDER}
    w.batch([noop, failure(w, w.state.basis()), noop, moved(facts.lookup(d.entry), 1)])
    w.batch([w.request(statement="a5-e80"), moved(failure(w, w.state.basis()), 1)])
    eq(tags(w.batch([facts.admit(facts.draft("a5-e80-2")), moved(facts.lookup(d.entry), 1)])),
       ["admitted", "error:stale_basis"], "only the position is filled in: an answer older than the catalog is stale")
    commands = [w.request(statement="a5-e80 queued"), *(moved(command, steps) for steps, command in enumerate(
        [w.miss(keys), facts.lookup(d.entry), facts.check_answer(d.entry), failure(w, w.state.basis())], start=1))]
    for number, command in enumerate(commands, start=1):
        eq(session.send({"op": "enqueue", "ticket": f"{number:032x}", "command": command}).header["decision"],
           "pending", "a queued command")
    return tags([item["result"] for item in session.send({"op": "drain"}).ok()["settled"]])


def twice(ctx: Any, driver: str, backend: str) -> None:
    eq = ctx.transport.equal
    sent: list[tuple[Any, Any, Any]] = []
    with harness(ctx, driver, backend) as session:
        send = session.send

        def recorded(request: Any, bodies: Any = None) -> Any:
            reply = send(request, bodies)
            sent.append((copy.deepcopy(request), bodies, reply))
            return reply

        session.send = recorded
        eq(positions(ctx, session), ["created", "answer", "answer", "answer", "recorded_failure"],
           "each queued answer at its own position")
    left = 0
    with harness(ctx, driver, backend) as session:
        for request, bodies, told in sent:
            for command in [*request.get("commands", []), *([request["command"]] if "command" in request else [])]:
                if "basis" in command:
                    unplace(command)
                    left += 1
            reply = session.send(request, bodies)
            eq((reply.header, reply.bodies), (told.header, told.bodies), f"{backend}: the reply to {request['op']}")
    eq(left, 14, "commands that left their position out")


def e80(ctx: Any, driver: str) -> None:
    for backend in ("pure", "model"):
        twice(ctx, driver, backend)
    lacking: list[tuple[str, Any]] = [
        ("a miss without its basis", lambda miss, _: {key: value for key, value in miss.items() if key != "basis"}),
        ("a miss without its operation", lambda miss, _: {**miss, "basis": {
            key: value for key, value in miss["basis"].items() if key != "operation"}}),
        ("a null position", lambda miss, _: {**miss, "basis": {**miss["basis"], "decision_operation": None}}),
        ("a failure's basis without its position", lambda _, failed: {**failed, "basis": {
            key: value for key, value in failed["basis"].items() if key != "decision_operation"}}),
        ("a failure's null basis", lambda _, failed: {**failed, "basis": None})]
    for name, change in lacking:
        with harness(ctx, driver, "pure") as session:
            w, _facts = scene(ctx, session)
            command = change(w.miss({"spec_id": "a5-e80"}), failure(w, w.state.basis()))
            try:
                session.misuse(ctx.transport.frame({"op": "batch", "commands": [command]}, None))
            except Exception as error:
                raise AssertionError(f"{name}: {error}") from error
            session.finish(assert_rc=False)


CASES = {"T1": t1, "T3": t3, "T5": t5, "T6": t6, "T7": t7, "T11": t11, "T12": t12, "T13": t13, "T14": t14,
         "TR": tr, "E80": e80}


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
            print(f"a5-case {name} PASS")
        except Exception as e:  # a failed check or a driver error = this case's FAIL
            bad += 1
            print(f"a5-case {name} FAIL {type(e).__name__}: {e}")
            traceback.print_exc(limit=3)
    print(f"a5-cases bad={bad}")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
