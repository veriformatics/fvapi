#!/usr/bin/env python3
"""E-A87: the receipt of a certified check may leave its answer out (docs/contracts/U4-tables.md P17, C04, C07; docs/contracts/U10-check.md E2). The
accepted commands are raw sends: the blind suite's World knows the receipt with its answer alone.
  T1 (pure, model) = a certified check whose receipt offers archive + certificate and names no answer -> answer; the receipt reads back as it was
       sent, after a reopen too (model).
  T2 (pure) = the same receipt with the offers swapped, another certificate, the archive or the certificate alone -> caller_reference.
  T3 (pure) = its receipt names another committed answer -> caller_reference; its own -> answer (control).
  T4 (pure) = a lookup, a compiled + a failed check whose receipts offer two and name no answer -> caller_reference.
  T5 (model) = issue-reference over the audit of a committed certified check, archive + certificate offered: without its answer ->
       caller_reference (staged or not, a duplicate of the committed receipt, an owner that refuses all); with it -> issued (control).
Red before E-A87: T1 (caller_reference), T5's duplicate + the owner's refusal (duplicate, owner_rejected).
Usage (vflab, repo root): python3 -I tests/store/model/certified-cases.py DRIVER BLIND [T1 ...]. rc 0 = every selected case passed."""
from __future__ import annotations

import copy
import importlib.util
import json
import sys
import traceback
from pathlib import Path
from typing import Any

spec = importlib.util.spec_from_file_location("a1_cases", Path(__file__).resolve().parent / "a1-cases.py")
assert spec is not None and spec.loader is not None
a1 = importlib.util.module_from_spec(spec)
sys.modules["a1_cases"] = a1
spec.loader.exec_module(a1)
raw, tag, REFUSED = a1.raw, a1.tag, "error:caller_reference"


def world(ctx: Any, session: Any) -> tuple[Any, Any, dict[str, Any]]:
    w, facts, _ = a1.scene(ctx, session)
    draft = facts.draft("certified")
    ctx.transport.equal(a1.accepted(w, facts.admit(draft)), "admitted", "the checker's entry is retained")
    return w, facts, draft.entry


def receipt(w: Any, command: dict[str, Any]) -> dict[str, Any]:
    return w.oracle.objects["delivery-receipt", command["issuance"]["sha256"]]


def staged(w: Any, payload: dict[str, Any]) -> dict[str, Any]:
    """A receipt of this payload; None = a field left out."""
    return w.stage_record("delivery-receipt", {name: value for name, value in payload.items() if value is not None})


def varied(w: Any, command: dict[str, Any], **changes: Any) -> dict[str, Any]:
    return {**command, "issuance": staged(w, {**receipt(w, command), **changes})}


def certified(facts: Any, entry: dict[str, Any], data: bytes) -> dict[str, Any]:
    return facts.check_answer(entry, status="kernel_certificate", data=data)


def t1(ctx: Any, driver: str) -> None:
    eq = ctx.transport.equal
    for backend in ("pure", "model"):
        with ctx.transport.Harness(Path(driver), timeout=600.0).session(backend) as session:
            w, facts, entry = world(ctx, session)
            command = varied(w, certified(facts, entry, b"one"), answer=None)
            eq(tag(raw(session, command)), "answer", f"{backend}: a certified check without its answer's name")

            def read(pin: str, command: dict[str, Any] = command, session: Any = session) -> dict[str, Any]:
                session.send({"op": "pin", "pin": pin}).ok()
                reply = session.send({"op": "read-object", "pin": pin, "reference": command["issuance"]})
                session.send({"op": "release", "pin": pin}).ok()
                return json.loads(reply.bodies[reply.ok()["data"]])["payload"]
            eq(read("0" * 31 + "a"), {name: value for name, value in receipt(w, command).items() if name != "answer"}, f"{backend}: the receipt")
            if backend == "model":
                session.send({"op": "close"}).ok()
                eq(session.send({"op": "open"}).header.get("decision"), "ok", "startup takes the store")
                eq("answer" in read("0" * 31 + "b"), False, "the receipt after the reopen")
            session.send({"op": "close"}).ok()


def t2(ctx: Any, driver: str) -> None:
    eq = ctx.transport.equal
    with ctx.transport.Harness(Path(driver), timeout=600.0).session("pure") as session:
        w, facts, entry = world(ctx, session)
        command = certified(facts, entry, b"two")
        archive, certificate = receipt(w, command)["offered"]
        other = w.stage_blob(b"another certificate")
        for name, offered in (("swapped", [certificate, archive]), ("another certificate", [archive, other]), ("the archive alone", [archive]),
                              ("the certificate alone", [certificate]), ("the archive twice", [archive, archive])):
            eq(tag(raw(session, varied(w, command, answer=None, offered=offered))), REFUSED, name)
        eq(tag(raw(session, varied(w, command, answer=None))), "answer", "archive + certificate (control)")
        w.close()


def t3(ctx: Any, driver: str) -> None:
    eq = ctx.transport.equal
    with ctx.transport.Harness(Path(driver), timeout=600.0).session("pure") as session:
        w, facts, entry = world(ctx, session)
        first = certified(facts, entry, b"first")
        eq(a1.accepted(w, first), "answer", "a certified check that names its answer (control)")
        second = certified(facts, entry, b"second")  # the refusal comes behind the draw of its answer's id: the World is one behind after it
        eq(tag(raw(session, varied(w, second, answer=receipt(w, first)["answer"]))), REFUSED, "another answer's name")
        session.send({"op": "close"}).ok()


def t4(ctx: Any, driver: str) -> None:
    eq = ctx.transport.equal
    with ctx.transport.Harness(Path(driver), timeout=600.0).session("pure") as session:
        w, facts, entry = world(ctx, session)
        extra = w.stage_blob(b"offered with no right")
        for name, make in (("a lookup", lambda: facts.lookup(entry)), ("a compiled check", lambda: facts.check_answer(entry, data=b"three")),
                           ("a failed check", lambda: facts.check_answer(entry, status="failed", data=b"four"))):
            command = make()
            both = varied(w, command, offered=[*receipt(w, command)["offered"], extra])
            eq(tag(raw(session, both)), REFUSED, f"{name} that offers two")
            eq(a1.accepted(w, command), "answer", f"{name} (control)")
        w.close()


def t5(ctx: Any, driver: str) -> None:
    eq = ctx.transport.equal
    with ctx.transport.Harness(Path(driver), timeout=600.0).session("model") as session:
        w, facts, entry = world(ctx, session)
        first = certified(facts, entry, b"five")
        eq(a1.accepted(w, first), "answer", "a certified check that names its answer")
        full = receipt(w, first)

        def issue(**changes: Any) -> str:
            return tag(raw(session, {"type": "issue-reference", "caller_id": full["caller_id"], "receipt": staged(w, {**full, **changes})}))
        eq(issue(answer=None, at_ms=1), REFUSED, "archive + certificate, no answer")
        lost = {"bytes": 3, "sha256": "ab" * 32}
        eq(issue(answer=None, at_ms=2, offered=[full["offered"][0], lost]), REFUSED, "a certificate that nobody staged, no answer")
        bare = varied(w, certified(facts, entry, b"six"), answer=None)
        given = tag(raw(session, bare))
        again = {"type": "issue-reference", "caller_id": full["caller_id"], "receipt": bare["issuance"]}
        eq((given, tag(raw(session, again))), ("answer", REFUSED), "the committed receipt of a certified check once more")
        eq(issue(at_ms=3), "issued", "with its answer's name (control)")
        config = copy.deepcopy(w.configuration)
        config["owner_policy"]["allow"] = False
        session.send({"op": "close"}).ok()
        session.send(config).ok()
        eq(session.send({"op": "open"}).header.get("decision"), "ok", "the store under an owner that refuses all")
        eq(issue(answer=None, at_ms=4), REFUSED, "the form comes before what the owner says")
        eq(issue(at_ms=5), "error:owner_rejected", "the owner refuses all (control)")
        session.send({"op": "close"}).ok()


CASES = {"T1": t1, "T2": t2, "T3": t3, "T4": t4, "T5": t5}


def main(argv: list[str]) -> int:
    if len(argv) < 2 or any(name not in CASES for name in argv[2:]):
        print(__doc__, file=sys.stderr)
        return 2
    driver, blind, names = argv[0], argv[1], argv[2:] or list(CASES)
    ctx, bad = a1.hp.Ctx(blind), 0
    for name in names:
        try:
            CASES[name](ctx, driver)
            print(f"certified-case {name} PASS")
        except Exception as e:  # a failed check or a driver error = this case's FAIL
            bad += 1
            print(f"certified-case {name} FAIL {type(e).__name__}: {e}")
            traceback.print_exc(limit=3)
    print(f"certified-cases bad={bad}")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
