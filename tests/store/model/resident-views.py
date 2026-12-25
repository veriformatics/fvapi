#!/usr/bin/env python3
"""E-A40 C3c resident-view check (run from the repo root; no sudo). argv: DRIVER BLIND_DIR.
Reuses `post-writer-guard.py` (Suite, probe, World builders) by path; every probe = a fresh driver session.

Fixture (gap H): two provision batches, export, R0 = the selected generation's `authority.root` (a history node);
t2 = admit whose staged receipt `evidence` names R0 (count 1, blocks 1, level 0); t1 = request. batch_commands 1,
so t1's installation supersedes R0 in the selected view before t2 runs.
Variants: H = enqueue t1, t2; drain twice. HD = enqueue t1; cancel t1 (detached, still accepted); enqueue t2;
drain twice. HC = enqueue t1, t2; close (close settles the FIFO through drain).
Minima (binary search on batch_retained_bytes): e = every enqueue pending; d = e + the drains (HC: the close)
complete (each ticket settles its own result or typed error; never rc 70 `accepted_batch_reservation`, busy or
stopped).
Assertions (rc 1 + one `FAIL <id>` line each): R1 one contract (e + the outcome at e equal across backends);
R2 an accepted ticket completes at its own admission minimum (pure d = e); R3 the outcome at e completes on each
backend, with the answers t1 + t2 owe: t2 names a record of the wrong meaning, never a missing one, though the view it
runs over no longer selects R0. rc 2 = an outcome outside these classes."""

from __future__ import annotations

import copy
import importlib
import importlib.util
import json
import sys
from pathlib import Path
from typing import Any

spec = importlib.util.spec_from_file_location("pwg", Path(__file__).resolve().parent / "post-writer-guard.py")
assert spec is not None and spec.loader is not None
pwg = importlib.util.module_from_spec(spec)
spec.loader.exec_module(pwg)

TOP = 1 << 27  # past every envelope here (E-A40): a minimum = the envelope, never below the charge
TICKETS = (693001, 693002)
DRAINED = 'drained res:created | err:{"tag": "caller_reference"}'
VARIANTS = {"H": DRAINED, "HD": DRAINED, "HC": "closed"}


class Setup(Exception):
    """The fixture's own provision batches were refused at L."""


def settle(w: Any) -> list[str]:
    out: list[str] = []
    for item in w.session.send({"op": "drain"}).ok()["settled"]:
        r = item["result"]
        out.append("err:" + json.dumps(r["error"], sort_keys=True) if "error" in r else
                   "res:" + str((r.get("result") or {}).get("tag")))
    return out


def enqueue(s: Any, w: Any, ticket: int, command: dict[str, Any]) -> bool:
    ident = s.id128(ticket)
    reply = w.session.send({"op": "enqueue", "ticket": ident, "command": command})
    if pwg.refused(reply):
        return False
    if reply.header != {"op": "enqueue", "decision": "pending", "ticket": ident, "blobs": []}:
        raise pwg.Abort(f"enqueue reply {reply.header}")
    return True


def build(s: Any, session: Any, limit: int) -> tuple[Any, dict[str, Any], dict[str, Any]]:
    image_mod = importlib.import_module("TestsU4.image")
    candidates = importlib.import_module("TestsU4.candidates")
    target = importlib.import_module("TestsU4.oracle").target
    w = s.world(session, configuration=s.profile(batch_retained_bytes=limit, batch_commands=1))
    facts = candidates.Candidates(w)
    for record in facts.descriptors():
        provision = {"type": "provision", "caller_id": s.founder, "record": record}
        reply = w.session.send({"op": "batch", "commands": [provision]})
        if pwg.refused(reply):
            raise Setup()
        pwg.ok(reply, "provision")
        w.oracle.batch([provision])
    image = image_mod.Image.from_export(w.session.send({"op": "export"}))
    current = json.loads(image.files["CURRENT"])
    generation = json.loads(image.files[image.path(current["generation"])])
    r0 = generation["payload"]["authority"]["root"]
    draft = facts.draft(targets=[target("a", 1)])
    receipt = copy.deepcopy(w.oracle.supplied(draft.receipt))
    receipt["evidence"] = {"count": 1, "blocks": 1, "level": 0, "root": r0}
    draft.receipt = w.stage_record("admission-receipt", receipt)
    draft.entry["admission"] = draft.receipt
    draft.record = w.stage_record("entry-revision", draft.entry)
    t2 = facts.admit(draft)
    t1 = w.request(statement="residency predecessor", idempotency_key="h-pred")
    return w, t1, t2


def outcome(s: Any, backend: str, variant: str, op: str, limit: int) -> str:
    def act(session: Any) -> str:
        try:
            w, t1, t2 = build(s, session, limit)
        except Setup:
            return "setup-busy"
        if not enqueue(s, w, TICKETS[0], t1):
            return "busy"
        if variant == "HD":
            detached = w.session.send({"op": "cancel", "ticket": s.id128(TICKETS[0])}).ok()
            if detached != {"state": "detached_accepted"}:
                raise pwg.Abort(f"cancel reply {detached}")
        if not enqueue(s, w, TICKETS[1], t2):
            return "busy"
        if op == "enqueue":
            return "pending"
        if variant == "HC":
            reply = w.session.send({"op": "close"})
            if pwg.refused(reply):
                return "close-busy"
            pwg.ok(reply, "close")
            return "closed"
        return "drained " + " | ".join(settle(w) + settle(w))
    return s.probe(backend, act)


def completes(got: str) -> bool:
    return got == "closed" or (got.startswith("drained ") and '"busy"' not in got and '"stopped"' not in got)


def minimum(s: Any, backend: str, variant: str, op: str) -> int:
    seen: dict[int, str] = {}

    def accepts(limit: int) -> bool:
        got = seen[limit] = outcome(s, backend, variant, op, limit)
        if got not in ("pending", "busy", "rc70", "setup-busy", "closed", "close-busy") and \
                not got.startswith("drained "):
            raise pwg.Abort(f"{backend} {variant} {op} L={limit}: {got}")
        return got == "pending" if op == "enqueue" else completes(got)

    if not accepts(TOP):
        raise pwg.Abort(f"{backend} {variant} {op}: refused at L={TOP}: {seen[TOP]}")
    low, high = 0, TOP
    while high - low > 1:
        mid = (low + high) // 2
        if accepts(mid):
            high = mid
        else:
            low = mid
    if seen.get(high - 1) == "setup-busy":
        raise pwg.Abort(f"{backend} {variant} {op}: minimum {high} is setup-bound")
    print(f"min {op} {variant} {backend} = {high} (L - 1: {seen.get(high - 1)})", flush=True)
    return high


def main(argv: list[str]) -> int:
    if len(argv) != 2:
        print(__doc__, file=sys.stderr)
        return 2
    s = pwg.Suite(argv[0], argv[1])
    fails: list[str] = []

    def need(ok: bool, ident: str, detail: str) -> None:
        print(f"{'PASS' if ok else 'FAIL'} {ident}: {detail}", flush=True)
        if not ok:
            fails.append(ident)

    try:
        for variant, answers in VARIANTS.items():
            e: dict[str, int] = {}
            at_e: dict[str, str] = {}
            for b in ("pure", "model"):
                e[b] = minimum(s, b, variant, "enqueue")
                at_e[b] = outcome(s, b, variant, "drain", e[b])
                print(f"at e {variant} {b}: {at_e[b]}", flush=True)
                need(at_e[b] == answers, f"R3 {variant} {b}", at_e[b])
            need(e["pure"] == e["model"] and at_e["pure"] == at_e["model"], f"R1 {variant}",
                 f"e pure {e['pure']} model {e['model']}; at e pure {at_e['pure']!r} model {at_e['model']!r}")
            d = minimum(s, "pure", variant, "drain")
            need(d == e["pure"], f"R2 {variant}", f"d {d} = e {e['pure']}")
    except pwg.Abort as abort:
        print(f"resident-views: ABORT {abort}", file=sys.stderr)
        return 2
    print(f"resident-views: failures={len(fails)} {fails}", flush=True)
    return 1 if fails else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
