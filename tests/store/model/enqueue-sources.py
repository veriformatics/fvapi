#!/usr/bin/env python3
"""E-A40 C3b enqueue-source check (run from the repo root; no sudo). argv: DRIVER BLIND_DIR.
Reuses `post-writer-guard.py` (Suite, probe, World builders) by path; every probe = a fresh driver session.

Variants: W(N) = a `request` whose content `body` ref asserts 1 B while the N-byte body is staged after enqueue
(steward A60 Q3: a mismatched future source); W'(N) = the same ref asserting N (C-like); M(N) = W whose `query`
asserts N at the body's digest (two assertions at one key: the bound is the largest, steward A61 Q2); P = queued
U2 (t1 resolve naming its own unstaged audit, t2 claim naming the same audit; batch_commands 1 ⇒ two drains);
R = `provision` naming a challenge record that is absent at enqueue, staged afterwards.
Minima (binary search on batch_retained_bytes): e = every enqueue pending, d = e + the drains complete (each ticket
settles its own result or typed error; never rc 70 `accepted_batch_reservation`, busy or stopped).
Assertions (rc 1 + one `FAIL <id>` line each): S1 one contract (e + the drain outcome at e equal across backends);
S2 an accepted ticket drains at its own admission minimum (pure d = e); S3 the enqueue charge ignores bytes staged
later (e W(4096) = e W(65536)); S4 drain at e completes on both backends; S5 R refused at MAX as
busy(batch_retained_bytes) while its record is absent, no ticket (`completion` invalid), then pending once staged and
settled ok. rc 2 = an outcome outside these classes."""

from __future__ import annotations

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
SIZES = (4096, 65536)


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


def w_build(s: Any, session: Any, limit: int, n: int, asserted: int,
            query: int | None = None) -> tuple[Any, list[dict[str, Any]], bytes]:
    w = s.world(session, configuration=s.profile(batch_retained_bytes=limit, batch_commands=1))
    body = b"w" * n
    content = {"caller_id": s.founder, "route": "request", "body_mode": "json",
               "captures": w.stage_blob(s.captures(None)),
               "query": w.stage_blob(b"") if query is None else {"sha256": s.sha(body), "bytes": query},
               "body": {"sha256": s.sha(body), "bytes": asserted}}
    context = {"actor": w.actor(), "received_ms": w.clock, "content": w.stage_record("request-content", content)}
    return w, [{"type": "request", "context": context, "statement": "w"}], body


def p_build(s: Any, session: Any, limit: int) -> tuple[Any, list[dict[str, Any]]] | None:
    """`post-writer-guard.py` U2 at batch_commands 1; None = the setup miss refused at L."""
    w = s.world(session, configuration=s.profile(batch_retained_bytes=limit, batch_commands=1))
    miss = w.miss({"artifact_sha256": s.sha(s.raw)})
    reply = w.session.send({"op": "batch", "commands": [miss]})
    if pwg.refused(reply):
        return None
    pwg.ok(reply, "setup miss")
    w.oracle.batch([miss])
    row = next(iter(w.state.rows.values()))["id"]
    context = w.context("resolve", s.canonical({"statement": pwg.STATEMENT}), route_captures={"id": row})
    command: dict[str, Any] = {"type": "row-update", "context": context, "row": row, "expected_revision": 1,
                               "action": "resolve", "state": "queued"}
    resolved = {"statement": pwg.STATEMENT,
                "request": s.reference("request-record", w.oracle.audit(command, "resolve", 200, "row_updated"))}
    command["resolved"] = resolved
    claim = w.update(row, action="claim", state="being_proved", expected_revision=2, resolved=resolved)
    return w, [command, claim]


def outcome(s: Any, backend: str, variant: str, n: int, op: str, limit: int) -> str:
    def act(session: Any) -> str:
        body = b""
        if variant == "P":
            built = p_build(s, session, limit)
            if built is None:
                return "setup-busy"
            w, commands = built
        else:
            w, commands, body = w_build(s, session, limit, n, n if variant == "W'" else 1,
                                        n if variant == "M" else None)
        for ticket, command in zip(TICKETS, commands, strict=False):
            if not enqueue(s, w, ticket, command):
                return "busy"
        if op == "enqueue":
            return "pending"
        if body:
            w.stage_blob(body)
        return "drained " + " | ".join(item for _ in commands for item in settle(w))
    return s.probe(backend, act)


def completes(got: str) -> bool:
    return got.startswith("drained ") and '"busy"' not in got and '"stopped"' not in got


def minimum(s: Any, backend: str, variant: str, n: int, op: str) -> int:
    seen: dict[int, str] = {}

    def accepts(limit: int) -> bool:
        got = seen[limit] = outcome(s, backend, variant, n, op, limit)
        if got not in ("pending", "busy", "rc70", "setup-busy") and not got.startswith("drained "):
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
    print(f"min {op} {variant}{n or ''} {backend} = {high} (L - 1: {seen.get(high - 1)})", flush=True)
    return high


def absent_record(s: Any) -> str:
    """R at MAX: refused while the challenge record is absent, then pending once staged, then settled."""
    def act(session: Any) -> str:
        w = s.world(session, configuration=s.profile(batch_commands=1))
        source = w.stage_blob(b"synthetic independent challenge\n")
        challenge = {"caller_id": s.founder, "format": "synthetic.challenge.v1", "version": 1,
                     "challenge": w.stage_blob(b"synthetic independent challenge artifact\x00\xff"),
                     "expected_source": source, "snapshot_sha256": source["sha256"],
                     "provenance": "founder_provisioned", "provisioned_ms": 0}
        command = {"type": "provision", "caller_id": s.founder, "record": s.reference("challenge", challenge)}
        ident = s.id128(TICKETS[0])
        first = "busy" if not enqueue(s, w, TICKETS[0], command) else "pending"
        completion = w.session.send({"op": "completion", "ticket": ident})
        listed = "invalid" if completion.header.get("error") == {"tag": "invalid"} else "ticket"
        w.stage_record("challenge", challenge)
        second = "pending" if enqueue(s, w, TICKETS[1], command) else "busy"
        return f"absent={first} completion={listed} staged={second} drained {' | '.join(settle(w) + settle(w))}"
    return s.probe("pure", act) + " || " + s.probe("model", act)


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
        cases = [("W", n) for n in SIZES] + [("W'", SIZES[0]), ("M", SIZES[0]), ("P", 0)]
        e: dict[tuple[str, int, str], int] = {}
        for variant, n in cases:
            name = f"{variant}{n or ''}"
            at_e: dict[str, str] = {}
            for b in ("pure", "model"):
                e[(variant, n, b)] = minimum(s, b, variant, n, "enqueue")
                at_e[b] = outcome(s, b, variant, n, "drain", e[(variant, n, b)])
                print(f"drain@e {name} {b}: {at_e[b]}", flush=True)
                need(completes(at_e[b]), f"S4 {name} {b}", at_e[b])
            need(e[(variant, n, "pure")] == e[(variant, n, "model")] and at_e["pure"] == at_e["model"],
                 f"S1 {name}", f"e pure {e[(variant, n, 'pure')]} model {e[(variant, n, 'model')]}; "
                 f"drain@e pure {at_e['pure']!r} model {at_e['model']!r}")
            d = minimum(s, "pure", variant, n, "drain")
            need(d == e[(variant, n, "pure")], f"S2 {name}", f"d {d} = e {e[(variant, n, 'pure')]}")
        need(e[("W", SIZES[0], "pure")] == e[("W", SIZES[1], "pure")], "S3 W",
             f"e W{SIZES[0]} {e[('W', SIZES[0], 'pure')]} = e W{SIZES[1]} {e[('W', SIZES[1], 'pure')]}")
        r = absent_record(s)
        want = "absent=busy completion=invalid staged=pending drained "
        need(all(part.startswith(want) and completes("drained " + part.split(" drained ", 1)[1])
                 for part in r.split(" || ")), "S5 R", r)
    except pwg.Abort as abort:
        print(f"enqueue-sources: ABORT {abort}", file=sys.stderr)
        return 2
    print(f"enqueue-sources: failures={len(fails)} {fails}", flush=True)
    return 1 if fails else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
