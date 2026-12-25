#!/usr/bin/env python3
"""E-A40 C3 check of the retained-admission guard (E-A54 `DevBudget.chargedBytes` + `admissionBytes`, E-A55 enqueue
resident set; run from the repo root; no sudo).
argv: DRIVER BLIND_DIR PROBE [--predict]. The blind suite's `TestsU4` comes from BLIND_DIR by path; every probe = a fresh
driver session (deterministic fixture), raw `session.send`, outcome = the per-command result. PROBE =
`fvapi-store-active-probe`: the shipped loop, printing each frame's frozen charge A | F.

Variants: U = a row-update resolve whose `resolved.request` is its own expected audit, unstaged (V04a: the audit
generated at this serial position); S = the same audit staged; U2/S2 = U|S + a claim on the same row naming the same
audit (K = 2: serial position 2, E-A33 retained-equal); C = a `request` whose context body blob is staged after
enqueue (an absent→present source extension, E-A40); C' = the body staged before enqueue.
Minima (binary search; outcomes are monotone in L: E-A19/E-A40 threshold-independent charge): m = `batch` ok,
apply = pure `apply` ok (the model backend has no `apply`), e = `enqueue` pending, d = enqueue + pure drain ok. They are
the larger of the charge + the active-work envelope (E-A40, `docs/contracts/U4A-ea40.md`), here always the envelope; the
charge itself = PROBE's line at MAX.
Default mode, rc 1 + one `FAIL <id>` line each: R1 one contract (equal minima + drain outcome across backends); R2 an
enqueued ticket drains ok (never rc 70 `accepted_batch_reservation`, busy or stopped); R3 every variant ok at MAX;
R4 floor (U/U2 minima ≥ their post-writer charge, C enqueue ≥ C's drain charge: `RECORDED`); R5 ceiling (U ≤ S,
U2 ≤ S2, C ≤ C'); R6 growth-free charges (S, S2, C') = `RECORDED`. `--predict` checks the code-reading predictions
instead (rc 3 on a miss) and prints the constants for `RECORDED`. rc 2 = an outcome outside ok / busy
batch_retained_bytes / pending / rc 70 + exactly `store: unavailable accepted_batch_reservation`."""

from __future__ import annotations

import importlib
import json
import sys
import traceback
from collections.abc import Callable
from pathlib import Path
from typing import Any

TOP = 1 << 27
STATEMENT = "independent challenge"
LONG = "example : True := True.intro -- " + "x" * 16352
TICKET = 693001
BUSY = {"tag": "busy", "resource": "batch_retained_bytes"}
TRAP = "store: unavailable accepted_batch_reservation"
# The C3c `--predict` run (driver 192774d9, every prediction met): post-writer charges + growth-free minima.
RECORDED: dict[str, int] = {
    "P_U": 13555, "P_U2": 28179, "P_APPLY": 13506, "D_C": 40342, "m S pure": 13555, "m S model": 13555,
    "m S2 pure": 28179, "m S2 model": 28179, "e S pure": 13690, "e S model": 13690, "e C' pure": 40342,
    "e C' model": 40342, "apply S": 13506,
}


class Abort(Exception):
    """An outcome outside the graded classes (rc 2)."""


class Suite:
    """The blind suite's pieces, by path."""

    def __init__(self, driver: str, blind: str, probe: str | None = None) -> None:
        sys.path.insert(0, blind)
        model = importlib.import_module("TestsU4.model")
        oracle = importlib.import_module("TestsU4.oracle")
        transport = importlib.import_module("TestsU4.transport")
        self.driver = Path(driver)
        self.printer = Path(probe) if probe else None
        self.world = model.World
        self.captures = model.captures
        self.summary = model.summary
        self.profile = importlib.import_module("TestsU4.cases_diagnostic").profile
        self.canonical = oracle.canonical
        self.envelope = oracle.envelope
        self.reference = oracle.reference
        self.blob = oracle.blob
        self.sha = oracle.sha
        self.id128 = oracle.id128
        self.founder = oracle.FOUNDER
        self.raw = oracle.RAW
        self.max = oracle.MAX
        self.harness = transport.Harness
        self.setup_error = transport.SetupError

    def probe(self, backend: str, act: Callable[[Any], str]) -> str:
        """ACT on a fresh session; rc 70 graded by the driver's evidence record (rc + stderr)."""
        with self.harness(self.driver, timeout=300.0).session(backend) as session:
            try:
                outcome: str | None = act(session)
            except self.setup_error:
                outcome = None
            session.finish(assert_rc=False)
            if outcome is not None:
                return outcome
            record = session.harness.evidence.invocations[-1]
            if record["rc"] == 70 and record["stderr"].strip() == TRAP:
                return "rc70"
            raise Abort(f"driver exit rc={record['rc']} stderr={record['stderr'][:300]!r}")


    def charged(self, backend: str, act: Callable[[Any], str], op: str) -> int:
        """ACT on the probe build: the frozen charge its last `op` frame prints."""
        assert self.printer is not None
        with self.harness(self.printer, timeout=300.0).session(backend) as session:
            act(session)
            session.stderr.seek(0)
            lines = [json.loads(line[7:]) for line in session.stderr.read().decode().splitlines() if line.startswith("active ")]
        found = [line["charge"] for line in lines if line["op"] == op and "charge" in line]
        if not found:
            raise Abort(f"{backend} {op}: the probe printed no charge")
        return found[-1]


def ok(reply: Any, what: str) -> Any:
    if reply.header.get("decision") != "ok":
        raise Abort(f"{what}: {json.dumps(reply.header)[:400]}")
    return reply.ok()


def resolve(suite: Suite, session: Any, variant: str,
            limit: int) -> tuple[Any, list[dict[str, Any]], bytes] | None:
    """World at L (pure has no `open`/`import`: its limits are fixed from `init`, so the setup miss runs at L too)
    + the variant's commands + the audit's record bytes; None = the setup miss refused at L."""
    k = 2 if variant in ("U2", "S2") else 1
    w = suite.world(session, configuration=suite.profile(batch_retained_bytes=limit, batch_commands=k))
    miss = w.miss({"artifact_sha256": suite.sha(suite.raw)})
    reply = w.session.send({"op": "batch", "commands": [miss]})
    if refused(reply):
        return None
    _, summary = w.oracle.batch([miss])
    if ok(reply, "setup miss")["snapshot"] != summary:
        raise Abort("setup miss snapshot differs from the oracle")
    row = next(iter(w.state.rows.values()))["id"]
    context = w.context("resolve", suite.canonical({"statement": STATEMENT}), route_captures={"id": row})
    command: dict[str, Any] = {"type": "row-update", "context": context, "row": row, "expected_revision": 1,
                               "action": "resolve", "state": "queued"}
    audit = w.oracle.audit(command, "resolve", 200, "row_updated")
    unstaged = suite.reference("request-record", audit)
    ref = unstaged if variant in ("U", "U2") else w.stage_record("request-record", audit)
    if ref != unstaged:
        raise Abort(f"staged audit ref {ref} != {unstaged}")
    resolved = {"statement": STATEMENT, "request": ref}
    command["resolved"] = resolved
    commands = [command]
    if k == 2:
        commands.append(w.update(row, action="claim", state="being_proved", expected_revision=2, resolved=resolved))
    return w, commands, suite.canonical(suite.envelope("request-record", audit))


def request(suite: Suite, session: Any, variant: str, limit: int) -> tuple[Any, dict[str, Any], bytes]:
    """World at L + a `request` whose body blob is staged now (C') or by the caller later (C)."""
    w = suite.world(session, configuration=suite.profile(batch_retained_bytes=limit, batch_commands=1))
    body = suite.canonical({"statement": LONG})
    content = {"caller_id": suite.founder, "route": "request", "body_mode": "json",
               "captures": w.stage_blob(suite.captures(None)), "query": w.stage_blob(b""),
               "body": w.stage_blob(body) if variant == "C'" else suite.blob(body)}
    context = {"actor": w.actor(), "received_ms": w.clock, "content": w.stage_record("request-content", content)}
    return w, {"type": "request", "context": context, "statement": LONG}, body


def command_tags(results: list[Any], n: int) -> str:
    if len(results) != n:
        raise Abort(f"{len(results)} results for {n} commands")
    for item in results:
        if set(item) != {"result"} or item["result"].get("tag") not in ("updated", "created"):
            raise Abort(f"command outcome {json.dumps(item)[:300]}")
    return "ok"


def refused(reply: Any) -> str | None:
    """busy batch_retained_bytes → "busy"; another error → Abort; not an error → None."""
    if reply.header.get("decision") != "error":
        return None
    if reply.header.get("error") == BUSY:
        return "busy"
    raise Abort(f"refusal {reply.header.get('error')}")


def batch_outcome(w: Any, commands: list[dict[str, Any]]) -> str:
    reply = w.session.send({"op": "batch", "commands": commands})
    return refused(reply) or command_tags(reply.ok()["results"], len(commands))


def apply_outcome(w: Any, command: dict[str, Any]) -> str:
    reply = w.session.send({"op": "apply", "command": command})
    return refused(reply) or command_tags([reply.ok()["outcome"]], 1)


def enqueue_outcome(suite: Suite, w: Any, command: dict[str, Any]) -> str:
    ticket = suite.id128(TICKET)
    reply = w.session.send({"op": "enqueue", "ticket": ticket, "command": command})
    if refused(reply):
        return "busy"
    if reply.header != {"op": "enqueue", "decision": "pending", "ticket": ticket, "blobs": []}:
        raise Abort(f"enqueue reply {reply.header}")
    return "pending"


def drain_outcome(w: Any) -> str:
    """Per-ticket result: ok, or `ticket:<error>` (a stopped/busy ticket result = R2's prohibited substitute)."""
    settled = w.session.send({"op": "drain"}).ok()["settled"]
    if len(settled) != 1:
        raise Abort(f"drain settled {settled}")
    result = settled[0]["result"]
    if "error" in result:
        return f"ticket:{json.dumps(result['error'], sort_keys=True)}"
    return command_tags([result], 1)


class Run:
    """Every probe of the criterion; `out` = measured minima + outcomes."""

    def __init__(self, suite: Suite) -> None:
        self.suite = suite
        self.out: dict[str, Any] = {}

    def play(self, variant: str, op: str, limit: int) -> Callable[[Any], str]:
        s = self.suite

        def act(session: Any) -> str:
            if variant in ("C", "C'"):
                w, command, body = request(s, session, variant, limit)
                commands = [command]
            else:
                built = resolve(s, session, variant, limit)
                if built is None:
                    return "setup-busy"
                w, commands, _ = built
                body = b""
            if op == "batch":
                return batch_outcome(w, commands)
            if op == "apply":
                return apply_outcome(w, commands[0])
            state = enqueue_outcome(s, w, commands[0])
            if op == "enqueue" or state == "busy":
                return state
            if variant == "C":
                w.stage_blob(body)
            return drain_outcome(w)

        return act

    def outcome(self, backend: str, variant: str, op: str, limit: int) -> str:
        return self.suite.probe(backend, self.play(variant, op, limit))

    def minimum(self, backend: str, variant: str, op: str) -> int:
        want = {"batch": "ok", "apply": "ok", "enqueue": "pending", "drain": "ok"}[op]

        seen: dict[int, str] = {}

        def accepts(limit: int) -> bool:
            got = seen[limit] = self.outcome(backend, variant, op, limit)
            if got not in (want, "busy", "rc70", "setup-busy") and not got.startswith("ticket:"):
                raise Abort(f"{backend} {variant} {op} L={limit}: {got}")
            return got == want

        if not accepts(TOP):
            raise Abort(f"{backend} {variant} {op}: refused at L={TOP}")
        low, high = 0, TOP
        while high - low > 1:
            mid = (low + high) // 2
            if accepts(mid):
                high = mid
            else:
                low = mid
        if seen.get(high - 1) == "setup-busy":
            raise Abort(f"{backend} {variant} {op}: minimum {high} is setup-bound (the setup miss refused at L - 1)")
        print(f"min {op} {variant} {backend} = {high} (L - 1: {seen.get(high - 1)})", flush=True)
        return high

    def measure(self) -> None:
        o = self.out
        for b in ("pure", "model"):
            for v in ("U", "S", "U2", "S2"):
                o[f"m {v} {b}"] = self.minimum(b, v, "batch")
                o[f"max batch {v} {b}"] = self.outcome(b, v, "batch", self.suite.max)
            for v in ("U", "S", "C", "C'"):
                o[f"e {v} {b}"] = self.minimum(b, v, "enqueue")
                o[f"drain@e {v} {b}"] = self.outcome(b, v, "drain", o[f"e {v} {b}"])
                o[f"max drain {v} {b}"] = self.outcome(b, v, "drain", self.suite.max)
                print(f"drain {v} {b}: at e = {o[f'drain@e {v} {b}']}, at MAX = {o[f'max drain {v} {b}']}",
                      flush=True)
        for v in ("U", "S"):
            o[f"apply {v}"] = self.minimum("pure", v, "apply")
            o[f"max apply {v}"] = self.outcome("pure", v, "apply", self.suite.max)
        for v in ("U", "S", "C", "C'"):
            o[f"d {v}"] = self.minimum("pure", v, "drain")
        for b in ("pure", "model"):
            for v, op, key in (("U", "batch", "m U"), ("S", "batch", "m S"), ("U2", "batch", "m U2"), ("S2", "batch", "m S2"),
                               ("U", "enqueue", "e U"), ("S", "enqueue", "e S"), ("C", "enqueue", "e C"), ("C'", "enqueue", "e C'")):
                o[f"charge {key} {b}"] = self.suite.charged(b, self.play(v, op, self.suite.max), op)
        for v in ("U", "S"):
            o[f"charge apply {v}"] = self.suite.charged("pure", self.play(v, "apply", self.suite.max), "apply")
        print(f"charges { {key: value for key, value in o.items() if key.startswith('charge ')} }", flush=True)

    def facts(self) -> dict[str, int]:
        """h = `DevBudget.valueBytes` of the enqueue header minus the one-command `batch` header's (both framed with
        `blobs: []`) = 103 + |ticket id| ⇒ e = m + h."""
        self.out["facts"] = {"h": 103 + len(self.suite.id128(TICKET))}
        print(f"facts {self.out['facts']}", flush=True)
        return self.out["facts"]


def assertions(o: dict[str, Any]) -> list[str]:
    fails: list[str] = []

    def need(ok: bool, ident: str, detail: str) -> None:
        print(f"{'PASS' if ok else 'FAIL'} {ident}: {detail}", flush=True)
        if not ok:
            fails.append(ident)

    for v in ("U", "S", "U2", "S2"):
        need(o[f"m {v} pure"] == o[f"m {v} model"], f"R1 {v} batch", f"pure {o[f'm {v} pure']} model {o[f'm {v} model']}")
    for v in ("U", "S", "C", "C'"):
        need(o[f"e {v} pure"] == o[f"e {v} model"], f"R1 {v} enqueue", f"pure {o[f'e {v} pure']} model {o[f'e {v} model']}")
        need(o[f"drain@e {v} pure"] == o[f"drain@e {v} model"], f"R1 {v} drain@e",
             f"pure {o[f'drain@e {v} pure']} model {o[f'drain@e {v} model']}")
        for b in ("pure", "model"):
            need(o[f"drain@e {v} {b}"] == "ok", f"R2 {v} {b}", f"drain at e={o[f'e {v} {b}']}: {o[f'drain@e {v} {b}']}")
    progress = [key for key in o if key.startswith("max ") and o[key] != "ok"]
    need(not progress, "R3 MAX", f"not ok: {progress}")
    floors = {"U": RECORDED["P_U"], "U2": RECORDED["P_U2"]}
    for b in ("pure", "model"):
        for v, floor in floors.items():
            need(o[f"m {v} {b}"] >= floor, f"R4 {v} {b} batch", f"{o[f'm {v} {b}']} >= {floor}")
        need(o[f"e U {b}"] >= RECORDED["P_U"], f"R4 U {b} enqueue", f"{o[f'e U {b}']} >= {RECORDED['P_U']}")
        need(o[f"e C {b}"] >= RECORDED["D_C"], f"R4 C {b} enqueue", f"{o[f'e C {b}']} >= {RECORDED['D_C']}")
    need(o["apply U"] >= RECORDED["P_APPLY"], "R4 U apply", f"{o['apply U']} >= {RECORDED['P_APPLY']}")
    for b in ("pure", "model"):
        for low, high, kind in (("U", "S", "m"), ("U2", "S2", "m"), ("U", "S", "e"), ("C", "C'", "e")):
            need(o[f"{kind} {low} {b}"] <= o[f"{kind} {high} {b}"], f"R5 {low}<={high} {kind} {b}",
                 f"{o[f'{kind} {low} {b}']} <= {o[f'{kind} {high} {b}']}")
    need(o["apply U"] <= o["apply S"], "R5 U<=S apply", f"{o['apply U']} <= {o['apply S']}")
    for key in ("m S pure", "m S model", "m S2 pure", "m S2 model", "e S pure", "e S model", "e C' pure",
                "e C' model", "apply S"):
        need(o["charge " + key] == RECORDED[key], f"R6 {key}", f"{o['charge ' + key]} == {RECORDED[key]}")
        need(o[key] >= RECORDED[key], f"R4 {key}", f"{o[key]} >= {RECORDED[key]}")
    return fails


def predictions(o: dict[str, Any], f: dict[str, int]) -> list[str]:
    misses: list[str] = []
    a = {key[7:]: value for key, value in o.items() if key.startswith("charge ")}
    p, p2, h = a["m U pure"], a["m U2 pure"], f["h"]

    def pred(ok: bool, what: str) -> None:
        print(f"PRED {'ok' if ok else 'MISS'} {what}", flush=True)
        if not ok:
            misses.append(what)

    # E-A54: the own audit sits in the admission view (U = S); an absent blob is charged its asserted length (C = C').
    pred(a["m S pure"] == p and a["m S model"] == p, f"P={p}: m S pure/model = P")
    pred(a["m U model"] == p, f"m U model {a['m U model']} = P")
    for b in ("pure", "model"):
        pred(a[f"e U {b}"] == p + h, f"e U {b} {a[f'e U {b}']} = P + h ({p + h})")
        pred(a[f"e S {b}"] == p + h, f"e S {b} {a[f'e S {b}']} = P + h ({p + h})")
    # d = max(e, the drain's post-writer charge): enqueue must be pending first.
    pred(o["d U"] == o["e U pure"] and o["d S"] == o["e S pure"], f"d U {o['d U']} = e U, d S {o['d S']} = e S")
    pred(o["drain@e U pure"] == "ok" and o["drain@e U model"] == "ok", "drain@e U: pure ok, model ok")
    pred(a["m S2 pure"] == p2 and a["m S2 model"] == p2, f"P2={p2}: m S2 pure/model = P2")
    pred(a["m U2 model"] == p2, f"m U2 model {a['m U2 model']} = P2")
    pred(a["apply U"] == p - 49 and a["apply S"] == p - 49, f"apply U {a['apply U']}, S {a['apply S']} = P - 49")
    e_c, d_c, d_c1 = o["e C pure"], o["d C"], o["d C'"]
    pred(e_c == o["e C model"], "e C pure = model")
    pred(d_c == e_c, f"d C {d_c} = e C {e_c}")
    pred(o["drain@e C pure"] == "ok" and o["drain@e C model"] == "ok", "drain@e C: pure ok, model ok")
    pred(d_c1 == o["e C' pure"], f"d C' {d_c1} = e C'")
    for b in ("pure", "model"):
        charged = a["e C' " + b]
        pred(charged == a["e C pure"] == a["e C model"], f"charge of C' {b} {charged} = C's {a['e C pure']}")
    return misses


def main(argv: list[str]) -> int:
    if len(argv) not in (4, 5) or (len(argv) == 5 and argv[4] != "--predict"):
        print(__doc__, file=sys.stderr)
        return 2
    predict = len(argv) == 5
    if not predict and not RECORDED:
        print("post-writer-guard: RECORDED is empty (run --predict first)", file=sys.stderr)
        return 2
    run = Run(Suite(argv[1], argv[2], argv[3]))
    try:
        facts = run.facts()
        run.measure()
    except Exception as error:  # Abort or a transport Failure/SetupError: outside the graded classes
        print(f"post-writer-guard: ABORT {type(error).__name__}: {error}", flush=True)
        traceback.print_exc(limit=6)
        return 2
    if predict:
        misses = predictions(run.out, facts)
        o = run.out
        recorded = {"P_U": o["charge m U pure"], "P_U2": o["charge m U2 pure"], "P_APPLY": o["charge apply U"], "D_C": o["charge e C pure"],
                    **{key: o["charge " + key] for key in ("m S pure", "m S model", "m S2 pure", "m S2 model", "e S pure",
                                               "e S model", "e C' pure", "e C' model", "apply S")}}
        print(f"RECORDED = {json.dumps(recorded)}", flush=True)
        print(f"post-writer-guard: predict misses={len(misses)}", flush=True)
        return 3 if misses else 0
    fails = assertions(run.out)
    print(f"post-writer-guard: failures={len(fails)} {fails}", flush=True)
    return 1 if fails else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
