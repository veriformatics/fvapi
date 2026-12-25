#!/usr/bin/env python3
"""E-A40 C8b native-evidence probes (vflab: sudo bpftrace through fresh-observe.py; run from the repo root; the blind
suite's TestsU4 comes from BLIND_DIR by path). Modes:
  census DRIVER — each window symbol: nm type + size, and every call/jump to its entry by caller function (objdump);
  load DRIVER BLIND — how many SUB windows one program loads on DRIVER (idle model session; n = 1, 2, …);
  count GROUP DRIVER BLIND [--header OUT] — the group's windows over its graded request(s): per window + episode the
    C-row count, subn per row, restarts, unopened episodes, + each reply's outcome (no byte field is printed:
    expectations are frozen before bytes are seen);
  routes GROUP DRIVER BLIND — every candidate allocator entry counted over the graded request(s) (fresh-probe's census);
  run GROUP DRIVER BLIND [--plant P] [--header OUT] — the windows graded against the frozen expectations (EXPECT) as
    a complete trace (`grade`);
  plant GROUP DRIVER BLIND LABEL — GROUP under a registered plant (PLANTS: an observer plant name, or a source plant
    DRIVER carries): rc 0 iff the mismatch set = the registered set exactly (planted values or bounds where
    registered), replies graded against PLANT_REPLIES where registered;
  selftest — `grade` + the plant verdict on synthetic traces (clean = 0 misses, each mutation = exactly its misses);
  once DRIVER BLIND GROUP… — N1 census: every `lean_obj_once_cold` (initializer = arg2, resolved by exact nm address
    through the page-aligned load base) per window episode + CHECK (counts = EXPECT subn on once-only windows), per
    graded request (attached after setup, as `run`) and per session (attached before launch); then the static lazy
    inventory (emitted C `.lake/build/ir` ∩ DRIVER's nm), reached + unreached;
  oncectl CONTROLS — the census positive control on fvapi-store-fresh-controls (from launch): fresh_ctl_closed's
    first call reaches exactly ctlClosed's lazy initializer, fresh_ctl_nested's first call ctlNested's two, the
    second calls none;
  --header OUT writes the group's synthesized drain header to OUT + each of its commands to OUT.cmdI (canonical JSON,
    as sent) for `fvapi-store-input-probe value` (valueHeld + the 16 B `.ok` box);
  sizes DRIVER BLIND WIDTH NMAX — per n = 1..NMAX a model drain of n tickets (WIDTH-char statements): the reply
    header's canonical length + settled count (picks P5's lowered misfit ceiling).
A group = fixture (session backend + limits, setup before attach, graded requests) + programs (window lists, each
<= 3 SUB windows: 4 → E2BIG at load); each program runs in its own fresh session over the identical fixture.
rc 0 = pass, 1 = a mismatch, finding or missing symbol, 2 = usage."""

from __future__ import annotations

import hashlib
import importlib
import importlib.util
import re
import subprocess
import sys
import tempfile
import time
from collections import Counter
from collections.abc import Callable, Mapping
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent


def _load(name: str, file: str) -> Any:
    spec = importlib.util.spec_from_file_location(name, HERE / file)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


observe = _load("fresh_observe", "fresh-observe.py")
probe = _load("fresh_probe", "fresh-probe.py")

D = "lp_fvapi___private_Fvapi_Store_DevRuntime_0__Fvapi_Store_DevRuntime_"
AT = "___at___00__private_Fvapi_Store_DevRuntime_0__Fvapi_Store_DevRuntime_"
SYM = {
    "modelBatch": D + "modelBatch", "batch": D + "batch", "enqueue": D + "enqueue", "drain": D + "drain",
    "checked": D + "checked", "batchEvaluation": D + "batchEvaluation", "commandParser": D + "commandParser",
    "success": D + "success", "modelDrainPrefix": D + "modelDrainPrefix",
    "forecast": "lp_fvapi_Fvapi_Store_DevRuntime_forecast",
    "driveEvaluation": "lp_fvapi_Fvapi_Store_DevRuntime_ModelOps_driveEvaluation",
    "decideBatchPrepared": "lp_fvapi_Fvapi_Store_decideBatchPrepared___redArg",
    "renderMap": "lp_fvapi_List_mapM_loop" + AT + "batch_spec__1",
    "auditMap": "lp_fvapi_List_filterMapTR_go" + AT + "batch_spec__0",
    "commandMap": "lp_fvapi_List_mapTR_loop" + AT + "modelDrainPrefix_spec__0",
    "reservation": "lp_fvapi_Fvapi_Store_DevReply_reservation", "renderOk": "lp_fvapi_Fvapi_Store_DevRender_ok",
    "admissionBytes": "lp_fvapi_Fvapi_Store_DevBudget_admissionBytes",
    "drainPrefix": "lp_fvapi_Fvapi_Store_drainPrefix",
    "once_cold": "lean_obj_once_cold", "big_add": "lean_nat_big_add", "big_usize": "lean_big_usize_to_nat",
    "big_sub": "lean_nat_big_sub", "sha256": "lp_fvapi_Fvapi_Store_sha256",
}
# Callers whose direct call | jmp sites each START/CHECK symbol needs (census).
CALLER = {"checked": ("modelBatch", "batch", "enqueue", "drain"), "batchEvaluation": ("modelBatch",),
          "forecast": ("modelBatch", "modelDrainPrefix"), "driveEvaluation": ("modelBatch", "modelDrainPrefix"),
          "decideBatchPrepared": ("batch",), "renderMap": ("batch",), "auditMap": ("modelBatch", "batch", "enqueue"),
          "commandParser": ("enqueue",), "renderOk": ("enqueue",), "commandMap": ("enqueue", "modelDrainPrefix"),
          "reservation": ("enqueue",), "admissionBytes": ("enqueue",), "drainPrefix": ("drain",),
          "modelDrainPrefix": ("drain",), "batch": ("drain",)}
JUMP = re.compile(r"\t(call|j[a-z]+)\s+[0-9a-f]+ <([^>]+)>")
HEAD = re.compile(r"^[0-9a-f]+ <(.+)>:$")
ONCE = ("once_cold",)
# Windows: name → (PARENT, START, CHECK, SUB) in SYM names; START/CHECK = `call:NAME` | `ret:NAME`.
WINDOWS: dict[str, tuple[str, str, str, tuple[str, ...]]] = {
    "S": ("modelBatch", "call:checked", "ret:checked", ONCE),
    "S-held": ("modelBatch", "call:checked", "call:batchEvaluation", ("checked",)),
    "S-rel": ("modelBatch", "call:checked", "call:driveEvaluation", ("checked",)),
    "M-A": ("modelBatch", "ret:checked", "call:batchEvaluation", ONCE),
    "F": ("modelBatch", "call:forecast", "ret:forecast", ONCE),
    "M-F": ("modelBatch", "call:forecast", "call:driveEvaluation", ONCE),
    "S-pure": ("batch", "call:checked", "ret:checked", ONCE),
    "P-G": ("batch", "ret:decideBatchPrepared", "call:renderMap", ONCE),
    "S-enq": ("enqueue", "call:checked", "ret:checked", ONCE),
    "E-P": ("enqueue", "call:commandParser", "call:commandMap", ONCE),
    # `success` is inlined into enqueue (no call site): its first call = DevRender.ok, before any allocation
    "E-P-cancel": ("enqueue", "call:commandParser", "call:renderOk", ONCE),
    "E-A": ("enqueue", "call:commandMap", "call:reservation", ONCE),
    "E-A-total": ("enqueue", "call:commandMap", "call:reservation", ("big_usize", "big_add")),
    "E-A-fuel": ("enqueue", "call:admissionBytes", "ret:admissionBytes", ("big_sub",)),
    "E-A-steps": ("enqueue", "call:admissionBytes", "call:big_sub", ("big_sub",)),
    "R3": ("drain", "call:drainPrefix", "ret:drainPrefix", ONCE),
    "R2": ("drain", "call:drainPrefix", "call:commandMap", ONCE),
    "Audit": ("modelBatch", "call:auditMap", "ret:auditMap", ONCE),
    # the digest string (runtime growth, reported) is born inside Store.sha256 ⇒ tagged with the cold initializers
    "Audit-sha": ("modelBatch", "call:auditMap", "ret:auditMap", ("once_cold", "sha256")),
    "Header": ("drain", "ret:drainPrefix", "call:batch", ONCE),
}
Graded = list[tuple[str, dict[str, Any]]]


class Ctx:
    """The blind harness modules + one fresh session's World."""

    def __init__(self, blind: str) -> None:
        sys.path.insert(0, blind)
        self.model = importlib.import_module("TestsU4.model")
        self.oracle = importlib.import_module("TestsU4.oracle")
        self.transport = importlib.import_module("TestsU4.transport")
        self.cands = importlib.import_module("TestsU4.candidates")


def _drain_tickets(session: Any, w: Any, ctx: Ctx, n: int, base: int, statement: str) -> list[Any]:
    commands = []
    for t in range(n):
        commands.append(w.request(statement=f"{statement} {t}"))
        reply = session.send({"op": "enqueue", "ticket": ctx.oracle.id128(base + t), "command": commands[-1]})
        assert reply.header.get("decision") == "pending", reply.header
    return commands


# A pure drain hands `batch` the header {op, commands = the tickets' stored commands, blobs []}: canonical bytes, the
# transport's own encoder (`--header`).
SYNTH: dict[str, Any] = {}


def p1a(session: Any, w: Any, ctx: Ctx) -> Graded:
    return [(f"batch{i}", {"op": "batch", "commands": [w.request(statement=f"c8b p1 batch {i}")]}) for i in range(1, 5)]


def p1b(session: Any, w: Any, ctx: Ctx) -> Graded:
    return [("c5", {"op": "batch", "commands": [w.request(statement="x" * 65536) for _ in range(2)]})]


def p2(session: Any, w: Any, ctx: Ctx) -> Graded:
    session.send({"op": "batch", "commands": [w.request(statement="c8b p2 warm")]})
    return [("batch", {"op": "batch", "commands": [w.request(statement="c8b p2 graded")]})]


def p3(session: Any, w: Any, ctx: Ctx) -> Graded:
    _drain_tickets(session, w, ctx, 1, 860000, "c8b p3 warm")
    session.send({"op": "drain"})
    return [("enqueue", {"op": "enqueue", "ticket": ctx.oracle.id128(860100),
                         "command": w.request(statement="c8b p3 graded")})]


def p3c(session: Any, w: Any, ctx: Ctx) -> Graded:
    session.send({"op": "enqueue", "ticket": ctx.oracle.id128(860200), "cancelled": True,
                  "command": w.request(statement="c8b p3c warm")})
    return [("cancelled", {"op": "enqueue", "ticket": ctx.oracle.id128(860300), "cancelled": True,
                           "command": w.request(statement="c8b p3c graded")})]


def p4(n: int) -> Callable[[Any, Any, Ctx], Graded]:
    def setup(session: Any, w: Any, ctx: Ctx) -> Graded:
        _drain_tickets(session, w, ctx, n, 861000, "c8b p4 ticket")
        return [("drain", {"op": "drain"})]
    return setup


def p5(n: int, width: int) -> Callable[[Any, Any, Ctx], Graded]:
    def setup(session: Any, w: Any, ctx: Ctx) -> Graded:
        _drain_tickets(session, w, ctx, n, 862000, "y" * width)
        return [("drain", {"op": "drain"})]
    return setup


def _e1_command(w: Any, ctx: Ctx, size: int, n: int = 205) -> dict[str, Any]:
    """The spike-3 admit command: N staged evidence records, each with 5 distinct ABSENT blob refs claiming SIZE."""
    oracle, c = ctx.oracle, ctx.cands.Candidates(w)
    profile, challenge = c.descriptors()
    identity = {"id": "e1", "revision": 1}
    targets = sorted((oracle.target(f"s{i:03d}", i + 1) for i in range(n)), key=oracle.target_key)

    def absent(i: int, k: int) -> dict[str, object]:
        return {"sha256": hashlib.sha256(f"e1:{size}:{i}:{k}".encode()).hexdigest(), "bytes": size}

    refs = []
    for i in range(n):
        ev = {"caller_id": oracle.FOUNDER, "entry": identity, "target": targets[i], "profile": profile,
              "challenge": challenge, "challenge_export": absent(i, 0), "solution_export": absent(i, 1),
              "config": {"format": "fvapi.comparator-config.v1", "version": 1, "blob": absent(i, 2)},
              "allowlist": {"format": "fvapi.axiom-allowlist.v1", "version": 1, "blob": absent(i, 3)},
              "report": {"format": "fvapi.replay-report.v1", "version": 1, "blob": absent(i, 4)},
              "kernels": [{"name": k, "status": "accept", "wall_ms": 0, "rc": 0} for k in c.kernel_order],
              "at_ms": 0}
        refs.append(w.stage_record("evidence", ev))
    archive = w.stage_blob(b"e1 synthetic archive\n")
    binding = {"subject": {"name": "e1", "artifact_sha256": oracle.sha(b"artifact:e1")}, "targets": targets,
               "archive": archive, "unpacked_bytes": archive["bytes"] * 2}
    receipt = {"caller_id": oracle.FOUNDER, "entry": identity, "binding": binding, "challenge": challenge,
               "profile": profile, "evidence": c.head({"name": "evidence", "entry": identity}, refs), "at_ms": 0}
    receipt_ref = w.stage_record("admission-receipt", receipt)
    p = {"caller_id": oracle.FOUNDER, **identity, "title": "e1", "entry_kind": "theorem", "claim": "synthetic claim",
         "subject": binding["subject"], "targets": targets, "toolchain": "lean-4.35.0", "licence_spdx": "Apache-2.0",
         "terms": oracle.TERMS, "archive": archive, "unpacked_bytes": binding["unpacked_bytes"],
         "admission": receipt_ref, "admitted_ms": 0}
    draft = ctx.cands.Draft(p, w.stage_record("entry-revision", p), receipt_ref, refs)
    return c.admit(draft)


def p6(size: int) -> Callable[[Any, Any, Ctx], Graded]:
    def setup(session: Any, w: Any, ctx: Ctx) -> Graded:
        command = _e1_command(w, ctx, size)
        warm = session.send({"op": "enqueue", "ticket": ctx.oracle.id128(863000), "command": command})
        # busy at enqueueTicket: the queue stays unchanged
        assert warm.header.get("decision") == "error", warm.header
        assert warm.header.get("error") == {"tag": "busy", "resource": "batch_retained_bytes"}, warm.header
        return [("enqueue", {"op": "enqueue", "ticket": ctx.oracle.id128(863001), "command": command})]
    return setup


def _resolve(w: Any, ctx: Ctx, key: str, statement: str) -> dict[str, Any]:
    """A resolve row-update whose own audit (`resolved.request`) is virtual: computed, never staged."""
    keys = {"artifact_sha256": key}
    w.batch([w.miss(keys)])
    row = w.batch([w.miss(keys)])[0]["result"]["row"]["payload"]
    context = w.context("resolve", ctx.oracle.canonical({"statement": statement}), route_captures={"id": row["id"]})
    command = {"type": "row-update", "context": context, "row": row["id"], "expected_revision": row["revision"],
               "action": "resolve", "state": "queued"}
    audit = ctx.oracle.reference("request-record", w.oracle.audit(command, "resolve", 200, "row_updated"))
    command["resolved"] = {"statement": statement, "request": audit}
    return command


def p7(q: int, same: bool) -> Callable[[Any, Any, Ctx], Graded]:
    def setup(session: Any, w: Any, ctx: Ctx) -> Graded:
        if same:
            commands = [_resolve(w, ctx, "c" * 64, "c8b p7 statement")] * q
        else:
            commands = [_resolve(w, ctx, f"{i + 1:064x}", "c8b p7 statement") for i in range(q)]
        return [("audits", {"op": "batch", "commands": commands})]
    return setup


def p7h(n: int) -> Callable[[Any, Any, Ctx], Graded]:
    def setup(session: Any, w: Any, ctx: Ctx) -> Graded:
        commands = _drain_tickets(session, w, ctx, n, 864000, "c8b p7h ticket")
        SYNTH["header"] = ctx.oracle.canonical({"op": "batch", "commands": commands, "blobs": []})
        SYNTH["commands"] = [ctx.oracle.canonical(c) for c in commands]
        return [("drain", {"op": "drain"})]
    return setup


# name → (backend, limits for oracle.configure, setup, programs)
GROUPS: dict[str, tuple[str, dict[str, Any], Callable[[Any, Any, Ctx], Graded], list[list[str]]]] = {
    "P1a": ("model", {}, p1a, [["S", "S-held", "M-A"], ["F", "M-F", "S-rel"]]),
    "P1b": ("model", {}, p1b, [["S", "S-held", "M-A"], ["F", "M-F", "S-rel"]]),
    "P2": ("pure", {}, p2, [["S-pure", "P-G"]]),
    "P3": ("model", {}, p3, [["S-enq", "E-P", "E-A"]]),
    "P3c": ("model", {}, p3c, [["S-enq", "E-P-cancel"]]),
    "P4-0": ("model", {}, p4(0), [["R3"]]),
    "P4-1": ("model", {}, p4(1), [["R3"]]),
    "P4-4": ("model", {}, p4(4), [["R3"]]),
    "P4-2of4": ("model", {"batch_commands": 2}, p4(4), [["R3"]]),
    # B1 driver (misfit ceiling 1,583): reply header 772 + 541·(n − 1) B ⇒ 2 tickets fit, k = n − 2 misfits
    **{f"P5-n{n}": ("model", {}, p5(n, 8192), [["R3", "R2"]]) for n in (2, 3, 4, 5)},
    "P6-high": ("model", {}, p6(2 ** 53 - 1), [["E-A-total", "E-A-fuel", "E-A-steps"]]),
    "P6-low": ("model", {}, p6(2 ** 53 - 2 ** 44), [["E-A-total", "E-A-fuel", "E-A-steps"]]),
    **{f"P7-same{q}": ("model", {}, p7(q, True), [["Audit", "Audit-sha"]]) for q in (1, 2, 4)},
    **{f"P7-dist{q}": ("model", {}, p7(q, False), [["Audit", "Audit-sha"]]) for q in (1, 2, 4)},
    "P7h": ("pure", {}, p7h(4), [["Header"]]),
}

Pred = dict[str, Any]
BATCH1 = "batch:ok:tags=['created']:settled=None:state=None"
BUSY = "enqueue:error:{'resource': 'batch_retained_bytes', 'tag': 'busy'}"
# P1 (IR1): S = `checked`'s fresh Except.ok cell 16 B, held to batchEvaluation, released before driveEvaluation;
# forecast's Except.ok + Forecast.normal 32 B (header Nat scalar); M-A + M-F 0. Cold = the session's first batch.
# Cold `sub >= s` (scientist-12 D3 branch a): s = the objects the N1-named cold initializers return, allocated in
# their own emitted-C bodies: F = M-F = 176 (instDecidableAuditAllowed closure 32 + visitListMemo ctors 32 + 24 +
# operands ctors 24 + 24 + 24 + 16); M-A = 48 (retainedBytes + chargedBytes ctors 24 + 24). Kept: persistent.
P1_COLD: dict[str, Pred] = {"S": {"ls": 16, "subn": 0}, "S-held": {"sub": 16, "subn": 1},
                            "M-A": {"ls": 0, "sub": (">=", 48), "subn": 5},
                            "F": {"ls": 32, "sub": (">=", 176), "subn": 23},
                            "M-F": {"ls": 0, "sub": (">=", 176), "subn": 23}, "S-rel": {"sub": 0, "subn": 1}}
P1_WARM: dict[str, Pred] = {**P1_COLD, "M-A": {"ls": 0, "subn": 0}, "F": {"ls": 32, "sub": 0, "subn": 0},
                            "M-F": {"ls": 0, "subn": 0}}


def _r3(n: int) -> Pred:
    """fittingPrefix over the shared waiting list (drain incs `state.queue`): a fresh 24 B cons per selected ticket."""
    return {"ls": 24 * n, "ps": ("<=", 24 * n), "as": 24 * n, "subn": 0}


def _e_a(high: bool) -> dict[str, list[list[Pred]]]:
    """E1 admit, 1,025 absent refs: the total crosses 2^63 on the high arm alone (1 limb, 32 B born in big_add);
    admissionBytes returns `some total` (16 B cell [+ 32 B]); 447 fuel decrements of 352 B each (fuel 2^513 + 1 − j:
    one GMP size class ⇒ step row j: suba = 352·j), at most one fuel (96 B) live."""
    return {"E-A-total": [[{"ls": 0, "sub": 32 if high else 0, "subn": 5 if high else 0}]],
            "E-A-fuel": [[{"ls": 48 if high else 16, "sub": 0, "subp": ("<=", 360), "suba": 447 * 352, "subn": 447}]],
            "E-A-steps": [[{"sub": frozenset({0, 96}), "suba": 352 * j, "subn": j} for j in range(447)]]}


# Header keys = the driver's static strings (operationSchema/batchSchema/noBlobs closed terms), member order as built.
HEADER_KEYS = ("op", "commands", "blobs")


def _header_ls(n: int) -> int:
    """Pure drain header (IR2 x_109–x_119, IR3 sort): both mapTR passes see the ticket list shared (`inc[2] x_24`) ⇒
    commands = n fresh 24 B cells (the usage list's n die before CHECK); Value.arr 16 + Prod 24 + Value.obj 16; members
    [op (static pair), commands, blobs (static pair in the persistent tail cell drain._closed_14)] in two fresh cells.
    mergeSortTR₂ reuses exclusive cells in place + copies a persistent cell it conses (isShared: m_rc 0) ⇒ the static
    tail passes through iff its key sorts last."""
    born = 3 - int(max(HEADER_KEYS[:2]) <= HEADER_KEYS[2])
    return 24 * n + 16 + 24 + 16 + 24 * born


EXPECT: dict[str, tuple[list[str], dict[str, list[list[Pred]]]]] = {
    "P1a": ([BATCH1] * 4, {w: [[P1_COLD[w]]] + [[P1_WARM[w]]] * 3 for w in P1_COLD}),
    "P1b": (["batch:ok:tags=['created', 'created']:settled=None:state=None"], {w: [[P1_COLD[w]]] for w in P1_COLD}),
    "P2": ([BATCH1], {"S-pure": [[{"ls": 16, "subn": 0}]], "P-G": [[{"ls": 0, "subn": 0}]]}),
    "P3": (["enqueue:pending:None"], {"S-enq": [[{"ls": 16, "subn": 0}]], "E-P": [[{"ls": 0, "subn": 0}]],
                                      "E-A": [[{"ls": 0, "subn": 0}]]}),
    # cancelled before accept: the exclusive branch answers with the parser's fresh Except.ok cell (16 B), DevRender.ok
    "P3c": (["enqueue:ok:tags=[]:settled=None:state=cancelled_before_accept"],
            {"S-enq": [[{"ls": 16, "subn": 0}]], "E-P-cancel": [[{"ls": 16, "subn": 0}]]}),
    **{g: ([f"drain:ok:tags=[]:settled={n}:state=None"], {"R3": [[_r3(n)]]})
       for g, n in (("P4-0", 0), ("P4-1", 1), ("P4-4", 4), ("P4-2of4", 2))},
    # B1: fittingPrefix selects all n (R3 = P4's); the model loop settles 2. R2 C_j = attempt j's entry to the command
    # map: its spine (drainPrefix's at j = 0, Array.mk/pop/toList's after) + its settle id-map, n − j fresh 24 B cells
    # each (the ticket list is shared: `inc[2] x_6`); the old spine + map die in block_32 (IR1 = current, cmp-equal);
    # the first forecast's 23 once_cold entries precede C_1 (tagged)
    **{f"P5-n{n}": (["drain:ok:tags=[]:settled=2:state=None"],
                    {"R3": [[_r3(n)]],
                     "R2": [[{"ls": 48 * (n - j), "subn": 0 if j == 0 else 23} for j in range(n - 1)]]})
       for n in (2, 3, 4, 5)},
    "P6-high": ([BUSY], _e_a(True)),
    "P6-low": ([BUSY], _e_a(False)),
    **{f"P7-same{q}": ([f"batch:ok:tags={['updated'] + [{'tag': 'invalid'}] * (q - 1)}:settled=None:state=None"],
                       {"Audit": [[{"subn": 0}]], "Audit-sha": [[{"ls": "audit", "subn": q}]]}) for q in (1, 2, 4)},
    **{f"P7-dist{q}": ([f"batch:ok:tags={['updated'] * q}:settled=None:state=None"],
                       {"Audit": [[{"subn": 0}]], "Audit-sha": [[{"ls": "audit", "subn": q}]]}) for q in (1, 2, 4)},
    # every closed term on the header path = static data (nm d/r) ⇒ no once_cold entry while open
    "P7h": (["drain:ok:tags=[]:settled=4:state=None"], {"Header": [[{"ls": _header_ls(4), "subn": 0}]]}),
}


def resolve_window(name: str) -> tuple[str, str, str, str, tuple[str, ...]]:
    parent, start, check, subs = WINDOWS[name]
    kind_s, _, s = start.partition(":")
    kind_c, _, c = check.partition(":")
    return (name, SYM[parent], f"{kind_s}:{SYM[s]}", f"{kind_c}:{SYM[c]}", tuple(SYM[x] for x in subs))


def outcome(reply: Any) -> str:
    header = reply.header
    if header.get("decision") != "ok":
        return f"{header.get('op')}:{header.get('decision')}:{header.get('error')}"
    result = header.get("result") or {}
    tags = [((r.get("result") or {}).get("tag") or r.get("error")) for r in result.get("results", [])]
    settled = len(result.get("settled", [])) if "settled" in result else None
    return f"{header.get('op')}:ok:tags={tags}:settled={settled}:state={result.get('state')}"


Run = tuple[list[str], str, list[str], list[str], Graded]


def execute(group: str, driver: str, blind: str, plant: str = "") -> list[Run]:
    """Each program of GROUP on a fresh session: (windows, observer text, problems, reply outcomes, graded)."""
    backend, limits, setup, programs = GROUPS[group]
    ctx = Ctx(blind)
    exe = str(Path(driver).resolve())
    results = []
    for names in programs:
        with ctx.transport.Harness(Path(driver), timeout=3600.0).session(backend) as session:
            w = ctx.model.World(session, configuration=ctx.oracle.configure(**limits))
            graded = setup(session, w, ctx)
            with tempfile.TemporaryDirectory(prefix="c8b-probe.") as work:
                out = str(Path(work) / "w.out")
                proc, probes = observe.attach(session.process.pid, exe, [], out, "lean", plant,
                                              [resolve_window(n) for n in names])
                replies = [outcome(session.send(header)) for _, header in graded]
                text, problems = observe.detach(proc, out, probes)
        results.append((names, text, problems + observe.findings(text), replies, graded))
    return results


def _write_header(out: str) -> str:
    if "header" not in SYNTH:
        return "--header: the group synthesizes no drain header"
    Path(out).write_bytes(SYNTH["header"])
    for i, command in enumerate(SYNTH["commands"]):
        Path(f"{out}.cmd{i}").write_bytes(command)
    return ""


def count(group: str, driver: str, blind: str, header: str = "") -> int:
    bad = 0
    for names, text, problems, replies, _ in execute(group, driver, blind):
        checks, closes = observe.wrows(text)
        print(f"count {group} program={names} replies={replies}")
        for name in names:
            rows = [c for c in checks if c.name == name]
            eps = sorted({c.ep for c in rows} | {w.ep for w in closes if w.name == name})
            if not eps:
                print(f"count {group} {name} NO-EPISODES")
            for ep in eps:
                cs = [c for c in rows if c.ep == ep]
                close = next((w for w in closes if w.name == name and w.ep == ep), None)
                state = "missing" if close is None else ("unopened" if close.checks is None else
                                                        f"closed checks={close.checks} restarts={close.restarts}")
                print(f"count {group} {name} ep={ep} rows={len(cs)} subn={[c.subn for c in cs]} {state}")
        for p in problems:
            print(f"count {group} PROBLEM {p}")
            bad += 1
    if header and (err := _write_header(header)):
        print(f"count {group} PROBLEM {err}")
        bad += 1
    return 1 if bad else 0


def _audit_bytes(graded: Graded) -> int:
    """Σ over the graded own audits (ownAudit IR): the encoded record = one 24 B cons per byte (`Bytes = List UInt8`)
    + ObjectKey 24 + Prod 24 + the filterMap result cons 24; the digest string is born inside Store.sha256."""
    return sum(24 * c["resolved"]["request"]["bytes"] + 72 for _, h in graded for c in h["commands"])


def _value(row: Any, key: str) -> int:
    pairs = {"ls": ("live", "sub"), "ps": ("peak", "subp"), "as": ("alloc", "suba")}
    if key in pairs:
        a, b = pairs[key]
        return getattr(row, a) - getattr(row, b)
    return getattr(row, key)


def _holds(got: int, want: Any) -> bool:
    if isinstance(want, frozenset):
        return got in want
    if isinstance(want, tuple):
        return {"<=": got <= want[1], ">=": got >= want[1]}[want[0]]
    return got == want


# A mismatch: (kind, window, ep, k, field), the observed value (None = structural) and its message.
MissKey = tuple[str, str, int, int, str]
Miss = tuple[MissKey, int | None, str]


def grade(names: list[str], text: str, windows: dict[str, list[list[Pred]]], graded: Graded) -> list[Miss]:
    """Complete-trace verdict of one program's observer TEXT: every C/W line parsed, every row inside a declared
    window's opened episode, episodes 0..E−1 each opened + closed with checks = its C rows (k = 0..n−1) + restarts 0,
    the C-row count + each predicate."""
    checks, closes = observe.wrows(text)
    lines = text.splitlines()
    bad: list[Miss] = []
    for tag, parsed in (("C", checks), ("W", closes)):
        n = sum(line.startswith(tag + " ") for line in lines)
        if n != len(parsed):
            bad.append((("malformed", tag, -1, -1, ""), None, f"{tag} lines {n}, parsed {len(parsed)}"))
    bad += [(("orphan", r.name, r.ep, -1, ""), None, f"row of undeclared window {r.name} ep={r.ep}")
            for r in (*checks, *closes) if r.name not in names]
    for name in names:
        want = windows[name]
        eps = [w for w in closes if w.name == name]
        if [w.ep for w in eps] != list(range(len(want))) or any(w.checks is None for w in eps):
            bad.append((("episodes", name, -1, -1, ""), None,
                        f"{name} episodes {[(w.ep, w.checks) for w in eps]} want 0..{len(want) - 1} opened"))
        opened = {w.ep for w in eps if w.checks is not None}
        bad += [(("orphan", name, c.ep, c.k, ""), None, f"{name} C ep={c.ep} k={c.k} outside every opened episode")
                for c in checks if c.name == name and c.ep not in opened]
        for close, preds in zip(eps, want, strict=False):
            if close.checks is None:
                continue
            ep = close.ep
            rows = [c for c in checks if c.name == name and c.ep == ep]
            if [c.k for c in rows] != list(range(len(rows))):
                bad.append((("k", name, ep, -1, ""), None, f"{name} ep={ep} k {[c.k for c in rows]} want 0..n−1"))
            if len(rows) != len(preds):
                bad.append((("rows", name, ep, -1, ""), None, f"{name} ep={ep} rows {len(rows)} want {len(preds)}"))
            if close.checks != len(rows):
                bad.append((("checks", name, ep, -1, ""), close.checks,
                            f"{name} ep={ep} checks={close.checks} want {len(rows)} (its C rows)"))
            if close.restarts:
                bad.append((("restarts", name, ep, -1, ""), close.restarts,
                            f"{name} ep={ep} restarts={close.restarts} want 0"))
            for c, pred in zip(rows, preds, strict=False):
                for key, value in pred.items():
                    want_v = _audit_bytes(graded) if value == "audit" else value
                    got = _value(c, key)
                    if not _holds(got, want_v):
                        bad.append((("value", name, ep, c.k, key), got,
                                    f"{name} ep={ep} k={c.k} {key}={got} want {want_v}"))
    return bad


def _print_rows(tag: str, names: list[str], text: str) -> None:
    checks, closes = observe.wrows(text)
    for close in closes:
        if close.name in names:
            print(f"{tag} {close.name} ep={close.ep} close={tuple(close[2:])}")
            for c in checks:
                if c.name == close.name and c.ep == close.ep:
                    print(f"{tag} {c.name} ep={c.ep} k={c.k} live={c.live} peak={c.peak} ipeak={c.ipeak} "
                          f"alloc={c.alloc} sub={c.sub} subp={c.subp} suba={c.suba} subn={c.subn}")


def _reply_misses(group: str, label: str, replies: list[str]) -> list[Miss]:
    """One program's reply outcomes against PLANT_REPLIES[(group, label)] where registered, else EXPECT's."""
    want = PLANT_REPLIES.get((group, label), EXPECT[group][0])
    return [] if replies == want else [(("replies", "", -1, -1, ""), None, f"replies {replies} want {want}")]


def _misses(group: str, driver: str, blind: str, plant: str, tag: str, label: str = "") -> list[Miss]:
    windows = EXPECT[group][1]
    bad: list[Miss] = []
    for names, text, problems, replies, graded in execute(group, driver, blind, plant):
        bad += [(("problem", "", -1, -1, x), None, f"problem {x}") for x in problems]
        bad += _reply_misses(group, label, replies)
        _print_rows(f"{tag} {group}", names, text)
        bad += grade(names, text, windows, graded)
    return bad


def run(group: str, driver: str, blind: str, plant: str = "", header: str = "") -> int:
    """GROUP graded against EXPECT: replies, observer problems + findings, each program's complete trace (`grade`);
    all rows printed."""
    bad = _misses(group, driver, blind, plant, "run")
    if header and (err := _write_header(header)):
        bad.append((("header", "", -1, -1, ""), None, err))
    for _, _, msg in bad:
        print(f"run {group} MISMATCH {msg}")
    print(f"run {group} plant={plant or 'none'} mismatches={len(bad)}")
    return 1 if bad else 0


def _sub_free(high: bool) -> dict[MissKey, int | None]:
    """Observer `sub-free` (tagged frees never lower sub ⇒ sub = suba) on P6: E-A-fuel keeps 447·352 B tagged
    (gmp_fuel RECORDED 8·352), ls = the clean live (48 | 16) − sub, subp = sub; E-A-steps row j sub = 352·j (row 0
    stays 0 ∈ {0, 96}); E-A-total high: 5 big allocations of ≥ 32 B, one 32 B total kept ⇒ sub = suba > 32 + ls < 0
    (values unpredicted); suba, subn + low E-A-total (no tagged birth) unchanged."""
    fuel = 447 * 352
    reg: dict[MissKey, int | None] = {("value", "E-A-fuel", 0, 0, "ls"): (48 if high else 16) - fuel,
                                      ("value", "E-A-fuel", 0, 0, "sub"): fuel,
                                      ("value", "E-A-fuel", 0, 0, "subp"): fuel}
    reg |= {("value", "E-A-steps", 0, j, "sub"): 352 * j for j in range(1, 447)}
    if high:
        reg |= {("value", "E-A-total", 0, 0, "sub"): None, ("value", "E-A-total", 0, 0, "ls"): None}
    return reg


# A registered consequence: the planted value | (">=" | "<=", bound) | None = a required mismatch, value unpredicted.
Planted = int | tuple[str, int] | None
# A plant's exact reply outcomes where they differ from EXPECT's (count runs: no byte field), graded in EXPECT's place
# (`_reply_misses`); a reply key never enters PLANTS (`_stray`) ⇒ any other outcome fails the plant.
PLANT_REPLIES: dict[tuple[str, str], list[str]] = {("P4-4", "b2"): ["drain:ok:tags=[]:settled=2:state=None"]}


def _b2() -> dict[tuple[str, str], dict[MissKey, Planted]]:
    """B2 = c8b-variants.py b2 (B1 + leak, spine, hcons, E1 extra), each plant realized in B2's emitted C, frozen
    before any B2 byte (D6); every group registered (an empty set = EXPECT holds exactly):
    - hcons (Queue fittingPrefix): level i builds `replicateTR` 2·(count − i) cells (24 B) + frees them before its
      recursive call; the result conses are born on the way back ⇒ R3 ps = 48·count, as = 24·n + 48·Σ_{i<n}(count −
      i), ls unchanged; count = limits.batchCommands (the oracle's 1,024; P4-2of4 2);
    - spine (modelDrainPrefix): attempt i keeps its `selected` (n − i cells, 24 B) live across the non-tail call ⇒ R2
      C_j ls = 48·(n − j) + 24·Σ_{i<j}(n − i), j >= 1;
    - leak (modelBatch): the view pap (40 B) + ⟨header, []⟩ (24 B) + the own-audit list + root.selected's HashSet stay
      live across batchEvaluation ⇒ M-A ls >= 64 (list + set sizes: data-dependent);
    - E1 extra (enqueue): `retained * 2` (big on both P6 arms: 2·(>= 2^63); 2·(< 2^63) overflows) live at the
      reservation call ⇒ E-A-total ls ≠ 0 (GMP object + limb bytes unpredicted);
    - the B1 ceiling (1,583) settles P4-4's drain at 2 (B1 + B2 counts) ⇒ its exact reply = PLANT_REPLIES."""
    def r3(n: int, count: int) -> dict[MissKey, Planted]:
        return {("value", "R3", 0, 0, "ps"): 48 * count,
                ("value", "R3", 0, 0, "as"): 24 * n + 48 * sum(count - i for i in range(n))}

    reg: dict[str, dict[MissKey, Planted]] = {g: {} for g in GROUPS}
    reg["P1a"] = {("value", "M-A", ep, 0, "ls"): (">=", 64) for ep in range(4)}
    reg["P1b"] = {("value", "M-A", 0, 0, "ls"): (">=", 64)}
    reg["P4-1"], reg["P4-4"], reg["P4-2of4"] = r3(1, 1024), r3(4, 1024), r3(2, 2)
    for n in (2, 3, 4, 5):
        spine = {("value", "R2", 0, j, "ls"): 48 * (n - j) + 24 * sum(n - i for i in range(j)) for j in range(1, n - 1)}
        reg[f"P5-n{n}"] = {**r3(n, 1024), **spine}
    for g in ("P6-high", "P6-low"):
        reg[g] = {("value", "E-A-total", 0, 0, "ls"): None}
    return {(g, "b2"): r for g, r in reg.items()}


# Registered plant consequences, frozen before any plant run: (group, label) → {mismatch key: Planted}.
PLANTS: dict[tuple[str, str], Mapping[MissKey, Planted]] = {
    ("P6-high", "sub-free"): _sub_free(True), ("P6-low", "sub-free"): _sub_free(False), **_b2()}


def _plant_diff(want: Mapping[MissKey, Planted], got: Mapping[MissKey, int | None]) -> list[str]:
    bad = [f"missing {k}" for k in want if k not in got]
    bad += [f"unregistered {k}={got[k]}" for k in got if k not in want]
    for k, w in want.items():
        g = got.get(k)
        if k in got and w is not None and (g is None or not _holds(g, w)):
            bad.append(f"value {k}={g} want {w}")
    return bad


def plant(group: str, driver: str, blind: str, label: str) -> int:
    """GROUP under plant LABEL (an observer plant, or a source plant DRIVER carries): rc 0 iff its mismatch set =
    PLANTS[(group, label)] exactly, replies graded against PLANT_REPLIES[(group, label)] where registered."""
    want = PLANTS[(group, label)]
    misses = _misses(group, driver, blind, label if label in observe.PLANTS else "", "plant", label)
    got = {key: value for key, value, _ in misses}
    bad = _plant_diff(want, got)
    if len(got) != len(misses):
        bad.append(f"duplicate mismatch keys: {len(misses)} misses, {len(got)} keys")
    for b in bad:
        print(f"plant {group} {label} DIFF {b}")
    print(f"plant {group} {label} registered={len(want)} observed={len(got)} diffs={len(bad)}")
    return 1 if bad else 0


_CLEAN = """C A 0 0 live=16 peak=16 ipeak=16 alloc=16 x=0 sub=0 subp=0 suba=0 subn=0
C A 0 1 live=40 peak=40 ipeak=40 alloc=40 x=0 sub=24 subp=24 suba=24 subn=1
W A 0 checks=2 live=40 peak=40 alloc=40 restarts=0 x=0 sub=24 subp=24 suba=24 subn=1 dsub=0
C A 1 0 live=0 peak=0 ipeak=0 alloc=0 x=0 sub=0 subp=0 suba=0 subn=0
W A 1 checks=1 live=0 peak=0 alloc=0 restarts=0 x=0 sub=0 subp=0 suba=0 subn=0 dsub=0
C B 0 0 live=8 peak=8 ipeak=8 alloc=8 x=0 sub=8 subp=8 suba=8 subn=1
W B 0 checks=1 live=8 peak=8 alloc=8 restarts=0 x=0 sub=8 subp=8 suba=8 subn=1 dsub=0
"""
_SELF: dict[str, list[list[Pred]]] = {
    "A": [[{"ls": 16, "subn": 0}, {"ls": 16, "sub": 24, "subn": 1}], [{"ls": 0, "sub": frozenset({0, 96})}]],
    "B": [[{"ls": 0, "sub": (">=", 8), "ps": ("<=", 0)}]]}
_ROW = " live=0 peak=0 ipeak=0 alloc=0 x=0 sub=0 subp=0 suba=0 subn=0\n"
_W_B = "W B 0 checks=1 live=8 peak=8 alloc=8 restarts=0 x=0 sub=8 subp=8 suba=8 subn=1 dsub=0"
# label → (old, new) substitution in _CLEAN (old "" = append new) + the exact miss keys it must grade
_MUTATIONS: dict[str, tuple[list[tuple[str, str]], set[MissKey]]] = {
    "value-eq": ([("C A 0 1 live=40", "C A 0 1 live=41")], {("value", "A", 0, 1, "ls")}),
    "value-ge": ([("C B 0 0 live=8 peak=8 ipeak=8 alloc=8 x=0 sub=8",
                   "C B 0 0 live=7 peak=8 ipeak=8 alloc=8 x=0 sub=7")], {("value", "B", 0, 0, "sub")}),
    "value-le": ([("C B 0 0 live=8 peak=8", "C B 0 0 live=8 peak=9")], {("value", "B", 0, 0, "ps")}),
    "value-in": ([("C A 1 0 live=0 peak=0 ipeak=0 alloc=0 x=0 sub=0",
                   "C A 1 0 live=5 peak=5 ipeak=5 alloc=5 x=0 sub=5")], {("value", "A", 1, 0, "sub")}),
    "malformed-C": ([("", "C A 0 x live=0\n")], {("malformed", "C", -1, -1, "")}),
    "malformed-W": ([("", "W A 0 checks=two\n")], {("malformed", "W", -1, -1, "")}),
    "orphan-episode": ([("", "C A 5 0" + _ROW)], {("orphan", "A", 5, 0, "")}),
    "orphan-window": ([("", "C Z 0 0" + _ROW)], {("orphan", "Z", 0, -1, "")}),
    "k-gap": ([("C A 0 1 ", "C A 0 2 ")], {("k", "A", 0, -1, "")}),
    "checks": ([("W A 0 checks=2", "W A 0 checks=3")], {("checks", "A", 0, -1, "")}),
    "restarts": ([("alloc=40 restarts=0", "alloc=40 restarts=1")], {("restarts", "A", 0, -1, "")}),
    "episode-gap": ([("C A 1 0", "C A 2 0"), ("W A 1 checks", "W A 2 checks")], {("episodes", "A", -1, -1, "")}),
    "extra-row": ([("W A 1 checks=1", "W A 1 checks=2"), ("", "C A 1 1" + _ROW)], {("rows", "A", 1, -1, "")}),
    "missing-close": ([("W A 1 checks=1 live=0 peak=0 alloc=0 restarts=0 x=0 sub=0 subp=0 suba=0 subn=0 dsub=0\n", "")],
                      {("episodes", "A", -1, -1, ""), ("orphan", "A", 1, 0, "")}),
    "unopened": ([(_W_B, "W B 0 unopened")], {("episodes", "B", -1, -1, ""), ("orphan", "B", 0, 0, "")}),
    "duplicate-close": ([("", "W A 0 checks=2 live=40 peak=40 alloc=40 restarts=0 x=0 dsub=0\n")],
                        {("episodes", "A", -1, -1, "")}),
}


def selftest() -> int:
    """`grade` on synthetic traces: the clean trace = 0 misses, each mutation = exactly its registered miss keys; the
    plant verdict on synthetic registries (exact, None, bound); every PLANTS key names an EXPECT predicate (a reply key
    fails: planted case); each PLANT_REPLIES entry overrides a registered plant's EXPECT replies; P4-4's B2 verdict
    beside its registered R3 misses: the exact reply passes, a wrong count | error | the stock reply fails, the stock
    reply oracle unchanged."""
    bad = 0
    cases = {"clean": ([], set()), **_MUTATIONS}
    for label, (edits, want) in cases.items():
        text = _CLEAN
        for old, new in edits:
            assert not old or text.count(old) == 1, (label, old)
            text = text.replace(old, new) if old else text + new
        got = {key for key, _, _ in grade(["A", "B"], text, _SELF, [])}
        ok = got == want
        bad += not ok
        print(f"selftest {label} misses={len(got)} {'ok' if ok else f'FAIL got={sorted(got)} want={sorted(want)}'}")
    k1, k2, k3 = ("value", "A", 0, 0, "ls"), ("value", "A", 0, 1, "ls"), ("rows", "B", 0, -1, "")
    reg: dict[MissKey, Planted] = {k1: 5, k2: None}
    bound: dict[MissKey, Planted] = {k1: (">=", 64)}
    plant_cases: list[tuple[str, dict[MissKey, Planted], dict[MissKey, int | None], int]] = [
        ("plant-exact", reg, {k1: 5, k2: 7}, 0), ("plant-value", reg, {k1: 6, k2: 7}, 1),
        ("plant-missing", reg, {k1: 5}, 1), ("plant-extra", reg, {k1: 5, k2: 7, k3: None}, 1),
        ("plant-bound", bound, {k1: 64}, 0), ("plant-bound-low", bound, {k1: 63}, 1)]
    for label, want_reg, got_reg, n in plant_cases:
        diffs = _plant_diff(want_reg, got_reg)
        ok = len(diffs) == n
        bad += not ok
        print(f"selftest {label} diffs={len(diffs)} {'ok' if ok else f'FAIL {diffs}'}")
    stray = _stray("P4-4", {("replies", "", -1, -1, ""): None})
    bad += len(stray) != 1
    print(f"selftest registry-reply stray={len(stray)} {'ok' if len(stray) == 1 else 'FAIL'}")
    for (group, label), entries in PLANTS.items():
        stray = _stray(group, entries)
        bad += bool(stray)
        print(f"selftest registry {group} {label} keys={len(entries)} {'ok' if not stray else f'FAIL {stray[:3]}'}")
    for (group, label), outcomes in PLANT_REPLIES.items():
        ok = (group, label) in PLANTS and outcomes != EXPECT[group][0]
        bad += not ok
        print(f"selftest replies {group} {label} {'ok' if ok else 'FAIL (no plant | = EXPECT)'}")
    reg44 = PLANTS[("P4-4", "b2")]
    r3_44 = {k: v for k, v in reg44.items() if isinstance(v, int)}
    drain = "drain:ok:tags=[]:settled={}:state=None"
    for label, tag, reply, n in [("b2-exact", "b2", drain.format(2), 0), ("b2-count", "b2", drain.format(1), 1),
                                 ("b2-error", "b2", "drain:error:internal", 1), ("b2-stock", "b2", drain.format(4), 1),
                                 ("stock", "", drain.format(4), 0), ("stock-b2", "", drain.format(2), 1)]:
        misses = _reply_misses("P4-4", tag, [reply])
        ndiff = len(_plant_diff(reg44, {**r3_44, **{k: v for k, v, _ in misses}})) if tag else len(misses)
        ok = ndiff == n
        bad += not ok
        print(f"selftest reply-{label} diffs={ndiff} {'ok' if ok else f'FAIL want {n}'}")
    print(f"selftest failed={bad}")
    return 1 if bad else 0


def _stray(group: str, entries: Mapping[MissKey, Planted]) -> list[MissKey]:
    """Registry keys naming no EXPECT predicate of GROUP; a reply key = stray (presence alone cannot tell outcomes
    apart: exact replies = PLANT_REPLIES)."""
    windows = EXPECT[group][1]
    return [k for k in entries if k[0] != "value" or k[1] not in windows or k[2] >= len(windows[k[1]])
            or k[3] >= len(windows[k[1]][k[2]]) or k[4] not in windows[k[1]][k[2]][k[3]]]


ONCE_O = re.compile(r"^O (\d+) (\d+) (\d+) 0x([0-9a-f]+) 0x([0-9a-f]+)$")
ONCE_M = re.compile(r"^M (\d+) (\d+) (\d+) (\S+)$")
Event = tuple[int, int, str, str]  # (ns, tid, what = "once" | "call:SYM" | "ret:SYM", initializer | "")


def _nm(exe: str) -> tuple[dict[int, list[str]], dict[str, int]]:
    by_addr: dict[int, list[str]] = {}
    by_name: dict[str, int] = {}
    for line in subprocess.run(["nm", "--defined-only", exe], capture_output=True, text=True,
                               check=True).stdout.splitlines():
        parts = line.split()
        if len(parts) == 3:
            by_addr.setdefault(int(parts[0], 16), []).append(parts[2])
            by_name[parts[2]] = int(parts[0], 16)
    return by_addr, by_name


def _once_program(exe: str, marks: set[tuple[str, str]]) -> tuple[str, int]:
    """Every lean_obj_once_cold (ip anchors the load base; arg2 = the initializer) + each mark, time-stamped:
    bpftrace's output order is per CPU."""
    lines = ['BEGIN { printf("' + observe.READY + '\\n"); }',
             f'uprobe:{exe}:{SYM["once_cold"]} {{ printf("O %llu %d %d 0x%lx 0x%lx\\n", nsecs, pid, tid, '
             'reg("ip"), arg2); }']
    for kind, sym in sorted(marks):
        attach = "uprobe" if kind == "call" else "uretprobe"
        lines.append(f'{attach}:{exe}:{sym} {{ printf("M %llu %d %d {kind}:{sym}\\n", nsecs, pid, tid); }}')
    return "\n".join(lines) + "\n", len(lines)


def _attach_global(program: str, out: str) -> subprocess.Popen[str]:
    """`observe.attach_program` without `-p` (every process of the binary, from its launch); the observer stays
    byte-frozen (observer law), hence this twin."""
    script = Path(out).with_suffix(".bt")
    script.write_text(program)
    observe.clear(out)
    proc = subprocess.Popen(["sudo", "-n", "bpftrace", "-o", out, str(script)], stdout=subprocess.DEVNULL,
                            stderr=subprocess.PIPE, text=True)
    deadline = time.monotonic() + 60.0
    while time.monotonic() < deadline:
        if Path(out).exists() and observe.READY in Path(out).read_text():
            return proc
        if proc.poll() is not None:
            break
        time.sleep(0.2)
    if proc.poll() is None:
        subprocess.run(["sudo", "-n", "kill", "-INT", str(proc.pid)], check=False)
    _, err = proc.communicate(timeout=120)
    sys.stderr.write(err or "")
    raise SystemExit(f"c8b-probe: global census not attached within 60 s (rc {proc.returncode})")


def _once_events(text: str, pid: int, exe: str, problems: list[str]) -> list[Event]:
    """PID's events in time order, each once resolved to the initializer at arg2 − base by exact nm address (base =
    (ip − nm(lean_obj_once_cold)) & ~0xfff: PIE loads page-aligned; ip = the probe address or one past it)."""
    by_addr, by_name = _nm(exe)
    anchor = by_name[SYM["once_cold"]]
    events: list[Event] = []
    bases: set[int] = set()
    for line in text.splitlines():
        if (o := ONCE_O.match(line)) and int(o.group(2)) == pid:
            base = (int(o.group(4), 16) - anchor) & ~0xFFF
            bases.add(base)
            found = by_addr.get(int(o.group(5), 16) - base, [])
            names = [n for n in found if n.startswith("_init_")]
            if len(names) != 1:
                problems.append(f"once unresolved 0x{o.group(5)} (nm at arg2 − base: {found})")
            events.append((int(o.group(1)), int(o.group(3)), "once", names[0] if len(names) == 1 else "?"))
        elif (m := ONCE_M.match(line)) and int(m.group(2)) == pid:
            events.append((int(m.group(1)), int(m.group(3)), m.group(4), ""))
    if len(bases) > 1:
        problems.append(f"once load bases differ: {sorted(hex(b) for b in bases)}")
    return sorted(events)


def _activations(events: list[Event], parent: str, start: str, check: str) -> list[tuple[bool, list[list[str]]]]:
    """The observer's window semantics over once events: per outermost PARENT activation (episode): opened at START
    (a START while open = restart, ignored), each CHECK while open = a row of the initializers since START; one event
    is matched as PARENT entry, then START | once | CHECK, then PARENT exit (oncectl's START/CHECK = PARENT's)."""
    eps: list[tuple[bool, list[list[str]]]] = []
    depth: dict[int, int] = {}
    state: dict[int, tuple[int, bool, list[str]]] = {}  # tid → (episode index, opened, initializers)
    for _, tid, what, init in events:
        if what == f"call:{parent}":
            depth[tid] = depth.get(tid, 0) + 1
            if depth[tid] == 1:
                eps.append((False, []))
                state[tid] = (len(eps) - 1, False, [])
        if tid in state:
            i, opened, inits = state[tid]
            if what == start and not opened:
                state[tid] = (i, True, [])
                eps[i] = (True, eps[i][1])
            elif what == "once" and opened:
                inits.append(init)
            elif what == check and opened:
                eps[i][1].append(list(inits))
        if what == f"ret:{parent}" and depth.get(tid):
            depth[tid] -= 1
            if not depth[tid]:
                del state[tid]
    return eps


def _marks(names: list[str]) -> set[tuple[str, str]]:
    marks: set[tuple[str, str]] = set()
    for name in names:
        parent, start, check, _ = WINDOWS[name]
        marks |= {("call", SYM[parent]), ("ret", SYM[parent])}
        for spec in (start, check):
            kind, _, s = spec.partition(":")
            marks.add((kind, SYM[s]))
    return marks


def _symspec(spec: str) -> str:
    kind, _, s = spec.partition(":")
    return f"{kind}:{SYM[s]}"


def once(driver: str, blind: str, groups: list[str]) -> int:
    exe = str(Path(driver).resolve())
    bad = 0
    reached: set[str] = set()
    for group in groups:
        backend, limits, setup, programs = GROUPS[group]
        replies_want, windows = EXPECT[group]
        names = sorted({n for p in programs for n in p})
        program, probes = _once_program(exe, _marks(names))
        ctx = Ctx(blind)
        texts: dict[str, tuple[str, int, list[str], list[str]]] = {}
        for mode in ("launch", "attach"):
            with tempfile.TemporaryDirectory(prefix="c8b-once.") as work:
                out = str(Path(work) / "o.out")
                proc = _attach_global(program, out) if mode == "launch" else None
                with ctx.transport.Harness(Path(driver), timeout=3600.0).session(backend) as session:
                    w = ctx.model.World(session, configuration=ctx.oracle.configure(**limits))
                    graded = setup(session, w, ctx)
                    if proc is None:
                        proc = observe.attach_program(session.process.pid, program, out)
                    replies = [outcome(session.send(header)) for _, header in graded]
                    text, problems = observe.detach(proc, out, probes)
                    texts[mode] = (text, session.process.pid, problems, replies)
        sets: dict[str, set[str]] = {}
        for mode, (text, pid, problems, replies) in texts.items():
            if replies != replies_want:
                problems.append(f"replies {replies} want {replies_want}")
            events = _once_events(text, pid, exe, problems)
            sets[mode] = {init for _, _, what, init in events if what == "once"}
            print(f"once {group} pass={mode} once={sum(e[2] == 'once' for e in events)} distinct={len(sets[mode])} "
                  f"reached={','.join(sorted(sets[mode]))}")
            if mode == "attach":
                for name in names:
                    parent, start, check, subs = WINDOWS[name]
                    eps = _activations(events, SYM[parent], _symspec(start), _symspec(check))
                    for ep, (opened, rows) in enumerate(eps):
                        for k, inits in enumerate(rows):
                            print(f"once {group} {name} ep={ep} k={k} once={len(inits)} init={','.join(inits)}")
                        if not opened:
                            print(f"once {group} {name} ep={ep} unopened")
                    if subs == ONCE:
                        got = [[len(r) for r in rows] for opened, rows in eps if opened]
                        want = [[p["subn"] for p in ep] for ep in windows[name]]
                        if got != want or not all(opened for opened, _ in eps):
                            problems.append(f"{name} once counts {got} want EXPECT subn {want}")
            for p in problems:
                print(f"once {group} pass={mode} PROBLEM {p}")
            bad += len(problems)
        early = sets["launch"] - sets["attach"]
        print(f"once {group} before-attach={len(early)} init={','.join(sorted(early))}")
        if not sets["attach"] <= sets["launch"]:
            print(f"once {group} PROBLEM attach-only {sorted(sets['attach'] - sets['launch'])}")
            bad += 1
        reached |= sets["launch"]
    _, by_name = _nm(exe)
    static: set[str] = set()
    for c in Path(".lake/build/ir").rglob("*.c"):
        static |= set(re.findall(r"lean_obj_once\(&\w+, &\w+, (\w+)\)", c.read_text(errors="replace")))
    static &= set(by_name)
    stray = sorted(r for r in reached if r.startswith("_init_lp_fvapi_") and r not in static)
    print(f"once static lazy={len(static)} reached={len(reached & static)} unreached={len(static - reached)} "
          f"core-reached={len(reached - static)} stray={stray}")
    for name in sorted(static - reached):
        print(f"once unreached {name}")
    bad += len(stray)
    print(f"once problems={bad}")
    return 1 if bad else 0


def oncectl(controls: str) -> int:
    """Census positive control (from launch): the controls' main calls fresh_ctl_closed twice + fresh_ctl_nested
    twice; the first call of each reaches exactly the lazy initializers named after it in the emitted C."""
    exe = str(Path(controls).resolve())
    c_file = Path(".lake/build/ir/tests/store/model/FreshControls.c").read_text()
    sites = set(re.findall(r"lean_obj_once\(&\w+, &\w+, (\w+)\)", c_file))
    marks = {(kind, f"fresh_ctl_{f}") for kind in ("call", "ret") for f in ("closed", "nested")}
    program, probes = _once_program(exe, marks)
    bad: list[str] = []
    with tempfile.TemporaryDirectory(prefix="c8b-oncectl.") as work:
        out = str(Path(work) / "o.out")
        proc = _attach_global(program, out)
        child = subprocess.Popen([exe], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        child.wait(timeout=600)
        text, problems = observe.detach(proc, out, probes)
    bad += problems
    events = _once_events(text, child.pid, exe, bad)
    for f, decl in (("closed", "ctlClosed"), ("nested", "ctlNested")):
        sym = f"fresh_ctl_{f}"
        acts = _activations(events, sym, f"call:{sym}", f"ret:{sym}")
        got = [sorted(rows[0]) if rows else None for _, rows in acts]
        want = [sorted(s for s in sites if f"_{decl}___closed__" in s), []]
        ok = got == want and len(want[0]) == (1 if f == "closed" else 2)
        print(f"oncectl {sym} activations={got} want={want} {'ok' if ok else 'FAIL'}")
        if not ok:
            bad.append(f"{sym} once identity")
    for b in bad:
        print(f"oncectl PROBLEM {b}")
    print(f"oncectl problems={len(bad)}")
    return 1 if bad else 0


def routes(group: str, driver: str, blind: str) -> int:
    backend, limits, setup, _ = GROUPS[group]
    ctx = Ctx(blind)
    exe = str(Path(driver).resolve())
    with ctx.transport.Harness(Path(driver), timeout=3600.0).session(backend) as session:
        w = ctx.model.World(session, configuration=ctx.oracle.configure(**limits))
        graded = setup(session, w, ctx)
        with tempfile.TemporaryDirectory(prefix="c8b-routes.") as work:
            out = str(Path(work) / "r.out")
            program, probes, _ = probe.routes_program(exe)
            proc = observe.attach_program(session.process.pid, program, out)
            replies = [outcome(session.send(header)) for _, header in graded]
            text, problems = observe.detach(proc, out, probes)
    probed = {f"{b}:{sym}" for b, sym, *_ in observe.ALLOC + observe.REALLOC + observe.FREE}
    counts = {m.group(1): int(m.group(2)) for m in re.finditer(r'@n\[([\w:]+)\]: (\d+)', text)}
    print(f"routes {group} replies={replies}")
    for sym, n in sorted(counts.items()):
        print(f"routes {group} {sym} calls={n} probed={'yes' if sym in probed else 'NO'}")
    problems += [f"route {sym} nonzero ({n}) but unprobed" for sym, n in counts.items() if n and sym not in probed]
    if not any(counts.values()):
        problems.append("routes: no allocator entry counted")
    for p in problems:
        print(f"routes {group} PROBLEM {p}")
    return 1 if problems else 0


def sizes(driver: str, blind: str, width: int, nmax: int) -> int:
    ctx = Ctx(blind)
    for n in range(1, nmax + 1):
        with ctx.transport.Harness(Path(driver), timeout=3600.0).session("model") as session:
            w = ctx.model.World(session, configuration=ctx.oracle.configure())
            _drain_tickets(session, w, ctx, n, 865000, "y" * width)
            reply = session.send({"op": "drain"})
            print(f"sizes width={width} n={n} header={len(ctx.oracle.canonical(reply.header))} {outcome(reply)}",
                  flush=True)
    return 0


def _loads(session: Any, exe: str, wins: list[Any]) -> str:
    with tempfile.TemporaryDirectory(prefix="c8b-load.") as work:
        out = str(Path(work) / "l.out")
        try:
            proc, probes = observe.attach(session.process.pid, exe, [], out, "lean", "", wins)
        except SystemExit as exc:
            return f"FAIL ({exc})"
        _, problems = observe.detach(proc, out, probes)
        return f"FAIL problems={problems}" if problems else f"OK probes={probes}"


def load(driver: str, blind: str) -> int:
    """n copies of window F (1 SUB symbol) until the first failure, then every distinct GROUPS program (idle)."""
    ctx = Ctx(blind)
    exe = str(Path(driver).resolve())
    bad = 0
    with ctx.transport.Harness(Path(driver), timeout=3600.0).session("model") as session:
        ctx.model.World(session, configuration=ctx.oracle.configure())
        for n in range(1, 7):
            verdict = _loads(session, exe, [(f"w{i}", *resolve_window("F")[1:]) for i in range(n)])
            print(f"load sub-windows n={n} {verdict}", flush=True)
            if not verdict.startswith("OK"):
                break
        for names in sorted({tuple(names) for *_, programs in GROUPS.values() for names in programs}):
            verdict = _loads(session, exe, [resolve_window(n) for n in names])
            print(f"load program={list(names)} {verdict}", flush=True)
            bad += not verdict.startswith("OK")
    return 1 if bad else 0


def census(driver: str) -> int:
    exe = str(Path(driver).resolve())
    table: dict[str, tuple[str, int]] = {}
    for line in subprocess.run(["nm", "-S", "--defined-only", exe], capture_output=True, text=True,
                               check=True).stdout.splitlines():
        parts = line.split()
        if len(parts) == 4:
            table[parts[3]] = (parts[2], int(parts[1], 16))
    bad = 0
    names = {v: k for k, v in SYM.items()}
    for name, sym in SYM.items():
        if sym in table:
            kind, size = table[sym]
            print(f"census sym {name} {sym} type={kind} size={size}")
        else:
            near = sorted(s for s in table if name.lower() in s.lower())[:5]
            print(f"census sym {name} {sym} MISSING near={near}")
            bad += 1
    sites: Counter[tuple[str, str, str]] = Counter()
    current = ""
    dump = subprocess.Popen(["objdump", "-d", "--no-show-raw-insn", exe], stdout=subprocess.PIPE, text=True)
    assert dump.stdout is not None
    for line in dump.stdout:
        head = HEAD.match(line)
        if head:
            current = head.group(1)
            continue
        jump = JUMP.search(line)
        if jump and jump.group(2) in names:
            kind = "call" if jump.group(1) == "call" else "jmp"
            sites[(names[jump.group(2)], names.get(current, current), kind)] += 1
    if dump.wait():
        print(f"census objdump rc {dump.returncode}")
        bad += 1
    for (target, caller, kind), n in sorted(sites.items()):
        print(f"census site {target} <- {caller} {kind} {n}")
    for target, callers in CALLER.items():
        for caller in callers:
            if not any(t == target and c == caller for t, c, _ in sites):
                print(f"census MISSING site {target} <- {caller}")
                bad += 1
    print(f"census missing={bad}")
    return 1 if bad else 0


def main(argv: list[str]) -> int:
    if argv[:1] == ["census"] and len(argv) == 2:
        return census(argv[1])
    if argv[:1] == ["sizes"] and len(argv) == 5:
        return sizes(argv[1], argv[2], int(argv[3]), int(argv[4]))
    if argv[:1] == ["load"] and len(argv) == 3:
        return load(argv[1], argv[2])
    if argv[:1] in (["count"], ["routes"]) and len(argv) == 4 and argv[1] in GROUPS:
        return (count if argv[0] == "count" else routes)(argv[1], argv[2], argv[3])
    if argv[:1] == ["count"] and len(argv) == 6 and argv[4] == "--header" and argv[1] in GROUPS:
        return count(argv[1], argv[2], argv[3], argv[5])
    if argv == ["selftest"]:
        return selftest()
    if argv[:1] == ["plant"] and len(argv) == 5 and (argv[1], argv[4]) in PLANTS:
        return plant(argv[1], argv[2], argv[3], argv[4])
    if argv[:1] == ["once"] and len(argv) >= 4 and all(g in GROUPS for g in argv[3:]):
        return once(argv[1], argv[2], argv[3:])
    if argv[:1] == ["oncectl"] and len(argv) == 2:
        return oncectl(argv[1])
    if argv[:1] == ["run"] and len(argv) >= 4 and len(argv) % 2 == 0 and argv[1] in EXPECT:
        opts = dict(zip(argv[4::2], argv[5::2], strict=True))
        if set(opts) <= {"--plant", "--header"}:
            return run(argv[1], argv[2], argv[3], opts.get("--plant", ""), opts.get("--header", ""))
    print(__doc__, file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
