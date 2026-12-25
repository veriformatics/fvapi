#!/usr/bin/env python3
"""Tier B M4 §2 driver cohorts (docs/contracts/U4A-tierb-m4.md) over hist-probe.py's machinery (imported unchanged:
f1/f2 stay its programs). vflab: sudo bpftrace via fresh-observe.py; run from the repo root.
Shapes (grid variable X): f1r H | f1r-pure H | W3 H | f3a n | f3b n | f3c n | f4w A | f4o P | f4r A | N6-A A |
T1 T (one fixed-NEW-width stratum per sweep, M4 §9 R10) | T1-op S (1 = setup [450, 62], 2 = [449, 63]; expect=pair =
the branch-boundary semantic + reopen check, its cost recorded, §9 R11) | T1-opN, T1-opC X = 100·H + t | T2 H | T3 H |
section A red checks QA-obp R | QA-coal k | QA-arev k | QA-replay h | QA-alloc h | section A post-fix cells (SW-A3) QA-obp-fix R | QA-coal-fix k |
QA-coalm-fix m | QA-arev-fix k | QA-H-fix H | QA-arevB B (a measurement: the NEW-authority suffix walk) | (SW-A2)
QA-replay-fix h | QA-replay-hit-fix h | QA-alloc-fix h | QA-collide-o-fix h | QA-collide-x-fix h | QA-collide-a-fix h |
QA-noalloc-fix h (the off-route control) | (SW-A4 red checks) QA-ovf h | QA-ovfn n | QA-ovfa a | QA-ovfB b |
(SW-A4 post-fix) QA-ovf-fix h | QA-ovfn-fix n | QA-ovfa-fix a | QA-ovfB-fix b (a measurement) | QA-ovf0-fix a
(no NEW revision) | (SW-A7 red checks) QA-atte a | QA-atth a | QA-attn a | (SW-A7 post-fix) QA-atte-fix a |
QA-atth-fix a | QA-attn-fix a | QA-attk-fix k | QA-attx-fix a (a refused append) | QA-attR-e a | QA-attR-n a
(measurements: the R15 meaning fold; pre-SW-A6 drivers) | (SW-A6 post-fix) QA-meanq X | QA-meana X | QA-meanr X |
QA-meanf X | QA-meand X (the held provision = an empty delta) | QA-meanxe X (a refusal reaching the false tail) |
QA-meanxd X (a refusal at the founder test) | QA-attR6-e a | QA-attR6-n a (measurements: the R15 items check) |
QA-attD a (the attempt-directory routes) | (SW-A1 red checks; axis A = X OLD entries, B = X OLD receipts)
QA-enthit | QA-enthitn | QA-entchk | QA-entchkc | QA-entmiss | QA-entadm | QA-entadmn | QA-entdup | QA-issold |
QA-issmiss X (A) | QA-rcptnew | QA-rcptdup X (B) | QA-p17terms X (A: e_1's tuple with other terms, refused at
P17's first site) | (SW-A1 post-fix) each red shape's twin QA-*-fix X (the A1 twins + exact maintenance folds) |
(SW-A8 red checks; axis D = X descriptors provisioned after the queried one, H = X OLD authority events)
QA-chalm X (D; C06 miss) | QA-chalh X (H) | QA-chald X (D; both loops) | QA-chalnew X (H; one batch C09 → C06) |
QA-provd X (D; repeat of the oldest) | QA-provm X (D; a new ref) | QA-provh X (H; flat) |
(SW-A8 post-fix) each red shape's twin QA-*-fix X (the A8 twins + the exact NEW key-set folds).
Role kind
`iter` = HIT points `SYM+OFF` (fresh-observe.py HIT: executions on the window's thread), one count program each
(hitn per phase), each pinned to its instruction (Shape `pins`, objdump; another instruction there = a count
PROBLEM): a loop without calls shows its work there alone.
Schedule (M4 §0): model batches run commands before the first id draw once, eagerly, inside `batchEvaluation`
(phase E = START call:program → CHECK call:forecast); the remainder runs in forecast (F, CHECK ret:forecast) and
again in the real run (R, CHECK ret:eval). Pure batches run once (one window P over the pure `batch`).
Modes:
  census SHAPE DRIVER [--symbols FILE] — nm presence + direct call/jmp sites of every role symbol (rc 1 if absent);
  fixture SHAPE X DRIVER BLIND — build the setup; family vector + setup seconds (no observer);
  tby T1-by H DRIVER BLIND — T1-by's count session: (b0, e) for H (rc 1 on a checkpoint, e = 0 or a registered mismatch);
  dry SHAPE X DRIVER BLIND — setup + the measured batch without the observer: tags + digests (rc 1 on wrong tags);
  count SHAPE X DRIVER BLIND [--symbols FILE] — one session per role (model: windows E, F, R; pure: P) + the graded
    program; prints per-phase increments + the trace to register; rc 1 unless every role meets its per-phase
    minimum (M4 §2 column), every key of the shape's `levels` sits at its exact per-phase increments (absent =
    FAIL), the complete-trace grade passes and the replies carry the shape's effects;
  run SHAPE X DRIVER BLIND [--symbols FILE] — the graded program (model: A = CHECK ret:writer, B = ret:forecast,
    C = ret:eval; pure: P) + complete-trace grade against the registered trace + effects;
  repeat SHAPE X DRIVER BLIND [--symbols FILE] — `run` three times: digests + C/W rows equal;
  sweep SHAPE X1,X2,... DRIVER BLIND [--symbols FILE] — `run` per X; the shape's expectation over X.
  countsweep SHAPE X1,X2,... DRIVER BLIND [--symbols FILE] — `count` per X (minima + forbids at every X) + WORK over X:
    expect flat = every role's per-phase entry increments equal across X; expect measure = each `measure` role's
    E+F+R total strictly increasing (the rest recorded); rc 1 otherwise. A shape's `forbid_re` = full-match regexes over
    the driver's `nm` symbols (spec suffixes drift across builds): every match is probed and must stay at 0 entries;
    no match = absent = 0 (printed), its non-vacuity shown by the plants that restore the scan.
  grade-log SHAPE X LOG — a kept `count` log of SHAPE at X graded against the shape's exact `levels` (the committed
    grade of a logged run): rc 1 = a level missed or a key absent, 2 = no levels or no count lines for SHAPE at X;
  fire SHAPE X DRIVER BLIND SELECT — plant detection: each `forbid_re` match of SHAPE on DRIVER's nm that fully
    matches the regex SELECT, probed alone at X (its E+F+R entries): rc 1 = one fired, 0 = every selected scan
    quiet, 2 = SELECT names none, a probe incomplete or a reply off the shape's effects;
  hist f1|f2 H DRIVER BLIND [--hist-symbols FILE] — hist-probe.py's count (imported unchanged) + M4 §9 R14 (e): rc 0
    iff its count rc 0, its role counts = the profile's (stock writer 4, reader 10, alloc 3 | lazy-alloc 4, 10, 6)
    and its trace = the hist map's registered one (FILE = hist-probe's own map format; absent = its stock map);
  rp n2s A1,A2,... CASE TARGET PROBE | rp n3s A1,... MODE PROBE | rp t1err H1,... DRIVER BLIND PROBE — M4 §3 regions of
    the `fvapi-store-m4-reader-probe` build (stock or an arm's) per grid point: a plain run (exit 0 + one results
    line), then the run under `fresh-observe.py` (each region called twice, the warm call's (live, peak, alloc)
    graded; the probe's final status line = the plain run's line + rc=0): `--expect flat` (default) | `grow` (the
    stock red) | `exact=S` (alloc = S·N + c, one c across N, 0 <= c <= 64: M4 §3; n2s arm = exact=0); n3s results 1
    (mode a) | 2 (mode b), t1err results 1 + `refreshViews` flat in H;
  mp REGION FAMILY CASE X1,X2,... PROBE — store walks SW-A6: the `fvapi-store-m4-meaning-probe` build per grid point
    (REGION frozen (+ step once SW-A6 lands); FAMILY audit|origin|row|entry|answer|admission|delivery|descriptor; CASE
    pos | bad | none | kind | absent per MP_CELLS): a plain run (exit 0 + one results line: [1, 1] pos | [0, 0]
    otherwise), then one observed run per pin of the cell (window PARENT = m4_mp_run, START/CHECK = the region's
    call/return, HIT = the pin, its instruction checked in the probe binary); each pin's per-call hitn by X must equal
    its frozen level (flat K | S·X + C); pos = the exact payload, bad = a wrong payload of the right kind (the frozen
    scan's false tail), none = no record, kind = a wrong-kind ref, absent = the descriptor pin's synthetic control;
--symbols FILE = JSON {"roles": {SHAPE: {writer|reader|alloc: symbol(s)}}, "trace": {SHAPE: {window: [subn...]} |
{"@X": {window: [subn...]}}}} (an arm's map: names + registered traces alone, any other key = usage; default = the
stock role map, M4 §0; minima follow the roles). --profile stock|lazy-alloc = the acceptance profile (M4 §9 R14):
lazy-alloc = the arm's on-demand allocator membership: f1r, f1r-pure, W3, f3c, f3c-pure grade their alloc role per
compiled entry (U = `allocatedHas`, B = `allocatedHas___boxed`; the map's alloc role must be exactly [U, B]) against
LAZY's floors in place of the stock `allocatedIds` minimum, and census adds the route binding (U + B defined at
distinct addresses, no direct call/jmp between them: the observer counts every SUB entry, so a nested entry would
count twice).
--plant PLANT = an M4 §7 qualification plant: repeat1 (`repeat`: repetition 1 marked failed) | probe-exit |
probe-exit-first | probe-once (`rp` + `mp`: the probe exits 3 after its regions at every size |
at the first size alone | calls each region once) | mp-level (`mp`: every expected level one higher).
rc 0 pass, 1 finding / incomplete / failed expectation, 2 usage."""

from __future__ import annotations

import ast
import contextlib
import copy
import hashlib
import importlib
import io
import importlib.util
import json
import re
import subprocess
import sys
import tempfile
import time
from collections.abc import Callable, Mapping
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent


def _load(name: str, path: Path) -> Any:
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


hp = _load("hist_probe", HERE.parent / "model" / "hist-probe.py")
observe, grader = hp.observe, hp.grader
P = "lp_fvapi_Fvapi_Store_"
Q = "lp_fvapi___private_Fvapi_Store_"
MODEL = {"parent": hp.STOCK["parent"], "program": hp.STOCK["program"], "forecast": hp.STOCK["forecast"],
         "eval": hp.STOCK["eval"]}
PURE = Q + "DevRuntime_0__Fvapi_Store_DevRuntime_batch"
# The pure window's thread anchor = the operation dispatcher that calls the pure `batch` (the observer refuses a window
# whose parent is its own START/CHECK function); the model windows anchor on `modelBatch`.
DISPATCH = Q + "DevRuntime_0__Fvapi_Store_DevRuntime_dispatchOperation"
Cmds = list[dict[str, Any]]
# Qualification plants (M4 §7): repetition 1 marked failed | the RP probe exits 3 after its regions (every size | the
# first size alone) | the RP probe calls each region once.
PLANTS = ("repeat1", "probe-exit", "probe-exit-first", "probe-once", "mp-level")
PLANT = ""


class Fx(hp.Fixture):
    """hist-probe's Fixture with per-shape limits on top of its defaults."""

    def __init__(self, ctx: Any, session: Any, extra: dict[str, Any]) -> None:
        big = ctx.oracle.MAX
        conf: dict[str, Any] = {"queue_retained_bytes": big, "batch_retained_bytes": big, "queue_reply_bytes": big,
                                "reply_bytes": big, "tail_bytes": big, "batch_commands": hp.BATCH,
                                "queue_commands": hp.BATCH}
        conf.update(extra)
        self.session = session
        self.w = ctx.model.World(session, configuration=ctx.oracle.configure(**conf))
        self.basis = self.w.state.basis()
        self.snapshot = {}
        self.rows = {}
        self.created = 0
        self.digest = hashlib.sha256()


def chunks(n: int) -> list[int]:
    return [min(hp.BATCH, n - i) for i in range(0, n, hp.BATCH)]


def f1_setup(fx: Fx, parts: list[int]) -> dict[str, Any]:
    request = fx.w.request(statement="tier-b history fixture", idempotency_key=hp.KEY)
    for n in parts:
        tags = [r["tag"] for r in fx.ok(fx.batch([request] * n), "f1 setup")]
        fx.created += tags[0] == "created"
    return request


def attempt(fx: Fx, row: str, number: int, version: int, event: int) -> dict[str, Any]:
    payload = {"caller_id": fx.w.actor()["caller_id"], "row": row, "number": number, "version": version,
               "event": event, "state": "active", "claimed_ms": 0, "expires_ms": 100}
    return fx.w.stage_record("row-attempt", payload)


A_MAX = 520
STEP = 64  # setup batch size for attempt + admission cohorts. The model backend draws temporary names from a
#            configure tape capped at 1,024 per session (DevConfig.lean:26); attempt-bearing claims + admissions use
#            it up (a write then fails before commit: `known_not_committed`), so their large grid points run on the
#            pure backend (`-pure` shapes) beside the model cohort's feasible points.


def f4_setup(fx: Fx, a: int, replays: int = 0) -> tuple[str, int]:
    """Rows R_t + R_p; A attempt-bearing claims on R_t; (A_MAX - A) attempt-free updates on R_p (+ replays of t)."""
    if not 0 < a <= A_MAX:
        raise SystemExit(f"m4-probe: A must be in 1..{A_MAX}")
    t = fx.w.request(statement="tier-b nested target", idempotency_key="tierb-f4-t")
    p = fx.w.request(statement="tier-b nested pad")
    rows = [r["row"]["payload"]["id"] for r in fx.ok(fx.batch([t, p]), "f4 rows")]
    fx.created += 2
    rt, rp = rows
    cmds: Cmds = [fx.w.update(rt, action="claim", state="being_proved", expected_revision=i,
                              attempt=attempt(fx, rt, i, 1, i)) for i in range(1, a + 1)]
    cmds += [fx.w.update(rp, action="decline", state="declined", reason=f"p{j % 2}", expected_revision=j + 1)
             for j in range(A_MAX - a)]
    for i in range(0, len(cmds), STEP):
        fx.ok(fx.batch(cmds[i:i + STEP]), "f4 updates")
    for n in chunks(replays):
        fx.ok(fx.batch([t] * n), "f4 replays")
    return rt, a + 1


def tags(header: dict[str, Any]) -> list[str]:
    out: list[str] = []
    for r in header["result"]["results"]:
        if "result" not in r:
            out.append("error:" + str((r.get("error") or {}).get("tag")))
            continue
        res = r["result"]
        tag = str(res.get("tag"))
        if tag == "answer" and res.get("row"):
            tag = "new" if ((res["row"].get("payload") or {}).get("revision")) == 1 else "coalesce"
        out.append(tag)
    return out


@dataclass
class Shape:
    """One §2 cohort: setup + measured batch for grid value X, effects, roles (stock map), per-phase minima."""
    build: Callable[[Fx, int], Cmds]
    want: list[str] | Callable[[int], list[str]]
    roles: dict[str, Any]
    minima: dict[str, tuple[int, int, int]]
    expect: str = "flat"
    backend: str = "model"
    forbid: tuple[str, ...] = ()
    # SW-A3 post-fix cells: forbidden scans as full-match regexes over `nm` (absent = 0 entries) + countsweep's
    # growth roles (expect "measure": these strictly increase over X, the rest are recorded).
    forbid_re: tuple[str, ...] = ()
    measure: tuple[str, ...] = ()
    # expect "measure": each measure role's exact per-phase increments (E, F, R) at X (pre-registered from source).
    predict: Callable[[int], tuple[int, int, int]] | None = None
    config: Callable[[int], dict[str, Any]] = field(default=lambda x: {})
    # T2: "GMP/libc births inside `overflowing` = 0" — the observer attributes births per window, not per allocator
    # route (its mode changes the required symbols alone; every present allocator is probed), so the observable grade
    # is every SUB birth = 0 (suba 0 at each CHECK), a superset of the GMP/libc route.
    zero: bool = False
    # T1 cells: close → open after the measured batch = plant (iii)'s second detector (startup's view check on the
    # sealed root, `Startup.lean:270–277`: a wrong stored tail total = `.corrupt .graph` there).
    reopen: bool = False
    pins: dict[str, str] = field(default_factory=dict)  # `iter` point → its instruction (objdump, whitespace-collapsed)
    # SW-A1 (the `predict` form per key): X → {role symbol | `iter` point: its exact (E, F − E, R − F) | (P,)};
    # count grades every key, an absent key = FAIL; a None phase = ungraded (SW-A5: a shared symbol's phases the
    # measured guard never runs in).
    levels: Callable[[int], Mapping[str, tuple[int | None, ...]]] | None = None


def f1r(fx: Fx, h: int) -> Cmds:
    request = f1_setup(fx, chunks(h))
    return [request, fx.miss("f1-a", 1)]


def f1_batch(fx: Fx, h: int) -> Cmds:
    f1_setup(fx, chunks(h))
    return [fx.miss("f1-a"), fx.miss("f1-a", 1)]


def f2_batch(fx: Fx, h: int) -> Cmds:
    return hp.build("f2", h, fx)


def f4w(fx: Fx, a: int) -> Cmds:
    rt, rev = f4_setup(fx, a)
    return [fx.w.update(rt, action="claim", state="being_proved", expected_revision=rev,
                        attempt=attempt(fx, rt, a + 1, 1, a + 1)),
            fx.w.update(rt, action="claim", state="being_proved", expected_revision=rev + 1,
                        attempt=attempt(fx, rt, a + 1, 2, a + 2))]


def f4o(fx: Fx, replays: int) -> Cmds:
    rt, rev = f4_setup(fx, 64, replays)
    return [fx.w.update(rt, action="claim", state="being_proved", expected_revision=rev,
                        attempt=attempt(fx, rt, 65, 1, 65)),
            fx.w.update(rt, action="claim", state="being_proved", expected_revision=rev + 1,
                        attempt=attempt(fx, rt, 65, 2, 66))]


def f4r(fx: Fx, a: int) -> Cmds:
    rt, rev = f4_setup(fx, a)
    return [fx.w.update(rt, action="claim", state="being_proved", expected_revision=rev,
                        attempt=attempt(fx, rt, a + 3, 1, a + 1)),
            fx.w.update(rt, action="claim", state="being_proved", expected_revision=rev,
                        attempt=attempt(fx, rt, a + 1, 1, a + 1))]


def qa_obp(fx: Fx, r: int) -> Cmds:
    """Section A red check (review row 69, SW-A3): R open miss rows (distinct keys), then one claim on the first; its
    `OpenBindingPreserved` decision tests `rowIsCurrent` per stored revision ⇒ ≈ R(R+1)/2 tests (source count)."""
    first: tuple[str, int] | None = None
    for i in range(0, r, hp.BATCH):
        n = min(hp.BATCH, r - i)
        out = fx.ok(fx.batch([fx.miss(f"qa-obp-{i + j}", j) for j in range(n)]), "qa-obp setup")
        fx.created += n
        if first is None:
            row = out[0]["row"]["payload"]
            first = (row["id"], row["revision"])
    if first is None:
        raise SystemExit("m4-probe: QA-obp needs R >= 1")
    return [fx.w.update(first[0], action="claim", state="being_proved", expected_revision=first[1])]


def qa_coal(fx: Fx, k: int) -> Cmds:
    """Section A red check (SW-A3): one miss row coalesced k times, each round under one newer pad row (m = k), then
    one more coalescing miss: `coalescingRow` tests `rowIsCurrent` per qualifying revision ⇒ ≈ k·(m+1) (source)."""
    for i in range(k):
        fx.ok(fx.batch([fx.miss("qa-coal-target", 0), fx.miss(f"qa-coal-pad-{i}", 1)]), "qa-coal setup")
    fx.created += 1 + k
    return [fx.miss("qa-coal-target", 0)]


QA_AREV_A = 2  # SW-A3 k-axis control: a fixed positive attempt count while k grows


def qa_arev(fx: Fx, k: int) -> Cmds:
    """Section A red check (SW-A3 k-axis): one miss row with QA_AREV_A attempt-bearing claims, then k coalescing misses
    (attempt-free revisions), then one attempt-bearing claim: each `attemptsRevisionIdx` call scans the row's whole
    committed revision spine (`Hist.findScan`'s loop, no per-element call) ⇒ iterations ∝ k at fixed a (source)."""
    row = fx.ok(fx.batch([fx.miss("qa-arev", 0)]), "qa-arev row")[0]["row"]["payload"]["id"]
    fx.created += 1
    for i in range(1, QA_AREV_A + 1):
        fx.ok(fx.batch([fx.w.update(row, action="claim", state="being_proved", expected_revision=i,
                                    attempt=attempt(fx, row, i, 1, i))]), "qa-arev attempts")
    for i in range(0, k, hp.BATCH):
        fx.ok(fx.batch([fx.miss("qa-arev", j) for j in range(min(hp.BATCH, k - i))]), "qa-arev coalesce")
    n = QA_AREV_A + 1
    return [fx.w.update(row, action="claim", state="being_proved", expected_revision=n + k,
                        attempt=attempt(fx, row, n, 1, n))]


def qa_meana(fx: Fx, h: int) -> Cmds:
    """SW-A6 answers family: h lookup misses with distinct keys (h answers, h origins, h rows); measured = one more miss
    with fresh keys (roots: audit, origin, row, answer)."""
    for i in range(0, h, hp.BATCH):
        n = min(hp.BATCH, h - i)
        fx.ok(fx.batch([fx.miss(f"qa-meana-{i + j}", j) for j in range(n)]), "qa-meana setup")
    fx.created += h
    return [fx.miss("qa-meana-new", 0)]


def qa_target(fx: Fx, name: str) -> str:
    """A fresh miss row + QA_AREV_A attempt-bearing claims (revision QA_AREV_A + 1); returns its id."""
    row = fx.ok(fx.batch([fx.miss(name, 0)]), f"{name} row")[0]["row"]["payload"]["id"]
    fx.created += 1
    for i in range(1, QA_AREV_A + 1):
        fx.ok(fx.batch([fx.w.update(row, action="claim", state="being_proved", expected_revision=i,
                                    attempt=attempt(fx, row, i, 1, i))]), f"{name} attempts")
    return row


def qa_claim(fx: Fx, row: str, revision: int) -> dict[str, Any]:
    n = QA_AREV_A + 1
    return fx.w.update(row, action="claim", state="being_proved", expected_revision=revision,
                       attempt=attempt(fx, row, n, 1, n))


def qa_coalk(fx: Fx, k: int) -> Cmds:
    """SW-A3 fix cell, k-axis at fixed m: the target miss coalesced k times (one pad row in the first round alone),
    then one more coalescing miss."""
    fx.ok(fx.batch([fx.miss("qa-coal-target", 0), fx.miss("qa-coal-pad", 1)]), "qa-coalk setup")
    for _ in range(1, k):
        fx.ok(fx.batch([fx.miss("qa-coal-target", 0)]), "qa-coalk setup")
    fx.created += 2
    return [fx.miss("qa-coal-target", 0)]


def qa_coalm(fx: Fx, m: int) -> Cmds:
    """SW-A3 fix cell, m-axis at fixed k: one target miss row, m newer open pad rows (distinct keys), then one
    coalescing miss. The open-miss point lookup searches one part of ≤ 1,024 items: `K2Parts.apply_shape`, proved,
    not measured (this grid stays inside one part)."""
    fx.ok(fx.batch([fx.miss("qa-coal-target", 0)]), "qa-coalm target")
    for i in range(0, m, hp.BATCH):
        n = min(hp.BATCH, m - i)
        fx.ok(fx.batch([fx.miss(f"qa-coalm-pad-{i + j}", j) for j in range(n)]), "qa-coalm pads")
    fx.created += 1 + m
    return [fx.miss("qa-coal-target", 0)]


def qa_h(fx: Fx, h: int) -> Cmds:
    """SW-A3 fix cell, H-axis: a target row with QA_AREV_A attempt-bearing claims beside h unrelated open miss rows
    (distinct keys); measured = one attempt-bearing claim on the target. Grades A3's lookups alone: the 13
    StateOracle fields still frozen keep their scans (A1/A2/A4–A8 own them)."""
    row = qa_target(fx, "qa-h-target")
    for i in range(0, h, hp.BATCH):
        n = min(hp.BATCH, h - i)
        fx.ok(fx.batch([fx.miss(f"qa-h-pad-{i + j}", j) for j in range(n)]), "qa-h pads")
    fx.created += h
    return [qa_claim(fx, row, QA_AREV_A + 1)]


def qa_arevb(fx: Fx, b: int) -> Cmds:
    """SW-A3 batch-size measurement (reviewer-39 R11 = pass: a named NEW multiplicity): a target row with
    QA_AREV_A attempt-bearing claims; measured batch = b fresh misses (b NEW authority events) then one
    attempt-bearing claim on the target. Each NEW revision's generation join (`introducedGenerationIdx`: a committed
    index miss) walks the authority events beyond the batch base: per lookup ∝ its NEW prefix, per batch ≈ b²/2."""
    row = qa_target(fx, "qa-arevb-target")
    return [fx.miss(f"qa-arevb-new-{j}", j) for j in range(b)] + [qa_claim(fx, row, QA_AREV_A + 1)]


def qa_replay(fx: Fx, h: int) -> Cmds:
    """SW-A2 red check (origins axis): h requests with distinct idempotency keys (h origins, 0 answers); measured = one
    request with a fresh key: `idempotentOrigin`'s scan walks all h origins (no match) and the row allocation's
    `allocatedHas` origins loop walks them again (a fresh id) ⇒ iterations ∝ h at both pins (source)."""
    for i in range(0, h, hp.BATCH):
        n = min(hp.BATCH, h - i)
        fx.ok(fx.batch([fx.w.request(statement=f"qa-replay {i + j}", idempotency_key=f"qa-replay-{i + j}")
                        for j in range(n)]), "qa-replay setup")
    fx.created += h
    return [fx.w.request(statement="qa-replay fresh", idempotency_key="qa-replay-fresh")]


def qa_alloc(fx: Fx, h: int) -> Cmds:
    """SW-A2 red check (answers axis): h same-key misses (1 origin, h answers); measured = one key-free request: the row
    allocation's `allocatedHas` answers loop walks all h answers (a fresh id) ⇒ iterations ∝ h (source)."""
    for _ in range(h):
        fx.ok(fx.batch([fx.miss("qa-alloc", 0)]), "qa-alloc setup")
    fx.created += 1
    return [fx.w.request(statement="qa-alloc fresh")]


def qa_ids(*numbers: int) -> list[dict[str, str]]:
    return [{"bytes": f"{n:032x}"} for n in numbers]


def qa_replay_hit(fx: Fx, h: int) -> Cmds:
    """SW-A2 fix cell (origins axis, hit): h keyed requests; measured = a replay of the OLDEST one (same key + intent):
    the frozen scan finds the oldest binding last (newest-first walk), the point lookup at fixed width."""
    qa_replay(fx, h)
    return [fx.w.request(statement="qa-replay 0", idempotency_key="qa-replay-0")]


def qa_collide_o(fx: Fx, h: int) -> Cmds:
    """SW-A2 fix cell (origins axis, collision): h key-free requests take ids 1..h; the measured request's first
    candidate = 1 (the OLDEST origin id), then h + 1 (`config` = that tape)."""
    for i in range(0, h, hp.BATCH):
        n = min(hp.BATCH, h - i)
        fx.ok(fx.batch([fx.w.request(statement=f"qa-collide-o {i + j}") for j in range(n)]), "qa-collide-o setup")
    fx.created += h
    return [fx.w.request(statement="qa-collide-o fresh")]


def qa_collide_x(fx: Fx, h: int) -> Cmds:
    """SW-A2 fix cell (another caller, collision): h key-free requests by caller `qa-other` take ids 1..h; the
    founder's measured request's first candidate = 1 (another caller's OLDEST origin id), then h + 1 (`config`)."""
    for i in range(0, h, hp.BATCH):
        n = min(hp.BATCH, h - i)
        fx.ok(fx.batch([fx.w.request(statement=f"qa-collide-x {i + j}", caller="qa-other") for j in range(n)]),
              "qa-collide-x setup")
    fx.created += h
    return [fx.w.request(statement="qa-collide-x fresh")]


def qa_collide_a(fx: Fx, h: int) -> Cmds:
    """SW-A2 fix cell (answers axis, collision): h same-key misses = row 1 + answers 2..h + 1; the measured key-free
    request's first candidate = 2 (the OLDEST answer id), then h + 2 (`config` = that tape)."""
    for _ in range(h):
        fx.ok(fx.batch([fx.miss("qa-collide-a", 0)]), "qa-collide-a setup")
    fx.created += 1
    return [fx.w.request(statement="qa-collide-a fresh")]


def qa_noalloc(fx: Fx, h: int) -> Cmds:
    """SW-A2 off-route control: h key-free requests; measured = a claim on the newest row (no allocation, no replay)."""
    row = ""
    for i in range(0, h, hp.BATCH):
        n = min(hp.BATCH, h - i)
        got = fx.ok(fx.batch([fx.w.request(statement=f"qa-noalloc {i + j}") for j in range(n)]), "qa-noalloc setup")
        row = got[-1]["row"]["payload"]["id"]
    fx.created += h
    return [fx.w.update(row, action="claim", state="being_proved", expected_revision=1)]


def qa_pad(fx: Fx, n: int, name: str) -> None:
    """n key-free requests = n single-revision rows (attempt-free OLD revisions)."""
    for i in range(0, n, hp.BATCH):
        fx.ok(fx.batch([fx.w.request(statement=f"{name} {i + j}") for j in range(min(hp.BATCH, n - i))]),
              f"{name} setup")
    fx.created += n


def qa_ovf_row(fx: Fx, name: str, a: int) -> str:
    """A miss row + a attempt-bearing claims (revisions 1..a + 1; revision j holds j − 1 attempts); returns its id."""
    row = fx.ok(fx.batch([fx.miss(name, 0)]), f"{name} row")[0]["row"]["payload"]["id"]
    fx.created += 1
    for i in range(1, a + 1):
        fx.ok(fx.batch([fx.w.update(row, action="claim", state="being_proved", expected_revision=i,
                                    attempt=attempt(fx, row, i, 1, i))]), f"{name} attempts")
    return row


def qa_ovf_claim(fx: Fx, row: str, a: int) -> dict[str, Any]:
    """The fixed delta: one attempt-bearing claim on a row holding a attempts (one NEW revision, one appended)."""
    return fx.w.update(row, action="claim", state="being_proved", expected_revision=a + 1,
                       attempt=attempt(fx, row, a + 1, 1, a + 1))


def qa_ovf(fx: Fx, h: int) -> Cmds:
    """SW-A4 red check (fresh-request cell): h single-revision rows; measured = one key-free request (its NEW row holds
    no attempt): every frozen overflow check walks all h + 1 revisions of `next` (five outer loops)."""
    qa_pad(fx, h, "qa-ovf")
    return [fx.w.request(statement="qa-ovf fresh")]


def qa_ovfn(fx: Fx, n: int) -> Cmds:
    """SW-A4 red check (OLD revision axis): target R with QA_AREV_A attempts + n padding rows; measured = the fixed
    delta on R: the frozen check walks n + QA_AREV_A + 2 revisions per call, its nested loop the same attempts."""
    row = qa_ovf_row(fx, "qa-ovfn", QA_AREV_A)
    qa_pad(fx, n, "qa-ovfn pad")
    return [qa_ovf_claim(fx, row, QA_AREV_A)]


def qa_ovfa(fx: Fx, a: int) -> Cmds:
    """SW-A4 red check (held-attempt axis): target R with a attempts + QA_OVF_N − a − 1 padding rows (OLD revision count
    fixed at QA_OVF_N); measured = the fixed delta on R: the frozen nested loop walks every revision's attempts =
    (a + 1)(a + 2)/2 per call; its outer loops QA_OVF_N + 1 (flat)."""
    row = qa_ovf_row(fx, "qa-ovfa", a)
    qa_pad(fx, QA_OVF_N - a - 1, "qa-ovfa pad")
    return [qa_ovf_claim(fx, row, a)]


def qa_ovfb(fx: Fx, b: int) -> Cmds:
    """SW-A4 red check (earlier accepted commands at fixed OLD): target R with QA_AREV_A attempts + QA_OVF_H padding
    rows; measured batch = b key-free requests, then the fixed delta on R: each command's frozen check walks OLD + the
    batch's earlier NEW revisions + its own."""
    row = qa_ovf_row(fx, "qa-ovfb", QA_AREV_A)
    qa_pad(fx, QA_OVF_H, "qa-ovfb pad")
    return [fx.w.request(statement=f"qa-ovfb new {j}") for j in range(b)] + [qa_ovf_claim(fx, row, QA_AREV_A)]


def qa_ovf0(fx: Fx, a: int) -> Cmds:
    """SW-A4 fix cell, k = 0 (a proposal without a NEW revision): a keyed request K, then R with a attempts (R's last
    revision = the state's newest); measured = a replay of K: the twin walks no revision and no attempt (flat over a),
    while a walk over the newest row's attempts (or every revision) grows with a there."""
    fx.ok(fx.batch([fx.w.request(statement="qa-ovf0 key", idempotency_key="qa-ovf0-key")]), "qa-ovf0 key")
    fx.created += 1
    qa_ovf_row(fx, "qa-ovf0", a)
    return [fx.w.request(statement="qa-ovf0 key", idempotency_key="qa-ovf0-key")]


def qa_att_versions(fx: Fx, name: str, a: int) -> str:
    """A miss row + one attempt number with a versions: claims carrying (1, v, v), v = 1..a (the same claimed + expires
    = AttemptEvolution's same-number arm); returns its id (revision a + 1)."""
    row = fx.ok(fx.batch([fx.miss(name, 0)]), f"{name} row")[0]["row"]["payload"]["id"]
    fx.created += 1
    for v in range(1, a + 1):
        fx.ok(fx.batch([fx.w.update(row, action="claim", state="being_proved", expected_revision=v,
                                    attempt=attempt(fx, row, 1, v, v))]), f"{name} versions")
    return row


def qa_atte(fx: Fx, a: int) -> Cmds:
    """SW-A7 red check (events of one number): R holds a versions of number 1; measured = version a + 1 (the head
    number): the frozen find stops at the newest event and skips the fold, while the successor's Row.Shape walks all
    a + 1 attempts (shape + event chain) and the build's attemptCount folds them (source)."""
    row = qa_att_versions(fx, "qa-atte", a)
    return [fx.w.update(row, action="claim", state="being_proved", expected_revision=a + 1,
                        attempt=attempt(fx, row, 1, a + 1, a + 1))]


def qa_atth(fx: Fx, a: int) -> Cmds:
    """SW-A7 red check (non-head number): R holds numbers 1..a (one event each); measured = version 2 of number 1: the
    frozen find walks back over all a events (source)."""
    row = qa_ovf_row(fx, "qa-atth", a)
    return [fx.w.update(row, action="claim", state="being_proved", expected_revision=a + 1,
                        attempt=attempt(fx, row, 1, 2, a + 1))]


def qa_attn(fx: Fx, a: int) -> Cmds:
    """SW-A7 red check (a new number): R holds numbers 1..a; measured = number a + 1, version 1: the frozen find misses
    after a events and the none-arm fold walks all a for the maximum (source)."""
    row = qa_ovf_row(fx, "qa-attn", a)
    return [qa_ovf_claim(fx, row, a)]


def qa_attx(fx: Fx, a: int) -> Cmds:
    """SW-A7 post-fix (a reached rejecting arm): R holds numbers 1..a (one event each); measured = number 1 at
    version 3 with the right ordinal (its newest is version 1): AttemptAppend refuses it (`invalid`) at the version
    check; the frozen decision's find walks back over all a events first (source)."""
    row = qa_ovf_row(fx, "qa-attx", a)
    return [fx.w.update(row, action="claim", state="being_proved", expected_revision=a + 1,
                        attempt=attempt(fx, row, 1, 3, a + 1))]


def t1op(fx: Fx, s: int) -> Cmds:
    f1_setup(fx, [450, 62] if s == 1 else [449, 63])
    return [fx.miss("f1-a"), fx.miss("f1-a", 1)]


def t1opx(fx: Fx, x: int) -> Cmds:
    """M4 §9 R11 fixed-branch cell: X = 100·H + t ⇒ setup [H − t, t] (the first batch checkpoints, the second leaves
    tail t), then f1's two-event batch."""
    h, t = divmod(x, 100)
    f1_setup(fx, [h - t, t])
    return [fx.miss("f1-a"), fx.miss("f1-a", 1)]


def f3_setup(fx: Fx, n: int) -> tuple[Any, list[Any], dict[str, Any]]:
    """M4 f3a: B0 provision profile + challenge; B1 request r0; B2 n admits; B3 n issue-references (request r0);
    B4 n fresh challenges, in that order, each phase in batches of STEP. Oracle-checked `World.batch`: returns
    (facts, [draft e_1], r0); a draft used in the measured batch is staged right before it."""
    if not 0 < n <= 256:
        raise SystemExit("m4-probe: n must be in 1..256")
    cand = importlib.import_module("TestsU4.candidates")
    issue = importlib.import_module("TestsU4.issue_fixture")
    w, founder = fx.w, fx.w.actor()["caller_id"]
    facts = cand.Candidates(w)
    facts.provision()
    w.batch([w.request(statement="retained original request")])
    r0 = w.actual_audits[-1]["record"]
    drafts: list[Any] = []
    for lo in range(0, n, STEP):
        step = [facts.draft(f"e{i}") for i in range(lo + 1, min(n, lo + STEP) + 1)]
        fx.digest.update(hp.canon(w.batch([facts.admit(d) for d in step])))
        drafts += step
    for lo in range(0, n, STEP):
        fx.digest.update(hp.canon(w.batch([{"type": "issue-reference", "caller_id": founder, "receipt": issue.delivery(
            w, r0, d.entry, facts.profile_ref, at_ms=lo + k)} for k, d in enumerate(drafts[lo:lo + STEP])])))
    for lo in range(0, n, STEP):
        fx.digest.update(hp.canon(w.batch([{"type": "provision", "caller_id": founder, "record": challenge(fx, k)}
                                           for k in range(lo, min(n, lo + STEP))])))
    fx.created += 1
    print(f"m4 f3 n={n} vector entries={n} admissions={n} deliveries={n} descriptors={n + 2} "
          f"authority={3 * n + 3} (by construction; oracle-checked setup)", flush=True)
    return facts, drafts[:1], r0


def challenge(fx: Fx, k: int) -> dict[str, Any]:
    source = fx.w.stage_blob(f"tier-b challenge source {k}\n".encode())
    return fx.w.stage_record("challenge", {
        "caller_id": fx.w.actor()["caller_id"], "format": "synthetic.challenge.v1", "version": 1,
        "challenge": fx.w.stage_blob(f"tier-b challenge artifact {k}".encode()), "expected_source": source,
        "snapshot_sha256": source["sha256"], "provenance": "founder_provisioned", "provisioned_ms": 0})


def qa_meanxe(fx: Fx, n: int) -> Cmds:
    """SW-A6 refusal route (reviewer-43; researcher-33 T7): n admits (n OLD entries), then a draft whose receipt R gets
    a twin R′ for the same tuple + committed challenge, its evidence head alone different (the first evidence record's
    first kernel `wall_ms` + 1: no check equates it; R′ → R′ admits = a6-cases T2); the staged entry names R′, the
    command carries R ⇒ the physical + P17 checks pass, the NEW `.entry` root's admission field ≠ the bound R ⇒ the
    frozen scan walks every OLD entry (the false tail), the twin the NEW suffix alone; refused caller_reference."""
    cand = importlib.import_module("TestsU4.candidates")
    w = fx.w
    facts = cand.Candidates(w)
    facts.provision()
    for lo in range(0, n, STEP):
        step = [facts.draft(f"x{i}") for i in range(lo + 1, min(n, lo + STEP) + 1)]
        fx.digest.update(hp.canon(w.batch([facts.admit(d) for d in step])))
    d = facts.draft(f"x{n + 1}")
    objects = w.oracle.objects
    ev = copy.deepcopy(objects[("evidence", d.evidence[0]["sha256"])])
    ev["kernels"][0]["wall_ms"] += 1
    head = facts.head({"name": "evidence", "entry": {"id": d.entry["id"], "revision": d.entry["revision"]}},
                      [w.stage_record("evidence", ev), *d.evidence[1:]])
    r2 = w.stage_record("admission-receipt", {**objects[("admission-receipt", d.receipt["sha256"])], "evidence": head})
    e2 = {**d.entry, "admission": r2}
    return [facts.admit(cand.Draft(e2, w.stage_record("entry-revision", e2), d.receipt, d.evidence))]


def qa_meanxd(fx: Fx, n: int) -> Cmds:
    """SW-A6 refusal control (reviewer-43): n provisions, then a provision of a structurally valid challenge whose
    stored caller_id ≠ the founder (the command's caller = the founder): the descriptor arm reaches its founder test
    and refuses; membership precedes it and the NEW descriptor heads the list ⇒ no OLD tail on either driver."""
    w, founder = fx.w, fx.w.actor()["caller_id"]
    for lo in range(0, n, STEP):
        fx.digest.update(hp.canon(w.batch([{"type": "provision", "caller_id": founder, "record": challenge(fx, k)}
                                           for k in range(lo, min(n, lo + STEP))])))
    source = w.stage_blob(f"tier-b challenge source {n}\n".encode())
    record = w.stage_record("challenge", {
        "caller_id": "other-caller", "format": "synthetic.challenge.v1", "version": 1,
        "challenge": w.stage_blob(f"tier-b challenge artifact {n}".encode()), "expected_source": source,
        "snapshot_sha256": source["sha256"], "provenance": "founder_provisioned", "provisioned_ms": 0})
    return [{"type": "provision", "caller_id": founder, "record": record}]


def a1_entries(fx: Fx, n: int) -> tuple[Any, list[Any], dict[str, Any]]:
    """SW-A1 axis A: provision profile + challenge; request r0; n admits e_1..e_n in batches of STEP; no deliveries.
    Returns (facts, drafts, r0)."""
    if not 0 < n <= 256:
        raise SystemExit("m4-probe: n must be in 1..256")
    cand = importlib.import_module("TestsU4.candidates")
    w = fx.w
    facts = cand.Candidates(w)
    facts.provision()
    w.batch([w.request(statement="retained original request")])
    r0 = w.actual_audits[-1]["record"]
    drafts: list[Any] = []
    for lo in range(0, n, STEP):
        step = [facts.draft(f"e{i}") for i in range(lo + 1, min(n, lo + STEP) + 1)]
        fx.digest.update(hp.canon(w.batch([facts.admit(d) for d in step])))
        drafts += step
    fx.created += 1
    print(f"m4 a1 axis=entries n={n} entries={n} deliveries=0", flush=True)
    return facts, drafts, r0


def a1_receipts(fx: Fx, n: int) -> tuple[Any, Any, dict[str, Any]]:
    """SW-A1 axis B: provision; request r0; one admit e_1; n issue-references for e_1 (receipts differ in at_ms =
    0..n-1). Returns (facts, e_1's draft, r0)."""
    if not 0 < n <= 256:
        raise SystemExit("m4-probe: n must be in 1..256")
    cand = importlib.import_module("TestsU4.candidates")
    issue = importlib.import_module("TestsU4.issue_fixture")
    w, founder = fx.w, fx.w.actor()["caller_id"]
    facts = cand.Candidates(w)
    facts.provision()
    w.batch([w.request(statement="retained original request")])
    r0 = w.actual_audits[-1]["record"]
    e1 = facts.draft("e1")
    fx.digest.update(hp.canon(w.batch([facts.admit(e1)])))
    for lo in range(0, n, STEP):
        fx.digest.update(hp.canon(w.batch([{"type": "issue-reference", "caller_id": founder, "receipt": issue.delivery(
            w, r0, e1.entry, facts.profile_ref, at_ms=k)} for k in range(lo, min(n, lo + STEP))])))
    fx.created += 1
    print(f"m4 a1 axis=receipts n={n} entries=1 deliveries={n}", flush=True)
    return facts, e1, r0


def a1_issue(fx: Fx, r0: dict[str, Any], entry: dict[str, Any], facts: Any, at_ms: int) -> Cmds:
    issue = importlib.import_module("TestsU4.issue_fixture")
    receipt = issue.delivery(fx.w, r0, entry, facts.profile_ref, at_ms=at_ms)
    return [{"type": "issue-reference", "caller_id": fx.w.actor()["caller_id"], "receipt": receipt}]


# SW-A1 red cells (far end, advisor 1129v: `Hist.any` = newest-first + early exit ⇒ C07, P17 + the receipt duplicate
# target the OLDEST item (e_1 | the first receipt) or a miss; `entryAt` (findScan + oldest) + `latestEntryRevision`
# (foldl) walk the whole list on every route).
def qa_enthit(fx: Fx, n: int) -> Cmds:  # lookup hit on e_1: the guards' entryAt + P17 at its far end
    facts, drafts, _ = a1_entries(fx, n)
    return [facts.lookup(drafts[0].entry)]


def qa_enthitn(fx: Fx, n: int) -> Cmds:  # lookup hit on e_n (the newest): findScan meets it first, `oldest` walks
    # the other n - 1 (+0xda); P17's newest-first `any` matches at the head
    facts, drafts, _ = a1_entries(fx, n)
    return [facts.lookup(drafts[-1].entry)]


def qa_entchk(fx: Fx, n: int) -> Cmds:  # check answer on e_1, noncertificate arm
    facts, drafts, _ = a1_entries(fx, n)
    return [facts.check_answer(drafts[0].entry)]


def qa_entchkc(fx: Fx, n: int) -> Cmds:  # check answer on e_1, certificate arm (kernel_certificate)
    facts, drafts, _ = a1_entries(fx, n)
    return [facts.check_answer(drafts[0].entry, status="kernel_certificate")]


def qa_entmiss(fx: Fx, n: int) -> Cmds:  # lookup hit naming a staged, never admitted identity
    facts, _, _ = a1_entries(fx, n)
    return [facts.lookup(facts.draft("ghost").entry)]


def qa_entadm(fx: Fx, n: int) -> Cmds:  # e_1 revision 2 (CAS reads latest 1; the duplicate test misses)
    facts, _, _ = a1_entries(fx, n)
    return [facts.admit(facts.draft("e1", 2))]


def qa_entadmn(fx: Fx, n: int) -> Cmds:  # a new id (latest 0 = expected)
    facts, _, _ = a1_entries(fx, n)
    return [facts.admit(facts.draft(f"e{n + 1}"))]


def qa_entdup(fx: Fx, n: int) -> Cmds:  # (e_1, 1) again with expected 1: the CAS passes, the duplicate test hits
    facts, drafts, _ = a1_entries(fx, n)
    command = facts.admit(drafts[0])
    command["expected_revision"] = 1
    return [command]


def qa_issold(fx: Fx, n: int) -> Cmds:  # issue-reference for e_1: C07 + P17 at the far end
    facts, drafts, r0 = a1_entries(fx, n)
    return a1_issue(fx, r0, drafts[0].entry, facts, n)


def qa_p17terms(fx: Fx, n: int) -> Cmds:  # e_1's tuple (C07 passes) with other terms: P17 refuses at its first site
    facts, drafts, r0 = a1_entries(fx, n)
    return a1_issue(fx, r0, {**drafts[0].entry, "terms": "m4 p17 other terms"}, facts, n)


def qa_issmiss(fx: Fx, n: int) -> Cmds:  # issue-reference naming an unretained entry: the C07 miss
    facts, _, r0 = a1_entries(fx, n)
    return a1_issue(fx, r0, facts.draft("ghost").entry, facts, n)


def qa_rcptnew(fx: Fx, n: int) -> Cmds:  # a new receipt: the duplicate scan walks every receipt
    facts, e1, r0 = a1_receipts(fx, n)
    return a1_issue(fx, r0, e1.entry, facts, n)


def qa_rcptdup(fx: Fx, n: int) -> Cmds:  # the oldest receipt again (at_ms 0): the duplicate at the far end
    facts, e1, r0 = a1_receipts(fx, n)
    return a1_issue(fx, r0, e1.entry, facts, 0)


def a5_neutral(fx: Fx, n: int, tag: str) -> None:
    w = fx.w
    for lo in range(0, n, STEP):
        fx.digest.update(hp.canon(w.batch([w.request(statement=f"m4 a5 neutral {tag}{i}")
                                           for i in range(lo, min(n, lo + STEP))])))


def a5_setup(fx: Fx, before: int, after: int = 0) -> tuple[Any, Any, dict[str, Any]]:
    """SW-A5 axis: provision; one admitted entry e_1 (catalog 1); BEFORE catalog-neutral requests (batches of STEP);
    MARK = the committed basis there; AFTER more neutral requests. Returns (facts, e_1's draft, MARK)."""
    if not 0 <= before <= 256 or not 0 <= after <= 256:
        raise SystemExit("m4-probe: a5 counts must be in 0..256")
    cand = importlib.import_module("TestsU4.candidates")
    w = fx.w
    facts = cand.Candidates(w)
    facts.provision()
    e1 = facts.draft("e1")
    fx.digest.update(hp.canon(w.batch([facts.admit(e1)])))
    a5_neutral(fx, before, "b")
    mark = w.state.basis()
    a5_neutral(fx, after, "a")
    fx.created += 1
    print(f"m4 a5 before={before} after={after} mark={mark['generation']}/{mark['operation']} "
          f"head={w.state.generation}/{w.state.operation} catalog={w.state.catalog}", flush=True)
    return facts, e1, mark


def a5_lookup(facts: Any, entry: dict[str, Any], basis: dict[str, Any]) -> dict[str, Any]:
    command = facts.lookup(entry)
    command["basis"] = basis
    return command


# SW-A5 red cells (axis X = OLD catalog-neutral authority events at a fixed NEW shape): the frozen guard
# `basisInvalid` = ValidAt's catalog fold over the basis prefix (keepPrefix = a drop of the newer events) + the
# committed/working arms' generationBoundary (a boundary loop over the whole newest list) + prefixGeneration (a drop).
def qa_bascur(fx: Fx, n: int) -> Cmds:  # lookup e_1 at the current committed head
    facts, e1, _ = a5_setup(fx, n)
    return [facts.lookup(e1.entry)]


def qa_baschk(fx: Fx, n: int) -> Cmds:  # check answer on e_1 at the current committed head
    facts, e1, _ = a5_setup(fx, n)
    return [facts.check_answer(e1.entry)]


def qa_bassem(fx: Fx, n: int) -> Cmds:  # a retained semantic failure at the exact current operation
    a5_setup(fx, n)
    w = fx.w
    context = w.context("check", b"\x00\xff\x0a", route_captures={"id": "missing"})
    return [{"type": "semantic-failure", "context": context, "route": "check", "status": 404,
             "outcome": "unknown_entry", "basis": w.state.basis()}]


def qa_bashisd(fx: Fx, n: int) -> Cmds:  # a historical committed boundary (right after e_1), X events after it
    facts, e1, mark = a5_setup(fx, 0, n)
    return [a5_lookup(facts, e1.entry, {**mark, "decision_operation": fx.w.state.operation})]


def qa_bashiso(fx: Fx, n: int) -> Cmds:  # a historical committed boundary after X events, 4 events after it
    facts, e1, mark = a5_setup(fx, n, 4)
    return [a5_lookup(facts, e1.entry, {**mark, "decision_operation": fx.w.state.operation})]


def qa_basmid(fx: Fx, n: int) -> Cmds:  # the head group's interior op (catalog at it = 1) → stale_basis
    facts, e1, _ = a5_setup(fx, n)
    cur = fx.w.state.basis()
    return [a5_lookup(facts, e1.entry, {**cur, "operation": cur["operation"] - 1})]


def qa_baswork(fx: Fx, n: int) -> Cmds:  # one batch: 2 requests + a lookup at the working op base + 1
    facts, e1, _ = a5_setup(fx, n)
    w = fx.w
    cur = w.state.basis()
    basis = {**cur, "generation": cur["generation"] + 1, "operation": cur["operation"] + 1,
             "decision_operation": cur["operation"] + 2}
    return [w.request(statement="m4 a5 working 1"), w.request(statement="m4 a5 working 2"),
            a5_lookup(facts, e1.entry, basis)]


def qa_basstale(fx: Fx, n: int) -> Cmds:  # one batch: admit e_2, then e_1 at the committed head → stale_basis
    facts, e1, _ = a5_setup(fx, n)
    cur = fx.w.state.basis()
    return [facts.admit(facts.draft("e2")),
            a5_lookup(facts, e1.entry, {**cur, "decision_operation": cur["operation"] + 1})]


def qa_basold(fx: Fx, n: int) -> Cmds:  # an OLDER committed group's interior op (catalog at it = 1) → stale_basis
    facts, e1, mark = a5_setup(fx, 4, n)
    return [a5_lookup(facts, e1.entry, {**mark, "operation": mark["operation"] - 1,
                                        "decision_operation": fx.w.state.operation})]


def f3a(fx: Fx, n: int) -> Cmds:
    facts, drafts, r0 = f3_setup(fx, n)
    issue = importlib.import_module("TestsU4.issue_fixture")
    last = facts.draft(f"e{n + 1}")
    receipt = issue.delivery(fx.w, r0, last.entry, facts.profile_ref, at_ms=n)
    return [facts.admit(last), {"type": "issue-reference", "caller_id": fx.w.actor()["caller_id"], "receipt": receipt}]


def f3b(fx: Fx, n: int) -> Cmds:
    f3_setup(fx, n)
    founder = fx.w.actor()["caller_id"]
    return [{"type": "provision", "caller_id": founder, "record": challenge(fx, n)},
            {"type": "provision", "caller_id": founder, "record": challenge(fx, 0)}]


def f3c(fx: Fx, n: int) -> Cmds:
    facts, drafts, _ = f3_setup(fx, n)
    hit = facts.lookup(drafts[0].entry)
    check = facts.check_answer(drafts[0].entry)
    check["basis"] = {**check["basis"], "decision_operation": check["basis"]["decision_operation"] + 1}
    return [hit, check]


EXT, CR, AI = P + "extend", P + "coalescingRow", P + "allocatedIds"
IO, LR = P + "idempotentOrigin", P + "latestRow"
UR, LA, AC, RS, AE, US = (P + "updateRow", P + "latestAttempt", P + "attemptCount", P + "rowShapeDecidable",
                          P + "attemptEvolutionDecidable", P + "updateStructureDecidable")
F4_ROLES = {"writer": UR, "reader": [LA, AC, RS, AE], "alloc": [US]}
E2: tuple[int, int, int] = (2, 0, 0)
F4_MIN = {UR: E2, LA: E2, AC: E2, RS: E2, AE: E2, US: E2}
RV, BC = Q + "Seal_0__Fvapi_Store_refreshViews", Q + "Seal_0__Fvapi_Store_buildCheckpoint"
CC, CB, DE = P + "committedChallengeDecidable", P + "callerBindingsDecidable", P + "deliveryEventsExact"
CF, DM = Q + "Apply_0__Fvapi_Store_conflicts", "lp_fvapi_List_elem___at___00Fvapi_Store_meaning_spec__8"
AREV, SCAN = P + "attemptsRevisionIdx", P + "Hist_findScan___at___00Fvapi_Store_attemptsRevisionIdx_spec__1"
# SCAN's per-element head loads (driver 45b270a2 disassembly): +0x4e = the `findScan` pass, +0xbe = the `oldest` pass
# after the first match, +0xfc / +0x14a = the same two passes when the position is a big Nat (one runs per element).
SCAN_PINS = {SCAN + "+0x4e": "mov 0x8(%rsi),%r14", SCAN + "+0xbe": "mov 0x8(%rsi),%r15",
             SCAN + "+0xfc": "mov 0x8(%rsi),%r14", SCAN + "+0x14a": "mov 0x8(%rsi),%r12"}
# SW-A3 post-fix roles (A3 lookups + their closure twins; observe/extend = the per-command overlay steps) and the old
# scans as full-match regexes (spec suffixes drift across builds; full match keeps latestRow ≠ latestRowA3).
A3_OPEN, A3_OPEN_B, A3_BIND = P + "openBindingA3", P + "openBindingA3___boxed", P + "bindingA3"
A3_LATEST, A3_LATEST_B = P + "latestRowA3", P + "latestRowA3___boxed"
A3_COAL, A3_COAL_B = P + "coalescingRowA3", P + "coalescingRowA3___boxed"
A3_FIRST, A3_FIRST_B = P + "PositionIndex_first_x3f", P + "PositionIndex_first_x3f___boxed"
A3_OBS, A3_EXT, KD = P + "A3Overlay_observe", P + "A3Overlay_extend", P + "Keys_decEqFast"
OLD_LATEST = (P + r"latestRow(___boxed)?",)
# SW-A2: the frozen replay scan (both passes) + the frozen membership loops (both routes).
OLD_A2 = (P + r"idempotentOrigin(___boxed)?", P + r"Hist_findScan___at___00Fvapi_Store_idempotentOrigin_spec__\d+",
          P + r"Hist_oldest___at___00Fvapi_Store_Hist_findScan___at___00Fvapi_Store_idempotentOrigin_spec__\d+_spec__\d+",
          P + r"allocatedHas(___boxed)?")
A2_IDEM, A2_IDEM_B = P + "idempotentOriginA2", P + "idempotentOriginA2___boxed"
A2_ALLOC_B, A2_POINTS = P + "allocatedHasA2___boxed", P + "PointSidecars_allocated"
# A2 driver b3dd2ba3 nm: `A3Overlay_observe` + `allocatedHasA2` exist boxed alone (their unboxed bodies inlined).
A2_OBS, A2_PEXT = P + "A3Overlay_observe___boxed", P + "PointSidecars_extend"
# Minima (route exploration a2c/explore-1.log at h = 8): ≥ 1 per phase where entered. A key-free or claim batch draws
# in F + R alone; a replay hit draws nothing, so the whole batch runs in E (the eager pre-draw pass).
A2_READ = [A2_IDEM, A2_IDEM_B, A2_ALLOC_B, A2_POINTS, A2_OBS, P + "A3Overlay_extend", P + "StateDelta_of", A2_PEXT]
OLD_OBP = (P + r"rowIsCurrent(___boxed)?", P + r"openBindingPreservedDecidable___lam__\d+(___boxed)?")
OLD_COAL = (P + r"coalescingRow(___boxed)?", P + r"Hist_findScan___at___00Fvapi_Store_coalescingRow_spec__\d+",
            P + r"Hist_oldest___at___00Fvapi_Store_Hist_findScan___at___00Fvapi_Store_coalescingRow_spec__\d+_spec__\d+",
            P + r"rowIsCurrentScan(___boxed)?")
OLD_AREV = (P + r"attemptsRevisionIdx(___boxed)?", P + r"Hist_findScan___at___00Fvapi_Store_attemptsRevisionIdx_spec__\d+")
# The batch-base NEW-authority walk (`introducedGenerationIdx`'s `lastPrefix`, driver ad2aba4a disassembly): +0x7e =
# the per-element head load (one per visited event; the loop's `List.elem` call is shared with other callers).
LP = P + "lastPrefix___at___00Fvapi_Store_introducedGenerationIdx_spec__1"
LP_PINS = {LP + "+0x7e": "mov 0x8(%r14),%rbp"}
# SW-A2 red-check pins (driver ad2aba4a disassembly): the replay scan's two passes + allocatedHas's inlined loops.
# The oracle's `allocatedHas` field is a closure over `allocatedHas___boxed`, which inlines the body (its own loop
# addresses: AHB); the standalone `allocatedHas` loops (AH) run on the frozen `allocateCommand` route alone.
IDEM = P + "Hist_findScan___at___00Fvapi_Store_idempotentOrigin_spec__0"
IDEM_OLD = P + "Hist_oldest___at___00Fvapi_Store_Hist_findScan___at___00Fvapi_Store_idempotentOrigin_spec__0_spec__0"
AH, AHB = P + "allocatedHas", P + "allocatedHas___boxed"
A2_PINS = {IDEM + "+0x4e": "mov 0x8(%rdi),%rbp", IDEM_OLD + "+0x4e": "mov 0x8(%r14),%rbp",
           AH + "+0x4a": "mov 0x8(%r15),%rax", AH + "+0xaa": "mov 0x8(%r14),%rax",
           AHB + "+0x5a": "mov 0x8(%r13),%rax", AHB + "+0xca": "mov 0x8(%r12),%rax"}
# SW-A4 red-check pins (driver b3dd2ba3 disassembly): `overflowChecks`' boxed lambdas 6–10 = the frozen check's inlined
# `any` loops over `next.revisions` (per-revision head load: lambdas 6/7/8 +0x3a, 9 +0x5a, 10 +0x3e), lambda 10's nested
# loop over each revision's attempts (+0x7a, per attempt), `attemptCount`'s fold (+0x3a, per attempt; lambda 9 calls it
# per revision, the construction checks too ⇒ recorded, no minimum). `overflowingFast` = the oracle field's body.
OVC = Q + "Apply_0__Fvapi_Store_overflowChecks___lam__"
OVF, ATTC = Q + "Apply_0__Fvapi_Store_overflowingFast", P + "attemptCount"
A4_PINS = {OVC + "6___boxed+0x3a": "mov 0x8(%rbx),%rax", OVC + "7___boxed+0x3a": "mov 0x8(%rbx),%rax",
           OVC + "8___boxed+0x3a": "mov 0x8(%rbx),%rax", OVC + "9___boxed+0x5a": "mov 0x8(%r12),%rax",
           OVC + "10___boxed+0x3e": "mov 0x8(%rbx),%rax", OVC + "10___boxed+0x7a": "mov 0x8(%r15),%rax",
           ATTC + "+0x3a": "mov 0x8(%r14),%rcx"}
OVF_OUT, OVF_IN = OVC + "6___boxed+0x3a", OVC + "10___boxed+0x7a"
QA_OVF_N, QA_OVF_H = 40, 8  # SW-A4: the a axis's fixed OLD revision count (≥ a + 1 at a = 32); the b axis's padding
# SW-A4 post-fix roles (driver b9ebbd02 nm + OverflowNew.c): the twin's shipped body, its shared counted walk and the
# five predicate closures, each entered once per walked element (0 = row revision, 1 = count, 2 = the attempts' cached
# size, 3 = attempt number, 4 = attempt version) ⇒ their entry counts = the walks' lengths. `appendedAny` +
# `appendedCount` stay out: the compiler inlines + the linker drops them on a plant's build (a4c-plants-1.log).
OVN_FAST, ANYF = Q + "OverflowNew_0__Fvapi_Store_overflowingNewFast", P + "anyFirst___redArg"
A4_LAMS = [P + f"overflowingNew___lam__{i}___boxed" for i in range(5)]
A4_READ = [OVN_FAST, ANYF] + A4_LAMS
# The frozen check's route (forbidden on the measured route; still compiled for startup replay).
OLD_A4 = (Q + r"Apply_0__Fvapi_Store_overflowChecks___lam__(6|7|8|9|10)___boxed",
          Q + r"Apply_0__Fvapi_Store_overflowingFast",
          r"lp_fvapi_List_find_x3f___at___00__private_Fvapi_Store_Apply_0__Fvapi_Store_overflowingFast_spec__\d+")
# SW-A7 red-check roles (driver b9ebbd02: nm + the full call/jmp census): the attempt-append decision
# (`attemptAppendDecidable___boxed` → `attemptEvolutionDecidable`, latestAttempt's find loop (+0x7e, per element
# walked) + the none-arm attemptCount fold (+0x1ee, per attempt) inlined), the successor's Row.Shape decision
# (`rowShapeDecidable` → the generic Hist ∀ instance applying `attemptShapeDecidable___boxed` per attempt (its sole
# user) + `eventsChain` (+0x3e, per event)), the NEW-row serializer `rowValue` → `attemptCount` (+0x3a, per attempt;
# the build's prepareRecordsBy + the checker's meaningBy both reach it).
AAD, ASD, EVC = P + "attemptAppendDecidable___boxed", P + "attemptShapeDecidable___boxed", P + "eventsChain"
RVAL, SFAST = P + "rowValue", P + "Attempt_shapeFast"
A7_PINS = {AE + "+0x7e": "mov 0x8(%r15),%r14", AE + "+0x1ee": "mov 0x8(%r15),%rax",
           EVC + "+0x3e": "mov 0x8(%rsi),%rax", ATTC + "+0x3a": "mov 0x8(%r14),%rcx"}
A7_READ = [AAD, AE, RS, ASD, EVC, RVAL, AC, SFAST]
A7_MIN = {UR: (1, 0, 0), AAD: (1, 0, 0), RS: (1, 0, 0), ASD: (1, 0, 0), EVC + "+0x3e": (1, 0, 0)}
# SW-A7 post-fix roles (driver 08a57500: nm + call sites): the decision twins (attemptAppendA7, updateShapeA7 via
# their `___boxed` oracle closures), the build twin's row loop → rowValueWith with AttemptFacts.countAfter, the facts
# writer AttemptFacts.push (+ its fold over the appended attempts); the checker's frozen meaning path rowValue →
# attemptCount = R15 (left in place by the row): recorded flat here, measured by QA-attR-*. OLD_A7 = the frozen
# decision chain + the newest-by-number find (raw/startup/read keep them compiled; a measured update enters none).
AA7, US7, AS7 = P + "attemptAppendA7", P + "updateShapeA7", P + "admitShapeA7"
RVW, CNT, PUSH = P + "rowValueWith", P + "AttemptFacts_countAfter", P + "AttemptFacts_push"
PUSHF = "lp_fvapi_List_foldl___at___00Fvapi_Store_AttemptFacts_push_spec__0"
A7_FIX_READ = [AA7, AA7 + "___boxed", US7, US7 + "___boxed", RVW, CNT, PUSH, PUSHF, SFAST, RVAL, AC]
A7_FIX_MIN = {UR: (1, 0, 0), AA7: (1, 0, 0), US7: (1, 0, 0), RVW: (1, 0, 0)}
# SW-A7 facts-loop HIT points (driver 08a57500 disassembly, a7/a7e2-explore-1.log): the facts writer's fold over the
# appended attempts (AttemptFacts.push's foldl spec; callers = push + startup's startStep) and the build count's
# fold (`List.foldl` at attemptCount spec 0; its sole caller = AttemptFacts.countAfter), one hit per element
# folded ⇒ hits = the NEW multiplicity; a fold over the whole history (the cursor plant) grows with a.
A7_FACT_PINS = {PUSHF + "+0x6c": "mov 0x8(%rdi),%r12",
                "lp_fvapi_List_foldl___at___00Fvapi_Store_attemptCount_spec__0+0x3a": "mov 0x8(%rsi),%rax"}
OLD_A7 = (AAD, AE, RS, ASD, EVC, LA)
# SW-A6: the twin chain (constructionValidA6K → logicalMeaningStep → meaningStep) + the frozen meaning chain it replaces
# (pre-A6 the shipped checker enters logicalMeaningBy → meaningBy → meaning; on an A6 driver none has a runtime caller
# but the unchecked `logicalMeaning` → `meaning`).
A6_READ = [P + "constructionValidA6K", P + "logicalMeaningStep", P + "meaningStep"]
OLD_A6 = (P + "logicalMeaningBy", P + "meaningBy", P + "constructionValidStepK", P + "meaning")
A6K, LMS, MS = A6_READ
# SW-A6's R15 measure (round 3; identical text on 08a57500 + d06d0ce9): the row arm's items check = the attempts
# map foldl (callers: the row arm + the raw meaning) + relatedLists' loop top (callers: the row arm + crossRecord/
# crossRecordBy) = a + 1 each per attempt-bearing update; the meaning-side attemptCount fold (QA-attR-*) left the
# checker.
R15_PINS = {"lp_fvapi_List_foldl___at___00Fvapi_Store_meaning_spec__2+0x5e": "mov 0x8(%rcx),%rdx",
            P + "relatedLists+0x7f": "mov 0x8(%rdi),%r12"}
HIB, REL = P + "historyItemsBy", P + "relatedLists"
# SW-A6 twin pins (lane 72ac577f / driver d06d0ce9 disassembly; the probe's MP_TWIN): the twin calls the frozen
# `meaning`'s own specialized loops for audit, origin, answer, entry (the specializer reused them: equal lambdas) ⇒ a
# shared pin; the admission, delivery + descriptor loops it calls out of line (the frozen `meaning` keeps its inlined
# copies) and its own row loop `meaningStep_spec__0` ⇒ a distinct pin.
A6_SPEC = "lp_fvapi_List_any___at___00Fvapi_Store_meaning_spec__"
A6_PINS = {
    "audit": (A6_SPEC + "4+0x7e", "mov 0x8(%rdi),%r13"),
    "origin": (A6_SPEC + "1+0x5e", "mov 0x8(%r13),%rbp"),
    "answer": (A6_SPEC + "5+0x5e", "mov 0x8(%r13),%rbp"),
    "entry": (A6_SPEC + "0+0x4e", "mov 0x8(%r15),%rax"),
    "row": ("lp_fvapi_List_any___at___00Fvapi_Store_meaningStep_spec__0+0xde", "mov 0x8(%rbx),%rbp"),
    "admission": (A6_SPEC + "6+0x3a", "mov 0x8(%rbx),%rax"),
    "delivery": (A6_SPEC + "7+0x4a", "mov 0x8(%rbx),%rcx"),
    "descriptor": ("lp_fvapi_List_elem___at___00Fvapi_Store_meaning_spec__8+0x1a", "mov 0x8(%rbx),%rsi"),
}
# SW-A1 red roles + HIT pins (driver d06d0ce9 disassembly): entryAt = findScan + its inlined `oldest` (two loops, one
# head load per element each), latestEntryRevision's inlined foldl (the oracle's field closure runs the `___boxed`
# wrapper, which inlines its own copy: the CAS route's pin; the unboxed copy's callers are off the measured routes),
# C07's `any`, P17's `any` (inlined into crossRecord's `.deliveryReceipt` arm) and the `.issue` receipt-duplicate
# `any` (the oracle's lambda = Apply's frozen `conflicts` lambda: one shared specialization).
ENT_SCAN, LER = P + "Hist_findScan___at___00Fvapi_Store_entryAt_spec__0", P + "latestEntryRevision"
IER_SCAN = "lp_fvapi_List_any___at___00Fvapi_Store_issueEntryRetainedFast_spec__0"
DB_SCAN = "lp_fvapi_List_any___at___00Fvapi_Store_deliveryBinding_spec__0"
DD_SCAN = "lp_fvapi_List_any___at___00__private_Fvapi_Store_Apply_0__Fvapi_Store_conflicts_spec__0"
A1_PINS = {ENT_SCAN + "+0x4e": "mov 0x8(%rbx),%r13", ENT_SCAN + "+0xda": "mov 0x8(%rbx),%r13",
           LER + "+0x4a": "mov 0x8(%r12),%rax", LER + "___boxed+0x4a": "mov 0x8(%r13),%rax",
           IER_SCAN + "+0x4e": "mov 0x8(%rdi),%r15",
           DB_SCAN + "+0x5e": "mov 0x8(%rdx),%rdi", DD_SCAN + "+0x1a": "mov 0x8(%rbx),%rax"}
A1_READ = [ENT_SCAN, LER, LER + "___boxed", P + "issueEntryRetainedFast", IER_SCAN, DB_SCAN, DD_SCAN, P + "missingBy",
           P + "conflictsBy", P + "callerBindingsByDecidable", P + "crossRecord"]
# Red minima (exploration X1 + round 2 on d06d0ce9): guards run in phase E on every cell (a lookup's / check's guards
# before its answer-id draw too); a lookup's / check's checker runs in F + R, an admit's / issue's in E.
A1E, A1F = (1, 0, 0), (0, 1, 1)
A1_HIT = {ENT_SCAN: A1E, ENT_SCAN + "+0x4e": A1E, DB_SCAN: A1F, DB_SCAN + "+0x5e": A1F}
A1_CAS = {ENT_SCAN: A1E, ENT_SCAN + "+0x4e": A1E, LER + "___boxed": A1E, LER + "___boxed+0x4a": A1E}
A1_MIN = {"QA-enthit": A1_HIT, "QA-entchk": A1_HIT, "QA-entchkc": A1_HIT,
          "QA-enthitn": {**A1_HIT, ENT_SCAN + "+0xda": A1E},
          "QA-entmiss": {ENT_SCAN: A1E, ENT_SCAN + "+0x4e": A1E},
          "QA-entadm": A1_CAS, "QA-entadmn": A1_CAS, "QA-entdup": A1_CAS,
          "QA-issold": {IER_SCAN: A1E, IER_SCAN + "+0x4e": A1E, DB_SCAN: A1E, DB_SCAN + "+0x5e": A1E, DD_SCAN: A1E},
          "QA-issmiss": {IER_SCAN: A1E, IER_SCAN + "+0x4e": A1E},
          "QA-rcptnew": {DD_SCAN: A1E, DD_SCAN + "+0x1a": A1E, IER_SCAN: A1E, DB_SCAN: A1E},
          "QA-rcptdup": {DD_SCAN: A1E, DD_SCAN + "+0x1a": A1E, IER_SCAN: A1E},
          "QA-p17terms": {IER_SCAN: A1E, IER_SCAN + "+0x4e": A1E, DB_SCAN: A1E, DB_SCAN + "+0x5e": A1E}}
A1_CELLS = (("QA-enthit", qa_enthit, ["answer"]), ("QA-enthitn", qa_enthitn, ["answer"]),
            ("QA-entchk", qa_entchk, ["answer"]), ("QA-entchkc", qa_entchkc, ["answer"]),
            ("QA-entmiss", qa_entmiss, ["error:missing_entry"]), ("QA-entadm", qa_entadm, ["admitted"]),
            ("QA-entadmn", qa_entadmn, ["admitted"]), ("QA-entdup", qa_entdup, ["error:duplicate"]),
            ("QA-issold", qa_issold, ["issued"]), ("QA-issmiss", qa_issmiss, ["error:caller_reference"]),
            ("QA-rcptnew", qa_rcptnew, ["issued"]), ("QA-rcptdup", qa_rcptdup, ["error:duplicate"]),
            ("QA-p17terms", qa_p17terms, ["error:caller_reference"]))
# SW-A1 post-fix cells (countsweep): the A1 twins (point lookups: the entry map, the receipt set, K2's `.entryHeads`)
# reached, the frozen scans forbidden (full-match; tested on the A1 driver's nm: every frozen symbol, no twin), the
# maintenance folds pinned at their per-element loads (NEW-only: the entry map + receipt set extensions in
# PointSidecars.extend, the overlay's `.entryHeads` edits in A3Overlay.extend).
OLD_A1 = (ENT_SCAN, P + "entryAt(___boxed)?", LER + "(___boxed)?", P + "issueEntryRetainedFast", IER_SCAN, DB_SCAN,
          DD_SCAN)
A1_TWINS = [P + "entryAtA1", P + "latestEntryRevisionA1", P + "deliveryDuplicateA1___boxed", P + "issueEntryRetainedA1",
            P + "deliveryBindingA1", P + "crossRecordA1", P + "recordCrossValidA1", P + "constructionValidA1K",
            P + "IndexChunks_applyEntry"]
A1_FIX_READ = A1_TWINS + [P + "missingBy", P + "conflictsBy", P + "callerBindingsByDecidable"]
PSX = "lp_fvapi_List_foldl___at___00Fvapi_Store_PointSidecars_extend_spec__"
A1_FOLD_PINS = {PSX + "8+0x4e": "mov 0x8(%rdi),%r14", PSX + "9+0x5e": "mov 0x8(%rbx),%rax",
                "lp_fvapi_List_foldl___at___00Fvapi_Store_A3Overlay_extend_spec__2+0x5e": "mov 0x8(%rdi),%r14"}


# SW-A5 red roles + HIT pins (driver 4ca56f8e disassembly): the guard chain basisInvalidDecidable →
# basisValidAtDecidable → basisDenotesDecidable (keepPrefix = List.drop + the catalog fold; the arms'
# generationBoundary = the boundary loop; prefixGeneration = List.drop + head?); the a3Oracle's inherited frozen
# field = StateOracle.frozen's lambda 4. DROP = List.drop's per-cell load, shared with every other List.drop caller in
# the window.
CAT = "lp_fvapi_List_foldl___at___00Fvapi_Store_catalogAtPrefix_spec__1"
BND = P + "Hist_boundaryLoop___at___00Fvapi_Store_generationBoundary_spec__0"
DROP = "l_List_drop___redArg"
A5_PINS = {CAT + "+0x4e": "mov 0x8(%rbx),%rcx", CAT + "+0x9e": "mov 0x8(%r13),%rcx",
           BND + "+0x4e": "mov 0x8(%rcx),%rdx", DROP + "+0x4a": "mov 0x10(%rax),%rax"}
A5_READ = [P + "basisInvalidDecidable", P + "basisValidAtDecidable", P + "basisDenotesDecidable",
           P + "generationBoundary", P + "prefixGeneration", CAT, BND, DROP, P + "StateOracle_frozen___lam__4___boxed"]
A5_CELLS = (("QA-bascur", qa_bascur, ["answer"]), ("QA-baschk", qa_baschk, ["answer"]),
            ("QA-bassem", qa_bassem, ["recorded_failure"]), ("QA-bashisd", qa_bashisd, ["answer"]),
            ("QA-bashiso", qa_bashiso, ["answer"]), ("QA-basmid", qa_basmid, ["error:stale_basis"]),
            ("QA-baswork", qa_baswork, ["created", "created", "answer"]),
            ("QA-basstale", qa_basstale, ["admitted", "error:stale_basis"]),
            ("QA-basold", qa_basold, ["error:stale_basis"]))
# The guard runs where its command is evaluated, once per run: phase E (the decision) when no id draw precedes it in
# the batch; after an id draw, in F + R (the forecast + the resumed run: QA-baswork's lookup follows two requests).
A5_E, A5_FR = (1, 0, 0), (0, 1, 1)
A5_ROLES = (P + "basisInvalidDecidable", P + "basisDenotesDecidable", CAT, BND)
A5_MIN = {name: {role: A5_FR if name == "QA-baswork" else A5_E for role in A5_ROLES} for name, _, _ in A5_CELLS}


def a5_red(name: str, x: int) -> dict[str, tuple[int | None, ...]]:
    """SW-A5 red record on 4ca56f8e: the guard's per-element loads at X. Setup = 2 provision events + e_1's admit + X
    neutral requests (3 roots each) ⇒ H = X + 3 committed events, 3X + 5 roots. CAT = the catalog fold over the basis
    prefix (+ its roots), BND = the boundary loop over the queried state's whole list, DROP = the prefix seeks
    (keepPrefix + prefixGeneration skip the newer events) + the batch's other E-phase drops (QA-bassem's failure 2,
    QA-basstale's admit 2); DROP's F + R = other List.drop callers (seal, views, tickets), varying with X ⇒ ungraded,
    except QA-basmid's (a refused batch: no F or R run, exact 0)."""
    h = x + 3
    rows: dict[str, tuple[tuple[int | None, ...], ...]] = {
        "QA-bascur": ((h, 0, 0), (3 * x + 5, 0, 0), (h, 0, 0), (0, None, None)),
        "QA-baschk": ((h, 0, 0), (3 * x + 5, 0, 0), (h, 0, 0), (0, None, None)),
        "QA-bassem": ((h, 0, 0), (3 * x + 5, 0, 0), (h, 0, 0), (2, None, None)),
        "QA-bashisd": ((3, 0, 0), (5, 0, 0), (h, 0, 0), (2 * x, None, None)),
        "QA-bashiso": ((h, 0, 0), (3 * x + 5, 0, 0), (h + 4, 0, 0), (8, None, None)),
        "QA-basmid": ((h - 1, 0, 0), (3 * x + 2, 0, 0), (h, 0, 0), (1, 0, 0)),
        "QA-baswork": ((0, h + 1, h + 1), (0, 3 * x + 8, 3 * x + 8), (0, h + 2, h + 2), (0, None, None)),
        "QA-basstale": ((h, 0, 0), (3 * x + 5, 0, 0), (h + 1, 0, 0), (4, None, None)),
        # an older group's interior op (op 6 of group 3 = ops 4–7; X more events after it ⇒ H = X + 7): the fold over
        # 6 events (14 roots), the boundary loop over all H, the catalog's keepPrefix drop of H − 6 (refused: no F, R).
        "QA-basold": ((6, 0, 0), (14, 0, 0), (x + 7, 0, 0), (x + 1, 0, 0))}
    cat, roots, bnd, drop = rows[name]
    # Entry counts that name the step each cell reaches: prefixGeneration (committed/working arm completed; QA-bassem's
    # second = its current-op generation conjunct; QA-basmid fails at the boundary equality first: 0) + the boundary.
    late = name == "QA-baswork"
    pg = {"QA-bassem": (2, 0, 0), "QA-basmid": (0, 0, 0), "QA-basold": (0, 0, 0)}.get(name, A5_FR if late else A5_E)
    return {CAT + "+0x4e": cat, CAT + "+0x9e": roots, BND + "+0x4e": bnd, DROP + "+0x4a": drop,
            P + "prefixGeneration": pg, P + "generationBoundary": A5_FR if late else A5_E}


def a5_red_at(name: str) -> Callable[[int], dict[str, tuple[int | None, ...]]]:
    return lambda x: a5_red(name, x)


# SW-A5 post-fix cells (countsweep; A5c): the twin reached (basisInvalidA5 → basisLiveA5 → committedAt |
# headGenerationA5), the frozen guard forbidden (its chain, the fold, the boundary loop, the prefix seek's entry,
# a3Oracle's frozen field closure), the index maintenance pinned at its per-event loads (the seal's extend fold,
# the overlay's observe fold over each accepted step's NEW events).
OLD_A5 = (P + "basisInvalidDecidable", P + "basisValidAtDecidable", P + "basisDenotesDecidable", P + "generationBoundary",
          P + "prefixGeneration", CAT, BND, P + "StateOracle_frozen___lam__4___boxed")
A5_TWINS = [P + "basisInvalidA5", P + "basisInvalidA5___boxed", P + "basisLiveA5", P + "BasisIndex_committedAt",
            P + "headGenerationA5", P + "BasisIndex_observe", P + "BasisIndex_step"]
A5_EXT = "lp_fvapi_List_foldl___at___00Fvapi_Store_BasisIndex_extend_spec__0"
A5_FOLD_PINS = {A5_EXT + "+0x4e": "mov 0x8(%rdi),%r14", P + "BasisIndex_observe+0xca": "mov 0x8(%rsi),%rcx"}
# A5c FROZEN (explorations a5c-explore-1 on ae34a130, flat X = 8 → 32): minima = the twin's per-phase entries (the
# guard in E; after an id draw the batch's later commands in F + R: QA-baswork); levels = the two maintenance pins
# exactly: the seal's insert fold = one step per NEW authority event (in F + R after a lookup's / check's answer-id
# draw, else E), the overlay's observe fold = 2 per accepted step's NEW event (the tentative observe + the loop's);
# a refusal at the guard folds nothing.
A5T, A5L, A5C, A5H = (P + s for s in ("basisInvalidA5", "basisLiveA5", "BasisIndex_committedAt", "headGenerationA5"))
A5_LOOK = {A5T: A5_E, A5L: A5_E, A5C: A5_E}
A5_FIX_MIN = {"QA-bascur": A5_LOOK, "QA-baschk": A5_LOOK, "QA-bashisd": A5_LOOK, "QA-bashiso": A5_LOOK,
              "QA-basmid": A5_LOOK, "QA-basold": A5_LOOK, "QA-bassem": {**A5_LOOK, A5H: A5_E},
              "QA-baswork": {A5T: (1, 2, 2), A5L: A5_FR}, "QA-basstale": {A5T: (2, 0, 0)}}
EXT5, OBS5 = A5_FOLD_PINS


def a5_lv(ext: tuple[int, int, int], obs: tuple[int, int, int]) -> dict[str, tuple[int | None, ...]]:
    return {EXT5: ext, OBS5: obs}


A5_FIX_LEVELS: dict[str, dict[str, tuple[int | None, ...]]] = {
    "QA-bascur": a5_lv((0, 1, 1), (0, 2, 2)), "QA-baschk": a5_lv((0, 1, 1), (0, 2, 2)),
    "QA-bashisd": a5_lv((0, 1, 1), (0, 2, 2)), "QA-bashiso": a5_lv((0, 1, 1), (0, 2, 2)),
    "QA-basmid": a5_lv((0, 0, 0), (0, 0, 0)), "QA-basold": a5_lv((0, 0, 0), (0, 0, 0)),
    "QA-bassem": a5_lv((1, 0, 0), (2, 0, 0)), "QA-baswork": a5_lv((0, 3, 3), (0, 6, 6)),
    "QA-basstale": a5_lv((1, 0, 0), (2, 0, 0))}


def a5_fixed(name: str) -> Callable[[int], dict[str, tuple[int | None, ...]]]:
    return lambda _x: A5_FIX_LEVELS[name]


# SW-A8 red roles + HIT pins (driver ae34a130 disassembly; Hist scans walk `newest` first): C06's qualifier
# `committedChallengeFast` = the descriptor loop (CHF1 +0x24 = its first element, CHF11 +0x6e = each later one) ×,
# per kind + sha256 + bytes match, the authority loop (CHF0 +0x4e per event) × per provision event at generation ≤ G
# its roots (CHF0 +0xae); C09's no-op test = List.elem over the descriptors (MEM +0x1a, the AnyRecordRef
# specialization first made in `meaning`). a3Oracle's inherited frozen fields = StateOracle.frozen's lambdas 2 + 5.
CHF0 = "lp_fvapi_List_any___at___00Fvapi_Store_committedChallengeFast_spec__0"
CHF1 = "lp_fvapi_List_any___at___00Fvapi_Store_committedChallengeFast_spec__1"
CHF11 = "lp_fvapi_List_any___at___00List_any___at___00Fvapi_Store_committedChallengeFast_spec__1_spec__1"
MEM = "lp_fvapi_List_elem___at___00Fvapi_Store_meaning_spec__8"
A8_PINS = {CHF1 + "+0x24": "mov 0x8(%rcx),%r13", CHF11 + "+0x6e": "mov 0x8(%rbx),%rbp",
           CHF0 + "+0x4e": "mov 0x8(%rbx),%rax", CHF0 + "+0xae": "mov 0x8(%rbp),%rax",
           MEM + "+0x1a": "mov 0x8(%rbx),%rsi"}
A8_C06, A8_C09 = P + "StateOracle_frozen___lam__2___boxed", P + "StateOracle_frozen___lam__5___boxed"
A8_READ = [P + "committedChallengeFast", CHF0, CHF1, CHF11, MEM, A8_C06, A8_C09]


def a8_setup(fx: Fx, d: int, h: int) -> Any:
    """SW-A8 axes: provision (profile P, then facts' challenge C); D fresh challenges provisioned after C; then H
    catalog-neutral requests (batches of STEP). Returns facts."""
    if not 0 <= d <= 256 or not 0 <= h <= 256:
        raise SystemExit("m4-probe: a8 counts must be in 0..256")
    cand = importlib.import_module("TestsU4.candidates")
    w = fx.w
    facts = cand.Candidates(w)
    facts.provision()
    founder = w.actor()["caller_id"]
    for lo in range(0, d, STEP):
        fx.digest.update(hp.canon(w.batch([{"type": "provision", "caller_id": founder, "record": challenge(fx, k)}
                                           for k in range(lo, min(d, lo + STEP))])))
    a5_neutral(fx, h, "a8")
    fx.created += 1
    print(f"m4 a8 d={d} h={h} descriptors={d + 2} authority={w.state.operation}", flush=True)
    return facts


def a8_other(fx: Fx, tag: str) -> Any:
    """A Candidates over another challenge source: its challenge is staged, never provisioned (the same profile)."""
    other = importlib.import_module("TestsU4.candidates").Candidates(fx.w)
    other.source = f"m4 a8 other challenge {tag}\n".encode()
    return other


def a8_provision(fx: Fx, record: dict[str, Any]) -> dict[str, Any]:
    return {"type": "provision", "caller_id": fx.w.actor()["caller_id"], "record": record}


def qa_chalm(fx: Fx, n: int) -> Cmds:  # C06 miss: a staged-only challenge; X descriptors newer than facts' own
    facts = a8_setup(fx, n, 0)
    return [facts.admit(a8_other(fx, "m").draft("e1m"))]


def qa_chalh(fx: Fx, n: int) -> Cmds:  # C06 hit; X neutral events after the queried provision (the authority loop)
    facts = a8_setup(fx, 0, n)
    return [facts.admit(facts.draft("e1h"))]


def qa_chald(fx: Fx, n: int) -> Cmds:  # C06 hit; X descriptors provisioned after the queried one (both loops: coupled)
    facts = a8_setup(fx, n, 0)
    return [facts.admit(facts.draft("e1d"))]


def qa_chalnew(fx: Fx, n: int) -> Cmds:  # one batch: C09 of a fresh challenge, then C06 naming it → caller_reference
    facts = a8_setup(fx, 0, n)
    other = a8_other(fx, "n")
    draft = other.draft("e1n")
    assert other.challenge_ref is not None
    return [a8_provision(fx, other.challenge_ref), facts.admit(draft)]


def qa_provd(fx: Fx, n: int) -> Cmds:  # C09 repeat of the OLDEST descriptor (the profile) after X newer → no-op
    facts = a8_setup(fx, n, 0)
    return [a8_provision(fx, facts.profile_ref)]


def qa_provm(fx: Fx, n: int) -> Cmds:  # C09 of a new challenge after X descriptors → a new provision effect
    a8_setup(fx, n, 0)
    return [a8_provision(fx, challenge(fx, 10_000 + n))]


def qa_provh(fx: Fx, n: int) -> Cmds:  # C09 repeat of the profile at fixed D; X neutral events (membership flat)
    facts = a8_setup(fx, 0, n)
    return [a8_provision(fx, facts.profile_ref)]


A8_CELLS = (("QA-chalm", qa_chalm, ["error:caller_reference"]), ("QA-chalh", qa_chalh, ["admitted"]),
            ("QA-chald", qa_chald, ["admitted"]),
            ("QA-chalnew", qa_chalnew, ["provisioned", "error:caller_reference"]),
            ("QA-provd", qa_provd, ["provisioned"]), ("QA-provm", qa_provm, ["provisioned"]),
            ("QA-provh", qa_provh, ["provisioned"]))
A8_MIN = {name: ({A8_C09: A5_E, MEM: A5_E} if name.startswith("QA-prov") else
                 {A8_C06: A5_E, P + "committedChallengeFast": A5_E, CHF1: A5_E}) for name, _, _ in A8_CELLS}


def a8_red(name: str, x: int) -> dict[str, tuple[int | None, ...]]:
    """SW-A8 red record on ae34a130: each cell's exact per-phase increments at X; every measured batch runs in phase
    E alone (no id draw). Pins in A8_PINS order: the descriptor loop's first element + each later one, the authority
    loop's events + the roots of its provision events at a committed generation, the membership walk (shared with
    the SW-A6 twin's NEW-descriptor membership: + 1 on an accepted provision). Entries name the route each cell
    reaches: C06's field closure, C09's, the inner authority loop, the later-descriptor loop, the membership walk."""
    rows = {"QA-chalm": (1, x + 1, 0, 0, 0), "QA-chalh": (1, 0, x + 1, 1, 0), "QA-chald": (1, x, x + 1, x + 1, 0),
            "QA-chalnew": (1, 2, x + 3, 2, 3), "QA-provd": (0, 0, 0, 0, x + 2), "QA-provm": (0, 0, 0, 0, x + 3),
            "QA-provh": (0, 0, 0, 0, 2)}
    c06 = name.startswith("QA-chal")
    entries = {A8_C06: int(c06), A8_C09: int(not c06 or name == "QA-chalnew"),
               CHF0: int(name in ("QA-chalh", "QA-chald", "QA-chalnew")),
               CHF11: int(name in ("QA-chalm", "QA-chald", "QA-chalnew")),
               MEM: {"QA-provd": 1, "QA-provh": 1, "QA-provm": 2, "QA-chalnew": 2}.get(name, 0)}
    levels: dict[str, tuple[int | None, ...]] = {pin: (v, 0, 0)
                                                 for pin, v in zip(A8_PINS, rows[name], strict=True)}
    levels.update({role: (v, 0, 0) for role, v in entries.items()})
    return levels


def a8_red_at(name: str) -> Callable[[int], dict[str, tuple[int | None, ...]]]:
    return lambda x: a8_red(name, x)


# SW-A8 post-fix cells (countsweep; A8c): the twins reached (committedChallengeA8 = one committed index point;
# descriptorHasA8 = that index or the overlay's NEW key set), the frozen scans forbidden (committedChallengeFast + its
# three loops; any StateOracle.frozen field closure: a3Oracle overrides all 16 fields from SW-A8 on, so an A8 driver
# compiles none; the membership walk on the cells without an accepted provision), the NEW key set's maintenance pinned
# at its per-event + per-root loads (the overlay's observe folds: OBS8E over a step's NEW events, OBS8R over each
# event's roots; KeySet_note per root). The index point's map path (GenIndex keys = family, kind name, 64-hex digest,
# length) = a bounded probe, named, not a graded role.
OLD_A8 = (P + "committedChallengeFast", CHF0, CHF1, CHF11, P + r"StateOracle_frozen___lam__\d+___boxed")
A8T, A8H, A8N = (P + s for s in ("committedChallengeA8", "descriptorHasA8", "KeySet_note"))
OBS8E = "lp_fvapi_List_foldl___at___00Fvapi_Store_KeySet_observe_spec__1"
OBS8R = "lp_fvapi_List_foldl___at___00Fvapi_Store_KeySet_observe_spec__0"
A8_TWINS = [A8T, A8T + "___boxed", A8H, A8H + "___boxed", A8N, OBS8E, OBS8R]
A8_KEY_PINS = {OBS8E + "+0x4e": "mov 0x8(%rdi),%r14", OBS8R + "+0x4e": "mov 0x8(%rdi),%r14"}
A8_FIX_PINS = {**A8_KEY_PINS, MEM + "+0x1a": A8_PINS[MEM + "+0x1a"]}
# An accepted provision runs the SW-A6 twin's NEW-descriptor membership once (1 entry, 1 element): MEM = a graded
# role there, a forbidden scan on the other cells.
A8_PROV = ("QA-chalnew", "QA-provm")
A8_FIX_MIN = {name: ({A8H: A5_E} if name.startswith("QA-prov") else
                     {A8T: A5_E, A8H: A5_E} if name == "QA-chalnew" else {A8T: A5_E}) for name, _, _ in A8_CELLS}


def a8_fix_roles(name: str) -> dict[str, Any]:
    mem = name in A8_PROV
    return {"writer": EXT, "reader": A8_TWINS + ([MEM] if mem else []), "alloc": [],
            "iter": list(A8_KEY_PINS) + ([MEM + "+0x1a"] if mem else [])}


def a8_lv(name: str, note: int, events: int, roots: int) -> dict[str, tuple[int | None, ...]]:
    """A8c FROZEN levels (exact, phase E alone): the twins' entries (C06's on chal*, C09's on prov* + chalnew), the
    NEW key set's per-root note + the two fold pins (observe runs twice per accepted step: the tentative overlay +
    the loop's); on A8_PROV cells the membership walk's 1 entry + 1 element."""
    c06 = name.startswith("QA-chal")
    lv: dict[str, tuple[int | None, ...]] = {
        A8T: (int(c06), 0, 0), A8H: (int(not c06 or name == "QA-chalnew"), 0, 0), A8N: (note, 0, 0),
        OBS8E + "+0x4e": (events, 0, 0), OBS8R + "+0x4e": (roots, 0, 0)}
    if name in A8_PROV:
        lv.update({MEM: A5_E, MEM + "+0x1a": A5_E})
    return lv


A8_FIX_LEVELS = {"QA-chalm": a8_lv("QA-chalm", 0, 0, 0), "QA-chalh": a8_lv("QA-chalh", 6, 2, 6),
                 "QA-chald": a8_lv("QA-chald", 6, 2, 6), "QA-chalnew": a8_lv("QA-chalnew", 2, 2, 2),
                 "QA-provd": a8_lv("QA-provd", 0, 0, 0), "QA-provm": a8_lv("QA-provm", 2, 2, 2),
                 "QA-provh": a8_lv("QA-provh", 0, 0, 0)}


def a8_fixed(name: str) -> Callable[[int], dict[str, tuple[int | None, ...]]]:
    return lambda _x: A8_FIX_LEVELS[name]


def a1_red(name: str, x: int) -> dict[str, tuple[int, ...]]:
    """SW-A1 red record on d06d0ce9 (`.claude/rules/tierb-m4.md` SW-A1 red shapes): each cell's exact per-phase HIT
    increments on the 7 A1 pins at X; a pin its row leaves out = (0, 0, 0)."""
    hit = {ENT_SCAN + "+0x4e": (3 * x, 0, 0), DB_SCAN + "+0x5e": (0, 2 * x, 2 * x)}
    cas = {ENT_SCAN + "+0x4e": (x, 0, 0), LER + "___boxed+0x4a": (x, 0, 0)}
    rows = {"QA-enthit": hit, "QA-entchk": hit, "QA-entchkc": hit,
            "QA-enthitn": {ENT_SCAN + "+0x4e": (3, 0, 0), ENT_SCAN + "+0xda": (3 * (x - 1), 0, 0),
                           DB_SCAN + "+0x5e": (0, 2, 2)},
            "QA-entmiss": {ENT_SCAN + "+0x4e": (3 * x, 0, 0)}, "QA-entadm": cas, "QA-entadmn": cas, "QA-entdup": cas,
            "QA-issold": {IER_SCAN + "+0x4e": (x, 0, 0), DB_SCAN + "+0x5e": (2 * x, 0, 0)},
            "QA-issmiss": {IER_SCAN + "+0x4e": (x, 0, 0)},
            "QA-rcptnew": {DD_SCAN + "+0x1a": (x, 0, 0), IER_SCAN + "+0x4e": (1, 0, 0), DB_SCAN + "+0x5e": (2, 0, 0)},
            "QA-rcptdup": {DD_SCAN + "+0x1a": (x, 0, 0), IER_SCAN + "+0x4e": (1, 0, 0)},
            "QA-p17terms": {IER_SCAN + "+0x4e": (x, 0, 0), DB_SCAN + "+0x5e": (x, 0, 0)}}
    return {p: rows[name].get(p, (0, 0, 0)) for p in A1_PINS}


def a1_red_at(name: str) -> Callable[[int], dict[str, tuple[int, ...]]]:
    return lambda x: a1_red(name, x)


def a1_fixed(levels: dict[str, tuple[int, ...]]) -> Callable[[int], dict[str, tuple[int, ...]]]:
    return lambda _x: levels


# SW-A1 post-fix grade (A1c freeze v1; explorations a1c-explore-1/-2 on 4ca56f8e): minima = each switched twin's
# explored per-phase entries; levels = the 3 maintenance folds exactly (entry map + receipt set: 3 per NEW entry |
# delivery = the 2 observes + the seal; overlay `.entryHeads`: 2 per NEW entry; an accepted lookup / check delivers
# its issuance in F + R; a guard refusal folds nothing; QA-p17terms, refused at the checker: the tentative observe's
# one receipt fold, discarded with the proposal).
PS8, PS9, OVX = A1_FOLD_PINS
A1_ZERO: dict[str, tuple[int, ...]] = {p: (0, 0, 0) for p in A1_FOLD_PINS}
TW_E, TW_L, TW_D, TW_C, TW_B = (P + s for s in ("entryAtA1", "latestEntryRevisionA1", "deliveryDuplicateA1___boxed",
                                                "issueEntryRetainedA1", "deliveryBindingA1"))
A1_LOOK = ({TW_E: (3, 0, 0), TW_B: (0, 2, 2)}, {**A1_ZERO, PS9: (0, 3, 3)})
A1_ADM = ({TW_E: A1E, TW_L: A1E}, {**A1_ZERO, PS8: (3, 0, 0), OVX: (2, 0, 0)})
A1_ISS = ({TW_D: A1E, TW_C: A1E, TW_B: (2, 0, 0)}, {**A1_ZERO, PS9: (3, 0, 0)})
A1_FIX = {"QA-enthit": A1_LOOK, "QA-enthitn": A1_LOOK, "QA-entchk": A1_LOOK, "QA-entchkc": A1_LOOK,
          "QA-entmiss": ({TW_E: (3, 0, 0)}, A1_ZERO), "QA-entadm": A1_ADM, "QA-entadmn": A1_ADM,
          "QA-entdup": ({TW_E: A1E, TW_L: A1E}, A1_ZERO), "QA-issold": A1_ISS, "QA-rcptnew": A1_ISS,
          "QA-issmiss": ({TW_C: A1E}, A1_ZERO), "QA-rcptdup": ({TW_D: A1E, TW_C: A1E}, A1_ZERO),
          "QA-p17terms": ({TW_D: A1E, TW_C: A1E, TW_B: A1E}, {**A1_ZERO, PS9: (1, 0, 0)})}
# The row's "existing charged attempt-directory write" (attemptHeadBy: the old head read + one appended segment per
# NEW attempt), unchanged by SW-A7: QA-attD records its routes on the pre-A7 and A7 drivers (equal = unchanged).
AHB, HHB = Q + "Prepare_0__Fvapi_Store_attemptHeadBy", P + "historyHeadBy"
# appendDirectory inlines into its fold (spec 0); writeDirectory keeps its symbol + a fold spec (both drivers).
APD = "lp_fvapi_List_foldlM___at___00Fvapi_Store_appendDirectory_spec__0"
WRD = Q + "Prepare_0__Fvapi_Store_writeDirectory"
WRDF = "lp_fvapi_List_foldlM___at___00__private_Fvapi_Store_Prepare_0__Fvapi_Store_writeDirectory_spec__0"
A7_DIR = [AHB, HHB, APD, WRD, WRDF]
A3_READ = [A3_OPEN, A3_OPEN_B, A3_BIND, A3_LATEST, A3_LATEST_B, A3_COAL, A3_COAL_B, A3_FIRST, A3_FIRST_B, A3_OBS,
           A3_EXT]
SHAPES: dict[str, Shape] = {
    "f1r": Shape(f1r, ["replay", "new"], {"writer": EXT, "reader": [IO, LR], "alloc": [AI]},
                 {EXT: (1, 1, 1), IO: (1, 0, 0), LR: (1, 0, 0), AI: (1, 0, 0)}),
    "f1r-pure": Shape(f1r, ["replay", "new"], {"writer": EXT, "reader": [IO, LR], "alloc": [AI]},
                      {EXT: (2, 0, 0), IO: (1, 0, 0), LR: (1, 0, 0), AI: (1, 0, 0)}, backend="pure"),
    "W3": Shape(f2_batch, ["coalesce", "new"], {"writer": EXT, "reader": [CR], "alloc": [AI]},
                {EXT: (0, 2, 2), CR: (1, 1, 1), AI: (1, 1, 1)}),
    "f3a": Shape(f3a, ["admitted", "issued"], {"writer": EXT, "reader": [CC, CB], "alloc": [DE, CF]},
                 {EXT: E2, CC: (1, 0, 0), CB: (1, 0, 0), DE: E2, CF: (1, 0, 0)}),
    "f3b": Shape(f3b, ["provisioned", "provisioned"], {"writer": EXT, "reader": [DM], "alloc": []},
                 {EXT: (1, 0, 0), DM: E2}),
    "f3c": Shape(f3c, ["answer", "answer"], {"writer": EXT, "reader": [P + "entryAt"], "alloc": [AI]},
                 {EXT: (0, 2, 2), P + "entryAt": (0, 1, 1), AI: (1, 1, 1)}),
    "f4w": Shape(f4w, ["updated", "updated"], F4_ROLES, F4_MIN),
    "f4o": Shape(f4o, ["updated", "updated"], F4_ROLES, F4_MIN),
    "f4r": Shape(f4r, ["error:invalid", "updated"], F4_ROLES,
                 {UR: (1, 0, 0), LA: E2, AC: E2, RS: (1, 0, 0), AE: E2, US: E2}),
    "f3a-pure": Shape(f3a, ["admitted", "issued"], {"writer": EXT, "reader": [CC, CB], "alloc": [DE, CF]},
                      {EXT: E2, CC: (1, 0, 0), CB: (1, 0, 0), DE: E2, CF: (1, 0, 0)}, backend="pure"),
    "f3b-pure": Shape(f3b, ["provisioned", "provisioned"], {"writer": EXT, "reader": [DM], "alloc": []},
                      {EXT: (1, 0, 0), DM: E2}, backend="pure"),
    "f3c-pure": Shape(f3c, ["answer", "answer"], {"writer": EXT, "reader": [P + "entryAt"], "alloc": [AI]},
                      {EXT: E2, P + "entryAt": (1, 0, 0), AI: (2, 0, 0)}, backend="pure"),
    "f4w-pure": Shape(f4w, ["updated", "updated"], F4_ROLES, F4_MIN, backend="pure"),
    "f4r-pure": Shape(f4r, ["error:invalid", "updated"], F4_ROLES,
                      {UR: (1, 0, 0), LA: E2, AC: E2, RS: (1, 0, 0), AE: E2, US: E2}, backend="pure"),
    "N6-A-pure": Shape(f4w, ["updated", "updated"], {"writer": UR, "reader": [P + "meaning"],
                                                     "alloc": [P + "historyHead_x3f"]},
                       {UR: E2, P + "meaning": E2, P + "historyHead_x3f": E2}, expect="grow", backend="pure"),
    "N6-A": Shape(f4w, ["updated", "updated"], {"writer": UR, "reader": [P + "meaning"],
                                                "alloc": [P + "historyHead_x3f"]},
                  {UR: E2, P + "meaning": E2, P + "historyHead_x3f": E2}, expect="grow"),
    "QA-obp": Shape(qa_obp, ["updated"], {"writer": UR, "reader": [P + "rowIsCurrent"], "alloc": []},
                    {UR: (1, 0, 0), P + "rowIsCurrent": (1, 0, 0)}, expect="grow"),
    # QA-coal: `coalescingRow`'s specialized `Hist.oldest` loop (a back-edge, one entry per scan) calls
    # `Keys_decEqFast` per caller/kind-matching revision and `rowIsCurrentScan` per qualifying candidate: their entry
    # counts are the per-iteration observables (`rowIsCurrent` itself is inlined: 0 entries).
    "QA-coal": Shape(qa_coal, ["coalesce"], {"writer": EXT, "reader": [CR, P + "Keys_decEqFast",
                                                                       P + "rowIsCurrentScan"], "alloc": []},
                     {EXT: (0, 1, 1), CR: (1, 1, 1), P + "Keys_decEqFast": (1, 1, 1),
                      P + "rowIsCurrentScan": (1, 1, 1)}, expect="grow"),
    "QA-arev": Shape(qa_arev, ["updated"], {"writer": UR, "reader": [AREV, SCAN], "alloc": [], "iter": list(SCAN_PINS)},
                     {UR: (1, 0, 0), AREV: (1, 0, 0), SCAN: (1, 0, 0), SCAN + "+0x4e": (1, 0, 0),
                      SCAN + "+0xbe": (1, 0, 0)}, expect="grow", pins=SCAN_PINS),
    # SW-A2 red checks (count at h = 8, 32: the pinned scan iterations grow ∝ h on the unfixed driver).
    "QA-replay": Shape(qa_replay, ["created"], {"writer": EXT, "reader": [P + "idempotentOrigin", AHB], "alloc": [],
                                                "iter": list(A2_PINS)},
                       {EXT: (0, 1, 1), IDEM + "+0x4e": (0, 1, 1), AHB + "+0x5a": (0, 1, 1)}, expect="grow",
                       pins=A2_PINS),
    "QA-alloc": Shape(qa_alloc, ["created"], {"writer": EXT, "reader": [AHB], "alloc": [], "iter": list(A2_PINS)},
                      {EXT: (0, 1, 1), AHB + "+0xca": (0, 1, 1)}, expect="grow", pins=A2_PINS),
    # SW-A4 red checks (count at X = 8, 32: the pinned frozen-check iterations grow with the axis on the unfixed driver).
    "QA-ovf": Shape(qa_ovf, ["created"], {"writer": EXT, "reader": [OVF], "alloc": [], "iter": list(A4_PINS)},
                    {EXT: (0, 1, 1), OVF: (0, 1, 1), OVF_OUT: (0, 1, 1)}, expect="grow", pins=A4_PINS),
    "QA-ovfn": Shape(qa_ovfn, ["updated"], {"writer": UR, "reader": [OVF], "alloc": [], "iter": list(A4_PINS)},
                     {UR: (1, 0, 0), OVF: (1, 0, 0), OVF_OUT: (1, 0, 0), OVF_IN: (1, 0, 0)}, expect="grow",
                     pins=A4_PINS),
    "QA-ovfa": Shape(qa_ovfa, ["updated"], {"writer": UR, "reader": [OVF], "alloc": [], "iter": list(A4_PINS)},
                     {UR: (1, 0, 0), OVF: (1, 0, 0), OVF_OUT: (1, 0, 0), OVF_IN: (1, 0, 0)}, expect="grow",
                     pins=A4_PINS),
    "QA-ovfB": Shape(qa_ovfb, lambda b: ["created"] * b + ["updated"],
                     {"writer": UR, "reader": [OVF], "alloc": [], "iter": list(A4_PINS)},
                     {UR: (0, 1, 1), OVF: (0, 1, 1), OVF_OUT: (0, 1, 1)}, expect="grow", pins=A4_PINS),
    # SW-A4 post-fix cells (countsweep): the twin reached, the frozen check's route forbidden, its walks flat over the
    # axis (QA-ovfB-fix: a measurement, one check per command, predicted exactly).
    "QA-ovf-fix": Shape(qa_ovf, ["created"], {"writer": EXT, "reader": A4_READ, "alloc": []},
                        {EXT: (0, 1, 1), OVN_FAST: (0, 1, 1), A4_LAMS[0]: (0, 1, 1)}, forbid_re=OLD_A4),
    "QA-ovfn-fix": Shape(qa_ovfn, ["updated"], {"writer": UR, "reader": A4_READ, "alloc": []},
                         {UR: (1, 0, 0), OVN_FAST: (1, 0, 0), A4_LAMS[0]: (1, 0, 0), A4_LAMS[3]: (1, 0, 0)},
                         forbid_re=OLD_A4),
    "QA-ovfa-fix": Shape(qa_ovfa, ["updated"], {"writer": UR, "reader": A4_READ, "alloc": []},
                         {UR: (1, 0, 0), OVN_FAST: (1, 0, 0), A4_LAMS[0]: (1, 0, 0), A4_LAMS[3]: (1, 0, 0)},
                         forbid_re=OLD_A4),
    "QA-ovfB-fix": Shape(qa_ovfb, lambda b: ["created"] * b + ["updated"],
                         {"writer": UR, "reader": A4_READ, "alloc": []},
                         {UR: (0, 1, 1), OVN_FAST: (0, 1, 1), A4_LAMS[0]: (0, 1, 1)}, expect="measure",
                         measure=(OVN_FAST, A4_LAMS[0], A4_LAMS[1], A4_LAMS[2]), forbid_re=OLD_A4,
                         predict=lambda b: (0, b + 1, b + 1)),
    # SW-A4 k = 0 (a replay: no NEW revision): the twin's walks stay at 0 over a; a walk over the newest row's attempts
    # or every revision grows there (review row: the nested plant's route no other cell measures).
    "QA-ovf0-fix": Shape(qa_ovf0, ["replay"], {"writer": EXT, "reader": A4_READ, "alloc": []},
                         {EXT: (1, 0, 0), OVN_FAST: (1, 0, 0)}, forbid_re=OLD_A4),
    # SW-A7 red checks (count at X = 8, 32: the frozen attempt walks grow with a on the unfixed driver b9ebbd02).
    "QA-atte": Shape(qa_atte, ["updated"], {"writer": UR, "reader": A7_READ, "alloc": [], "iter": list(A7_PINS)},
                     A7_MIN, expect="grow", pins=A7_PINS),
    "QA-atth": Shape(qa_atth, ["updated"], {"writer": UR, "reader": A7_READ, "alloc": [], "iter": list(A7_PINS)},
                     {**A7_MIN, AE + "+0x7e": (1, 0, 0)}, expect="grow", pins=A7_PINS),
    "QA-attn": Shape(qa_attn, ["updated"], {"writer": UR, "reader": A7_READ, "alloc": [], "iter": list(A7_PINS)},
                     {**A7_MIN, AE + "+0x7e": (1, 0, 0), AE + "+0x1ee": (1, 0, 0)}, expect="grow", pins=A7_PINS),
    # SW-A7 post-fix cells (countsweep): the twins + the build twin reached, OLD_A7 forbidden, every role flat over the
    # axis (a events of one number | distinct numbers: a non-head event, a new number | k attempt-free revisions);
    # QA-attR-*: the R15 meaning fold measured exactly (a measurement: a + 1 hits per update, phase E).
    "QA-atte-fix": Shape(qa_atte, ["updated"], {"writer": UR, "reader": A7_FIX_READ, "alloc": [],
                                              "iter": list(A7_FACT_PINS)},
                         A7_FIX_MIN, forbid_re=OLD_A7, pins=A7_FACT_PINS),
    "QA-atth-fix": Shape(qa_atth, ["updated"], {"writer": UR, "reader": A7_FIX_READ, "alloc": [],
                                              "iter": list(A7_FACT_PINS)},
                         A7_FIX_MIN, forbid_re=OLD_A7, pins=A7_FACT_PINS),
    "QA-attn-fix": Shape(qa_attn, ["updated"], {"writer": UR, "reader": A7_FIX_READ, "alloc": [],
                                              "iter": list(A7_FACT_PINS)},
                         A7_FIX_MIN, forbid_re=OLD_A7, pins=A7_FACT_PINS),
    "QA-attk-fix": Shape(qa_arev, ["updated"], {"writer": UR, "reader": A7_FIX_READ, "alloc": [],
                                              "iter": list(A7_FACT_PINS)},
                         A7_FIX_MIN, forbid_re=OLD_A7, pins=A7_FACT_PINS),
    "QA-attx-fix": Shape(qa_attx, ["error:invalid"], {"writer": UR, "reader": A7_FIX_READ, "alloc": [],
                                                    "iter": list(A7_FACT_PINS)},
                         {AA7: (1, 0, 0)}, forbid_re=OLD_A7, pins=A7_FACT_PINS),
    "QA-attR-e": Shape(qa_atte, ["updated"], {"writer": UR, "reader": [RVAL, AC], "alloc": [],
                                              "iter": [ATTC + "+0x3a"]},
                       {UR: (1, 0, 0), RVAL: (1, 0, 0)}, expect="measure", measure=(ATTC + "+0x3a",),
                       forbid_re=OLD_A7, predict=lambda a: (a + 1, 0, 0),
                       pins={ATTC + "+0x3a": A7_PINS[ATTC + "+0x3a"]}),
    "QA-attR-n": Shape(qa_attn, ["updated"], {"writer": UR, "reader": [RVAL, AC], "alloc": [],
                                              "iter": [ATTC + "+0x3a"]},
                       {UR: (1, 0, 0), RVAL: (1, 0, 0)}, expect="measure", measure=(ATTC + "+0x3a",),
                       forbid_re=OLD_A7, predict=lambda a: (a + 1, 0, 0),
                       pins={ATTC + "+0x3a": A7_PINS[ATTC + "+0x3a"]}),
    "QA-attD": Shape(qa_atte, ["updated"], {"writer": UR, "reader": A7_DIR, "alloc": []},
                     {UR: (1, 0, 0), AHB: (1, 0, 0)}),
    # SW-A6 post-fix cells (countsweep; A6c): the twin chain entered (A6_READ; minima = the explored per-phase entry
    # increments), the frozen meaning chain forbidden (OLD_A6); iter = the twin's pins of the measured roots' families.
    "QA-meanq": Shape(qa_replay, ["created"], {"writer": EXT, "reader": A6_READ, "alloc": [],
                                               "iter": [A6_PINS[f][0] for f in ("audit", "origin", "row")]},
                      {A6K: (0, 1, 1), LMS: (0, 3, 3), MS: (0, 3, 3)}, forbid_re=OLD_A6,
                      pins=dict(A6_PINS[f] for f in ("audit", "origin", "row"))),
    "QA-meana": Shape(qa_meana, ["new"], {"writer": EXT, "reader": A6_READ, "alloc": [],
                                          "iter": [A6_PINS[f][0] for f in ("audit", "origin", "row", "answer")]},
                      {A6K: (0, 1, 1), LMS: (0, 4, 4), MS: (0, 4, 4)}, forbid_re=OLD_A6,
                      pins=dict(A6_PINS[f] for f in ("audit", "origin", "row", "answer"))),
    "QA-meanr": Shape(qa_arev, ["updated"], {"writer": UR, "reader": A6_READ, "alloc": [],
                                             "iter": [A6_PINS[f][0] for f in ("audit", "row")]},
                      {A6K: (1, 0, 0), LMS: (2, 0, 0), MS: (2, 0, 0)}, forbid_re=OLD_A6,
                      pins=dict(A6_PINS[f] for f in ("audit", "row"))),
    "QA-meanf": Shape(f3a, ["admitted", "issued"], {"writer": EXT, "reader": A6_READ, "alloc": [],
                                                   "iter": [A6_PINS[f][0] for f in ("audit", "entry", "admission",
                                                                                     "delivery")]},
                      {A6K: (2, 0, 0), LMS: (4, 0, 0), MS: (4, 0, 0)}, forbid_re=OLD_A6,
                      pins=dict(A6_PINS[f] for f in ("audit", "entry", "admission", "delivery"))),
    # the descriptor membership loop is shared with the provision guard's `ref ∈ s.descriptors` (SW-A8's scan) ⇒ no
    # pin isolates the twin's descriptor arm here: function-level roles alone.
    "QA-meand": Shape(f3b, ["provisioned", "provisioned"], {"writer": EXT, "reader": A6_READ, "alloc": []},
                      {A6K: (2, 0, 0), LMS: (1, 0, 0), MS: (1, 0, 0)}, forbid_re=OLD_A6),
    # reviewer-43 refusal routes: the construction checker's else-arm (`caller_reference`) after the checker ran.
    "QA-meanxe": Shape(qa_meanxe, ["error:caller_reference"], {"writer": EXT, "reader": A6_READ, "alloc": [],
                                                               "iter": [A6_PINS["entry"][0]]},
                       {A6K: (1, 0, 0), LMS: (2, 0, 0), MS: (2, 0, 0)}, forbid_re=OLD_A6,
                       pins=dict([A6_PINS["entry"]])),
    "QA-meanxd": Shape(qa_meanxd, ["error:caller_reference"], {"writer": EXT, "reader": A6_READ, "alloc": []},
                       {A6K: (1, 0, 0), LMS: (1, 0, 0), MS: (1, 0, 0)}, forbid_re=OLD_A6),
    # SW-A6 R15 measure (A6c; QA-attR-*'s routes): the items check's two walks exactly a + 1 (phase E), attemptCount
    # forbidden (the fold SW-A6 removed from the checker: 08a57500 enters it once per update = red-first by forbid).
    **{f"QA-attR6-{k}": Shape(fn, ["updated"], {"writer": UR, "reader": [RVW, HIB, REL, MS], "alloc": [],
                                               "iter": list(R15_PINS)},
                             {UR: (1, 0, 0), RVW: (1, 0, 0), HIB: (1, 0, 0), REL: (1, 0, 0)}, expect="measure",
                             measure=tuple(R15_PINS), forbid_re=OLD_A7 + OLD_A6 + (AC,),
                             predict=lambda a: (a + 1, 0, 0), pins=R15_PINS)
       for k, fn in (("e", qa_atte), ("n", qa_attn))},
    # SW-A1 red checks (count at X = 8, 32 on the pre-A1 driver d06d0ce9): the frozen entry + receipt scans grow with
    # the axis (A: X OLD entries, no deliveries; B: X OLD receipts, one entry); iter = A1_PINS.
    **{name: Shape(fn, want, {"writer": EXT, "reader": A1_READ, "alloc": [], "iter": list(A1_PINS)},
                   A1_MIN[name], expect="grow", pins=A1_PINS, levels=a1_red_at(name))
       for name, fn, want in A1_CELLS},
    **{name + "-fix": Shape(fn, want, {"writer": EXT, "reader": A1_FIX_READ, "alloc": [], "iter": list(A1_FOLD_PINS)},
                            A1_FIX[name][0], forbid_re=OLD_A1, pins=A1_FOLD_PINS, levels=a1_fixed(A1_FIX[name][1]))
       for name, fn, want in A1_CELLS},
    # SW-A5 red checks (count at X = 8, 32 on the pre-A5 driver 4ca56f8e): the frozen basis guard's catalog fold,
    # boundary loop + prefix seeks grow with the axis (OLD events | op distance); iter = A5_PINS.
    **{name: Shape(fn, want, {"writer": EXT, "reader": A5_READ, "alloc": [], "iter": list(A5_PINS)},
                   A5_MIN[name], expect="grow", pins=A5_PINS, levels=a5_red_at(name))
       for name, fn, want in A5_CELLS},
    **{name + "-fix": Shape(fn, want, {"writer": EXT, "reader": A5_TWINS, "alloc": [], "iter": list(A5_FOLD_PINS)},
                            A5_FIX_MIN[name], forbid_re=OLD_A5, pins=A5_FOLD_PINS, levels=a5_fixed(name))
       for name, fn, want in A5_CELLS},
    # SW-A8 red checks (count at X = 8, 32 on the pre-A8 driver ae34a130): C06's nested challenge scan + C09's
    # membership scan grow with the axis (D: X newer descriptors | H: X OLD authority events); iter = A8_PINS.
    **{name: Shape(fn, want, {"writer": EXT, "reader": A8_READ, "alloc": [], "iter": list(A8_PINS)},
                   A8_MIN[name], expect="grow", pins=A8_PINS, levels=a8_red_at(name))
       for name, fn, want in A8_CELLS},
    # SW-A8 post-fix cells (countsweep): the twins reached, the frozen qualifier + every StateOracle.frozen closure
    # forbidden (+ the membership walk where no accepted provision runs the SW-A6 twin's), every role + pin flat
    # over the axis; levels = the twins' entries + the NEW key set's folds exactly.
    **{name + "-fix": Shape(fn, want, a8_fix_roles(name), A8_FIX_MIN[name],
                            forbid_re=OLD_A8 + (() if name in A8_PROV else (MEM,)), pins=A8_FIX_PINS,
                            levels=a8_fixed(name))
       for name, fn, want in A8_CELLS},
    # SW-A2 post-fix cells (countsweep): positive A2 reach, the old replay + membership scans forbidden, WORK flat.
    "QA-replay-fix": Shape(qa_replay, ["created"], {"writer": EXT, "reader": A2_READ, "alloc": []},
                           {EXT: (0, 1, 1), A2_IDEM: (1, 1, 1), A2_POINTS: (0, 1, 1), A2_OBS: (0, 1, 1),
                            A2_PEXT: (0, 1, 1)}, forbid_re=OLD_A2),
    "QA-replay-hit-fix": Shape(qa_replay_hit, ["replay"], {"writer": EXT, "reader": A2_READ, "alloc": []},
                               {EXT: (1, 0, 0), A2_IDEM: (1, 0, 0), A2_OBS: (1, 0, 0), A2_PEXT: (1, 0, 0)},
                               forbid_re=OLD_A2 + (A2_POINTS,)),
    "QA-alloc-fix": Shape(qa_alloc, ["created"], {"writer": EXT, "reader": A2_READ, "alloc": []},
                          {EXT: (0, 1, 1), A2_POINTS: (0, 1, 1), A2_OBS: (0, 1, 1), A2_PEXT: (0, 1, 1)},
                          forbid_re=OLD_A2 + (A2_IDEM,)),
    "QA-collide-o-fix": Shape(qa_collide_o, ["created"], {"writer": EXT, "reader": A2_READ, "alloc": []},
                              {EXT: (0, 1, 1), A2_POINTS: (0, 2, 2), A2_OBS: (0, 1, 1), A2_PEXT: (0, 1, 1)},
                              forbid_re=OLD_A2 + (A2_IDEM,),
                              config=lambda h: {"ids": qa_ids(*range(1, h + 1), 1, h + 1)}),
    "QA-collide-x-fix": Shape(qa_collide_x, ["created"], {"writer": EXT, "reader": A2_READ, "alloc": []},
                              {EXT: (0, 1, 1), A2_POINTS: (0, 2, 2), A2_OBS: (0, 1, 1), A2_PEXT: (0, 1, 1)},
                              forbid_re=OLD_A2 + (A2_IDEM,),
                              config=lambda h: {"ids": qa_ids(*range(1, h + 1), 1, h + 1)}),
    "QA-collide-a-fix": Shape(qa_collide_a, ["created"], {"writer": EXT, "reader": A2_READ, "alloc": []},
                              {EXT: (0, 1, 1), A2_POINTS: (0, 2, 2), A2_OBS: (0, 1, 1), A2_PEXT: (0, 1, 1)},
                              forbid_re=OLD_A2 + (A2_IDEM,),
                              config=lambda h: {"ids": qa_ids(*range(1, h + 2), 2, h + 2)}),
    "QA-noalloc-fix": Shape(qa_noalloc, ["updated"], {"writer": UR, "reader": A2_READ, "alloc": []},
                            {UR: (1, 0, 0), A2_OBS: (1, 0, 0), A2_PEXT: (1, 0, 0)},
                            forbid_re=OLD_A2 + (A2_IDEM, A2_POINTS)),
    # SW-A3 post-fix cells (countsweep): positive A3 reach, the old scans forbidden, WORK flat over the axis.
    "QA-obp-fix": Shape(qa_obp, ["updated"], {"writer": UR, "reader": [A3_OPEN, A3_OPEN_B, A3_BIND, A3_LATEST,
                                                                      A3_LATEST_B, A3_OBS, A3_EXT], "alloc": []},
                        {UR: (1, 0, 0), A3_OPEN: (1, 0, 0), A3_BIND: (1, 0, 0), A3_LATEST: (1, 0, 0),
                         A3_OBS: (1, 0, 0)}, forbid_re=OLD_OBP + OLD_LATEST),
    "QA-coal-fix": Shape(qa_coalk, ["coalesce"], {"writer": EXT, "reader": [A3_COAL, A3_COAL_B, A3_BIND, A3_LATEST,
                                                                           A3_LATEST_B, KD, A3_OBS, A3_EXT],
                                                  "alloc": []},
                         {EXT: (0, 1, 1), A3_COAL: (1, 1, 1), A3_BIND: (1, 1, 1), A3_LATEST: (1, 1, 1),
                          A3_OBS: (0, 1, 1)}, forbid_re=OLD_COAL + OLD_LATEST),
    "QA-coalm-fix": Shape(qa_coalm, ["coalesce"], {"writer": EXT, "reader": [A3_COAL, A3_COAL_B, A3_BIND, A3_LATEST,
                                                                            A3_LATEST_B, KD, A3_OBS, A3_EXT],
                                                   "alloc": []},
                          {EXT: (0, 1, 1), A3_COAL: (1, 1, 1), A3_BIND: (1, 1, 1), A3_LATEST: (1, 1, 1),
                           A3_OBS: (0, 1, 1)}, forbid_re=OLD_COAL + OLD_LATEST),
    "QA-arev-fix": Shape(qa_arev, ["updated"], {"writer": UR, "reader": [A3_FIRST, A3_FIRST_B, A3_LATEST, A3_LATEST_B,
                                                                        A3_OBS, A3_EXT], "alloc": []},
                         {UR: (1, 0, 0), A3_FIRST: (1, 0, 0), A3_LATEST: (1, 0, 0), A3_OBS: (1, 0, 0)},
                         forbid_re=OLD_AREV + OLD_LATEST),
    "QA-H-fix": Shape(qa_h, ["updated"], {"writer": UR, "reader": list(A3_READ), "alloc": []},
                      {UR: (1, 0, 0), A3_OPEN: (1, 0, 0), A3_BIND: (1, 0, 0), A3_LATEST: (1, 0, 0),
                       A3_FIRST: (1, 0, 0), A3_OBS: (1, 0, 0)},
                      forbid_re=OLD_OBP + OLD_COAL + OLD_AREV + OLD_LATEST),
    "QA-arevB": Shape(qa_arevb, lambda b: ["new"] * b + ["updated"],
                      {"writer": UR, "reader": [A3_FIRST, A3_FIRST_B, A3_OBS, A3_EXT], "alloc": [],
                       "iter": list(LP_PINS)},
                      {UR: (0, 1, 1), A3_FIRST: (0, 1, 1), A3_OBS: (0, 1, 1)}, expect="measure",
                      measure=(LP + "+0x7e",), pins=LP_PINS, forbid_re=OLD_AREV,
                      # per phase: b misses each walk their own NEW prefix (1 + … + b) + the claim's build and
                      # checker each walk all b + 1 NEW events (source count; b = 4 explored = 20)
                      predict=lambda b: (0, b * (b + 1) // 2 + 2 * (b + 1), b * (b + 1) // 2 + 2 * (b + 1))),
    "T1": Shape(f1_batch, ["new", "coalesce"], {"writer": RV, "reader": [], "alloc": []},
                {RV: (0, 1, 1)}, config=lambda x: {"tail_operations": 1024}, forbid=(BC,), reopen=True),
    "T1-op": Shape(t1op, ["new", "coalesce"], {"writer": RV, "reader": [BC], "alloc": []},
                   {RV: (0, 1, 1)}, expect="pair", config=lambda x: {"tail_operations": 64}, reopen=True),
    "T1-opN": Shape(t1opx, ["new", "coalesce"], {"writer": RV, "reader": [BC], "alloc": []},
                    {RV: (0, 1, 1)}, expect="tail-op", config=lambda x: {"tail_operations": 64}, reopen=True),
    "T1-opC": Shape(t1opx, ["new", "coalesce"], {"writer": RV, "reader": [BC], "alloc": []},
                    {RV: (0, 1, 1), BC: (0, 1, 1)}, expect="tail-op", config=lambda x: {"tail_operations": 64},
                    reopen=True),
    "T1-by": Shape(f1_batch, ["new", "coalesce"], {"writer": RV, "reader": [BC], "alloc": []},
                   {RV: (0, 1, 1), BC: (0, 1, 1)}, expect="tail-op", config=lambda x: tby_config(x),
                   reopen=True),
    "T2": Shape(f2_batch, ["coalesce", "new"], {"writer": Q + "Apply_0__Fvapi_Store_overflowing", "reader": [],
                                                "alloc": []}, {Q + "Apply_0__Fvapi_Store_overflowing": (0, 2, 2)},
                zero=True),
    "T3": Shape(f1_batch, ["new", "coalesce"], {"writer": DE, "reader": [], "alloc": []}, {DE: (0, 2, 2)}),
}
TRACE: dict[str, dict[str, Any]] = {  # stock 192774d9 count runs (complete-trace grade, M4 §0)
    "N6-A": {"A": [1, 2, 7, 8], "B": [12], "C": [12]},
    "N6-A-pure": {"P": [12]},
    "T1": {"A": [1, 2], "B": [1], "C": [2]},
    "T1-by": {"RV": [2], "BC": [16], "C": [18]},
    "T1-op": {"@1": {"RV": [2], "BC": [0], "C": [2]}, "@2": {"RV": [2], "BC": [16], "C": [18]}},
    "T1-opN": {"RV": [2], "BC": [0], "C": [2]},
    "T1-opC": {"RV": [2], "BC": [16], "C": [18]},
    "T2": {"A": [1, 2, 3, 4], "B": [2], "C": [4]},
    "T3": {"A": [1, 2, 3, 4], "B": [2], "C": [4]},
    "W3": {"A": [5, 10, 12, 17], "B": [10], "C": [17]},
    "f1r": {"A": [7, 12, 15], "B": [13], "C": [16]},
    "f1r-pure": {"P": [13]},
    "f3a": {"A": [4, 8], "B": [9], "C": [9]},
    "f3a-pure": {"P": [9]},
    "f3b": {"A": [2], "B": [3], "C": [3]},
    "f3b-pure": {"P": [3]},
    "f3c": {"A": [5, 11, 14, 20], "B": [13], "C": [22]},
    "f3c-pure": {"P": [13]},
    "f4o": {"A": [5, 7, 536, 538], "B": [1064], "C": [1064]},
    "f4r": {"A": [9, 11], "B": [536], "C": [536]},
    "f4r-pure": {"P": [536]},
    "f4w": {"A": [5, 7, 536, 538], "B": [1064], "C": [1064]},
    "f4w-pure": {"P": [1064]},
}
TBY: dict[int, tuple[int, int]] = {128: (26370, 1002), 512: (105090, 1002)}  # stock count sessions (tby)
# M4 §9 R14 lazy-alloc: per-entry allocator floors (E, F, R) | (P, 0, 0) = one membership evaluation per successful
# fresh id draw on the fixture tape (oracle ids: valid, distinct); the model suspends before the candidate and resumes
# once each in F and R, pure runs once. f1r: the new miss's row (B) + answer (U) draws; W3: coalesce's answer (B) +
# new's row (B) + answer (U); f3c: the hit's + check's answers (B, B).
U, B = P + "allocatedHas", P + "allocatedHas___boxed"
LAZY: dict[str, dict[str, tuple[int, int, int]]] = {
    "f1r": {U: (0, 1, 1), B: (0, 1, 1)}, "W3": {U: (0, 1, 1), B: (0, 2, 2)}, "f3c": {U: (0, 0, 0), B: (0, 2, 2)},
    "f1r-pure": {U: (1, 0, 0), B: (1, 0, 0)}, "f3c-pure": {U: (0, 0, 0), B: (2, 0, 0)}}
PROFILES = ("stock", "lazy-alloc")
PROFILE = "stock"
HIST_ROLES = {"stock": {"writer": 4, "reader": 10, "alloc": 3}, "lazy-alloc": {"writer": 4, "reader": 10, "alloc": 6}}


def tby_config(h: int) -> dict[str, Any]:
    if h not in TBY:
        raise SystemExit(f"m4-probe: T1-by H={h} needs its registered (b0, e) (record it with tby)")
    b0, e = TBY[h]
    return {"tail_operations": 1024, "tail_bytes": b0 + (e + 1) // 2}


def exported(session: Any) -> Any:
    """The whole image through the blind suite's paged export (an inline export reply stops past a size)."""
    image, _ = importlib.import_module("TestsU4.diagnostic").export(session, include_unselected=True)
    return image


def views(session: Any) -> dict[str, Any]:
    """The current generation record's views (export: CURRENT → generation record payload)."""
    image = exported(session)
    ref = json.loads(image.files["CURRENT"])["generation"]
    record = json.loads(image.files[f"records/{ref['sha256'][:2]}/{ref['sha256'][2:]}"])
    return record["payload"]["views"]


def tby(h: int, driver: str, blind: str) -> int:
    """T1-by's count session (tail_operations 1,024, tail_bytes MAX): b0 = tail bytes after f1 H's setup, e = the
    measured batch's NEW event bytes (no checkpoint asserted); equal to a registered pair when one exists."""
    ctx = hp.Ctx(blind)
    with ctx.transport.Harness(Path(driver), timeout=7200.0).session("model") as session:
        fx = Fx(ctx, session, {"tail_operations": 1024})
        measured = f1_batch(fx, h)
        before = views(session)
        header = session.send({"op": "batch", "commands": measured}).header
        after = views(session)
    b0 = {v["tail_bytes"] for v in before.values()}
    b1 = {v["tail_bytes"] for v in after.values()}
    covered = {v["covered_operation"] for v in after.values()}
    ok = len(b0) == 1 and len(b1) == 1 and covered == {0} and tags(header) == ["new", "coalesce"]
    pair = (min(b0), min(b1) - min(b0)) if ok else (-1, -1)
    print(f"m4 T1-by H={h} tby b0={sorted(b0)} b1={sorted(b1)} covered_after={sorted(covered)} -> (b0, e)={pair}")
    if ok and h in TBY and TBY[h] != pair:
        print(f"m4 T1-by H={h} tby DIFF registered={TBY[h]}")
        ok = False
    return 0 if ok and pair[1] > 0 else 1


def role_map(path: str) -> tuple[dict[str, dict[str, Any]], dict[str, dict[str, Any]]]:
    roles = {k: dict(s.roles) for k, s in SHAPES.items()}
    if not path:
        return roles, json.loads(json.dumps(TRACE))
    table = json.loads(Path(path).read_text())
    if not isinstance(table, dict) or not set(table) <= {"roles", "trace"}:
        raise SystemExit(f"--symbols: keys roles + trace alone (floors live in the grader, M4 §9 R14), got {sorted(table)}")
    for k, r in table.get("roles", {}).items():
        roles.setdefault(k, {}).update(r)
    return roles, table.get("trace", {})


def syms(roles: dict[str, Any], kinds: tuple[str, ...] = ("writer", "reader", "alloc")) -> tuple[str, ...]:
    out: list[str] = []
    for k in kinds:
        v = roles.get(k)
        out += [] if not v else [v] if isinstance(v, str) else list(v)
    return tuple(out)


def iters(roles: dict[str, Any]) -> tuple[str, ...]:
    v = roles.get("iter")
    return () if not v else (v,) if isinstance(v, str) else tuple(v)


def insn(exe: str, point: str) -> str:
    """The instruction starting at HIT point `SYM+OFF` (objdump, whitespace-collapsed); "" = none starts there."""
    sym, _, off = point.partition("+")
    out = subprocess.run(["objdump", "-d", "--no-show-raw-insn", f"--disassemble={sym}", exe], capture_output=True,
                         text=True, check=True).stdout
    start: int | None = None
    for line in out.splitlines():
        if line.endswith(f"<{sym}>:"):
            start = int(line.split()[0], 16)
        elif start is not None and (m := re.match(r"^\s*([0-9a-f]+):\s+(.*)$", line)):
            if int(m.group(1), 16) == start + int(off, 0):
                return " ".join(m.group(2).split())
    return ""


def win(backend: str, name: str, check: str, subs: tuple[str, ...], hits: tuple[str, ...] = ()) -> Any:
    tail = (hits,) if hits else ()
    if backend == "pure":
        return (name, DISPATCH, f"call:{PURE}", f"ret:{PURE}", subs, *tail)
    return (name, MODEL["parent"], f"call:{MODEL['program']}", check, subs, *tail)


def graded(shape: Shape, roles: dict[str, Any]) -> list[Any]:
    subs = syms(roles)
    if shape.expect in ("tail-op", "pair"):
        end = f"ret:{MODEL['eval']}"
        return [win("model", "RV", end, syms(roles, ("writer",))), win("model", "BC", end, syms(roles, ("reader",))),
                win("model", "C", end, subs)]
    if shape.backend == "pure":
        return [win("pure", "P", "", subs)]
    return [win("model", "A", f"ret:{syms(roles, ('writer',))[0]}", subs),
            win("model", "B", f"ret:{MODEL['forecast']}", subs), win("model", "C", f"ret:{MODEL['eval']}", subs)]


def phased(shape: Shape, subs: tuple[str, ...], hits: tuple[str, ...] = ()) -> list[Any]:
    if shape.backend == "pure":
        return [win("pure", "P", "", subs, hits)]
    return [win("model", "E", f"call:{MODEL['forecast']}", subs, hits),
            win("model", "F", f"ret:{MODEL['forecast']}", subs, hits),
            win("model", "R", f"ret:{MODEL['eval']}", subs, hits)]


Obs = tuple[str, list[str], list[str], str]


def observed(name: str, x: int, driver: str, blind: str, wins: list[Any]) -> Obs:
    """One fresh session: setup, attach WINS, the measured batch → (observer text, problems, tags, digests)."""
    shape = SHAPES[name]
    ctx = hp.Ctx(blind)
    exe = str(Path(driver).resolve())
    problems: list[str] = []
    with ctx.transport.Harness(Path(driver), timeout=7200.0).session(shape.backend) as session:
        fx = Fx(ctx, session, shape.config(x))
        start = time.monotonic()
        measured = shape.build(fx, x)
        setup = time.monotonic() - start
        print(f"m4 {name} X={x} setup={setup:.1f}s {hp.vector(fx)}", flush=True)
        if setup > hp.SETUP_CAP:
            problems.append(f"setup {setup:.0f}s past the {hp.SETUP_CAP:.0f}s cap")
        with tempfile.TemporaryDirectory(prefix="m4-probe.") as work:
            out = str(Path(work) / "w.out")
            proc, probes = observe.attach(session.process.pid, exe, [], out, "lean", "", wins)
            begin = time.monotonic()
            header = session.send({"op": "batch", "commands": measured}).header
            took = time.monotonic() - begin
            text, more = observe.detach(proc, out, probes)
        if shape.reopen:
            problems += reopened(name, x, fx, session)
    got = tags(header) if header.get("decision") == "ok" else [f"batch:{header.get('decision')}:{header.get('error')}"]
    digests = f"setup={fx.digest.hexdigest()} reply={hashlib.sha256(hp.canon(header)).hexdigest()}"
    print(f"m4 {name} X={x} measured={took:.2f}s tags={got} digests {digests}", flush=True)
    problems += more + observe.findings(text)
    want = shape.want(x) if callable(shape.want) else shape.want
    if got != want:
        problems.append(f"measured tags {got}, want {want}")
    return text, problems, got, digests


def reopened(name: str, x: int, fx: Fx, session: Any) -> list[str]:
    """Close the session's store, open it again (startup over the sealed root) → `reopen ok` or the open error."""
    fx.w.close()
    opened = session.send({"op": "open"}).header
    verdict = "ok" if opened.get("decision") == "ok" else f"{opened.get('decision')}:{opened.get('error')}"
    print(f"m4 {name} X={x} reopen {verdict}", flush=True)
    return [] if verdict == "ok" else [f"reopen {verdict}"]


def identity(exe: str, blind: str = "") -> None:
    model = HERE.parent / "model"
    print(f"m4 identity exe={hp.sha(exe)} probe={hp.sha(__file__)} harness={hp.sha(model / 'hist-probe.py')} "
          f"observer={hp.sha(model / 'fresh-observe.py')} grader={hp.sha(model / 'c8b-probe.py')}"
          + (f" blind={hp.blind_tree(blind)}" if blind else ""), flush=True)


def lazy_binding(name: str, roles: dict[str, Any]) -> list[str]:
    """M4 §9 R14 (a): under lazy-alloc, a LAZY shape's alloc role = exactly [U, B]."""
    if PROFILE != "lazy-alloc" or name not in LAZY or list(syms(roles, ("alloc",))) == [U, B]:
        return []
    return [f"lazy-alloc binding: alloc role {list(syms(roles, ('alloc',)))}, want {[U, B]}"]


def census(name: str, driver: str, roles: dict[str, Any]) -> int:
    exe = str(Path(driver).resolve())
    table = [parts for line in subprocess.run(["nm", "--defined-only", exe], capture_output=True, text=True,
                                              check=True).stdout.splitlines() if len(parts := line.split()) == 3]
    defined = {parts[2]: parts[0] for parts in table}
    want = set(syms(roles)) | ({PURE, DISPATCH} if SHAPES[name].backend == "pure" else set(MODEL.values()))
    sites = dict.fromkeys(want, 0)
    nested = {(U, B): 0, (B, U): 0}  # direct call/jmp from the first entry's body to the second
    proc = subprocess.Popen(["objdump", "-d", "--no-show-raw-insn", exe], stdout=subprocess.PIPE, text=True)
    assert proc.stdout is not None
    current = ""
    for line in proc.stdout:
        line = line.rstrip()
        if line.endswith(">:") and " <" in line:
            current = line[line.index(" <") + 2:-2]
        elif ("\tcall" in line or "\tjmp" in line) and line.endswith(">"):
            target = line[line.rfind("<") + 1:-1]
            if target in sites:
                sites[target] += 1
            if (current, target) in nested:
                nested[(current, target)] += 1
    proc.wait()
    bad = 0
    for s in sorted(want):
        print(f"m4 census {name} {s} {'present' if s in defined else 'MISSING'} sites={sites[s]}")
        bad += s not in defined
    for p in iters(roles):
        got, pin = insn(exe, p), SHAPES[name].pins.get(p)
        print(f"m4 census {name} iter {p} insn={got!r} want={pin!r} {'ok' if got == pin else 'FAIL'}")
        bad += got != pin
    if PROFILE == "lazy-alloc" and name in LAZY:
        distinct = U in defined and B in defined and defined[U] != defined[B]
        crossing = sum(nested.values())
        problems = lazy_binding(name, roles)
        print(f"m4 census {name} route U@{defined.get(U)} B@{defined.get(B)} distinct={distinct} "
              f"crossing={crossing} binding={'ok' if not problems else problems[0]}")
        bad += (not distinct) + (crossing != 0) + len(problems)
    print(f"m4 census {name} missing={bad}")
    return 1 if bad else 0


def run_symbol(shape: Shape, roles: dict[str, Any]) -> dict[str, str]:
    """Stock role symbol → this run's symbol, position by position per role kind (an arm's --symbols map keeps the
    stock map's shape; a fused role leaves its stock symbol unmapped ⇒ its minimum fails until ruled)."""
    out: dict[str, str] = {}
    for kind in ("writer", "reader", "alloc"):
        out.update(zip(syms(shape.roles, (kind,)), syms(roles, (kind,)), strict=False))
    return out


def defined_symbols(driver: str) -> list[str]:
    out = subprocess.run(["nm", "--defined-only", str(Path(driver).resolve())], capture_output=True, text=True,
                         check=True).stdout
    return sorted({parts[2] for line in out.splitlines() if len(parts := line.split()) == 3})


def forbid_matches(shape: Shape, driver: str) -> dict[str, list[str]]:
    """Each `forbid_re` pattern → the driver's `nm` symbols it fully matches ([] = absent)."""
    names = defined_symbols(driver) if shape.forbid_re else []
    return {pat: [s for s in names if re.fullmatch(pat, s)] for pat in shape.forbid_re}


def increments(shape: Shape, subn: dict[str, list[int]]) -> list[int]:
    """Per-window cumulative entries → per-phase increments (model: E, F − E, R − F; pure: P)."""
    cum = [max(subn.get(n) or [0]) for n in (("P",) if shape.backend == "pure" else ("E", "F", "R"))]
    return cum if shape.backend == "pure" else [cum[0], cum[1] - cum[0], cum[2] - cum[1]]


def grade_levels(name: str, x: int, want: Mapping[str, tuple[int | None, ...]], per: dict[str, list[int]]) -> int:
    """A shape's exact levels at X: every key graded (`count level KEY have want ok|FAIL`), an absent key = FAIL; a
    None phase is not compared."""
    bad = 0
    for key, level in want.items():
        have = per.get(key)
        ok = have is not None and len(have) == len(level) and all(
            w is None or h == w for h, w in zip(have, level, strict=True))
        print(f"m4 {name} X={x} count level {key} have={have} want={list(level)} {'ok' if ok else 'FAIL'}")
        bad += not ok
    return bad


def grade_log(name: str, x: int, log: str) -> int:
    """A kept `count` log of NAME at X → the shape's exact levels (the committed grade of a logged run)."""
    shape = SHAPES[name]
    if not shape.levels:
        print(f"m4 {name} X={x} grade-log NO-LEVELS")
        return 2
    line = re.compile(rf"^m4 {re.escape(name)} X={x} count (?:role|iter):(\S+) (?:subn|hitn)=(\{{.*\}})$")
    per = {m.group(1): increments(shape, json.loads(m.group(2)))
           for m in map(line.match, Path(log).read_text().splitlines()) if m}
    if not per:
        print(f"m4 {name} X={x} grade-log {log} NO-LINES")
        return 2
    bad = grade_levels(name, x, shape.levels(x), per)
    print(f"m4 {name} X={x} grade-log bad={bad}")
    return 1 if bad else 0


def fire(name: str, x: int, driver: str, blind: str, select: str) -> int:
    """Plant detection: each forbidden scan of NAME on DRIVER that fully matches SELECT, probed alone at X."""
    shape = SHAPES[name]
    chosen = sorted({s for found in forbid_matches(shape, driver).values() for s in found if re.fullmatch(select, s)})
    if not chosen:
        print(f"m4 {name} X={x} fire select={select} NONE")
        return 2
    fired = 0
    for s in chosen:
        wins = phased(shape, (s,))
        try:
            text, problems, _, _ = observed(name, x, driver, blind, wins)
        except SystemExit as e:
            print(f"m4 {name} X={x} fire {s} INCOMPLETE {e}")
            return 2
        problems += hp.whole_trace(text, [w[0] for w in wins])
        checks, _ = observe.wrows(text)
        inc = increments(shape, {w[0]: [c.subn or 0 for c in checks if c.name == w[0]] for w in wins})
        print(f"m4 {name} X={x} fire {s} E,F,R={inc} {'FIRED' if sum(inc) else 'quiet'}")
        for p in problems:
            print(f"m4 {name} X={x} fire {s} PROBLEM {p}")
        if problems:
            return 2
        fired += sum(inc) > 0
    print(f"m4 {name} X={x} fire fired={fired} quiet={len(chosen) - fired}")
    return 1 if fired else 0


def count(name: str, x: int, driver: str, blind: str, roles: dict[str, Any]) -> int:
    return 1 if count_once(name, x, driver, blind, roles)[0] else 0


def count_once(name: str, x: int, driver: str, blind: str,
               roles: dict[str, Any]) -> tuple[int, dict[str, list[int]]]:
    """`count` at one X → (bad, per-role per-phase entry increments; HIT points under their `iter:` key)."""
    shape, bad = SHAPES[name], 0
    mapped = run_symbol(shape, roles)
    banned = forbid_matches(shape, driver)
    extra = sorted({s for found in banned.values() for s in found})
    progs = [("graded", graded(shape, roles))] + [
        (f"role:{s}", phased(shape, (s,))) for s in tuple(syms(roles)) + tuple(shape.forbid) + tuple(extra)] + [
        (f"iter:{p}", phased(shape, (), (p,))) for p in iters(roles)]
    per: dict[str, list[int]] = {}
    trace: dict[str, list[int]] = {}
    for p in iters(roles):
        got, want = insn(str(Path(driver).resolve()), p), shape.pins.get(p)
        print(f"m4 {name} X={x} count pin {p} insn={got!r} want={want!r} {'ok' if got == want else 'FAIL'}")
        bad += got != want
    for label, wins in progs:
        try:
            text, problems, _, _ = observed(name, x, driver, blind, wins)
        except SystemExit as e:
            print(f"m4 {name} X={x} count {label} INCOMPLETE {e}")
            bad += 1
            continue
        problems += hp.whole_trace(text, [w[0] for w in wins])
        checks, _ = observe.wrows(text)
        key = "hitn" if label.startswith("iter:") else "subn"
        subn = {w[0]: [getattr(c, key) or 0 for c in checks if c.name == w[0]] for w in wins}
        print(f"m4 {name} X={x} count {label} {key}={json.dumps(subn)}")
        if label == "graded":
            trace = subn
        else:
            per[label[5:]] = increments(shape, subn)
        for p in problems:
            print(f"m4 {name} X={x} count {label} PROBLEM {p}")
        bad += len(problems)
    print(f"m4 {name} X={x} trace {json.dumps(trace)}")
    if iters(roles):
        total = [sum(col) for col in zip(*((per.get(p, []) + [0, 0, 0])[:3] for p in iters(roles)), strict=True)]
        print(f"m4 {name} X={x} count iter total E,F,R={total}")
    for s in shape.forbid:
        entered = sum(per.get(s, [1]))
        print(f"m4 {name} X={x} count forbid {s} calls={entered} {'ok' if entered == 0 else 'FAIL'}")
        bad += entered != 0
    for pat, found in banned.items():
        if not found:
            print(f"m4 {name} X={x} count forbid-re {pat} absent ok")
            continue
        for s in found:
            entered = sum(per.get(s, [1]))
            print(f"m4 {name} X={x} count forbid-re {pat} {s} calls={entered} {'ok' if entered == 0 else 'FAIL'}")
            bad += entered != 0
    floors = LAZY.get(name) if PROFILE == "lazy-alloc" else None
    for stock_role, need in shape.minima.items():
        if floors and stock_role == AI:  # M4 §9 R14 (b): per-entry floors below replace the stock list's minimum
            continue
        role = mapped.get(stock_role, stock_role)
        have = (per.get(role, []) + [0, 0, 0])[:3]
        ok = role in per and all(h >= n for h, n in zip(have, need, strict=True))
        print(f"m4 {name} X={x} count minimum {role} have E,F,R={have} need={list(need)} {'ok' if ok else 'FAIL'}")
        bad += not ok
    if floors:
        total = [0, 0, 0]
        for entry, need in floors.items():
            have = (per.get(entry, []) + [0, 0, 0])[:3]
            ok = entry in per and all(h >= n for h, n in zip(have, need, strict=True))
            print(f"m4 {name} X={x} count route {entry} have E,F,R={have} need={list(need)} {'ok' if ok else 'FAIL'}")
            bad += not ok
            total = [a + b for a, b in zip(total, have, strict=True)]
        print(f"m4 {name} X={x} count route total have E,F,R={total}")
        for p in lazy_binding(name, roles):
            print(f"m4 {name} X={x} count PROBLEM {p}")
            bad += 1
    if shape.levels:
        bad += grade_levels(name, x, shape.levels(x), per)
    print(f"m4 {name} X={x} count bad={bad}")
    return bad, per


def countsweep(name: str, xs: list[int], driver: str, blind: str, roles: dict[str, Any]) -> int:
    """SW-A3 post-fix WORK grade: `count` per X (its minima + forbids at every X), then each role's per-phase entry
    increments across X — flat: equal at every X; measure: the `measure` roles' E+F+R totals strictly increasing."""
    shape = SHAPES[name]
    runs = [count_once(name, x, driver, blind, roles) for x in xs]
    bad = sum(b for b, _ in runs)
    for role in sorted(set().union(*(per.keys() for _, per in runs))):
        series = [per.get(role) for _, per in runs]
        print(f"m4 {name} countsweep {role} E,F,R by X={xs}: {series}")
        if shape.expect == "flat" and len({tuple(s) if s else None for s in series}) != 1:
            print(f"m4 {name} countsweep {role} NOT-FLAT")
            bad += 1
        if shape.expect == "measure" and role in shape.measure:
            totals = [sum(s) for s in series if s]
            if len(totals) != len(series) or not all(a < b for a, b in zip(totals, totals[1:], strict=False)):
                print(f"m4 {name} countsweep {role} NOT-GROWING totals={totals}")
                bad += 1
            else:
                print(f"m4 {name} countsweep {role} totals={totals}")
            if shape.predict:
                want = [list(shape.predict(x)) for x in xs]
                hit = all(s == w for s, w in zip(series, want, strict=True))
                print(f"m4 {name} countsweep {role} predicted={want} {'ok' if hit else 'MISSED'}")
                bad += not hit
    print(f"m4 {name} countsweep expect={shape.expect} bad={bad}")
    return 1 if bad else 0


Tagged = dict[tuple[str, int], tuple[int, int, int]]


def run_once(name: str, x: int, driver: str, blind: str, roles: dict[str, Any],
             trace: dict[str, Any]) -> tuple[bool, Tagged, Obs | None]:
    shape = SHAPES[name]
    wins = graded(shape, roles)
    try:
        obs = observed(name, x, driver, blind, wins)
    except SystemExit as e:
        print(f"m4 {name} X={x} INCOMPLETE {e}")
        return False, {}, None
    text, problems = obs[0], list(obs[1]) + lazy_binding(name, roles)
    for line in text.splitlines():
        if line.startswith(("C ", "W ")):
            print(f"m4 {name} X={x} {line}")
    names = [w[0] for w in wins]
    trace = trace.get(f"@{x}", trace)  # a shape whose setups differ per X (T1-op) registers one trace per X
    expect = {n: [[{"subn": k} for k in trace.get(n, [])]] for n in names}
    problems += [msg for _, _, msg in grader.grade(names, text, expect, [])]
    checks, _ = observe.wrows(text)
    tagged = {(c.name, c.k): (c.sub or 0, c.subp or 0, c.suba or 0) for c in checks if c.name in names}
    if shape.zero:
        problems += [f"SUB births at {k[0]} k={k[1]}: suba={v[2]} (want 0)" for k, v in sorted(tagged.items()) if v[2]]
    for p in problems:
        print(f"m4 {name} X={x} PROBLEM {p}")
    print(f"m4 {name} X={x} verdict={'ok' if not problems else 'FAIL'}", flush=True)
    return not problems, tagged, obs


def repeat(name: str, x: int, driver: str, blind: str, roles: dict[str, Any], trace: dict[str, Any]) -> int:
    runs = [run_once(name, x, driver, blind, roles, trace) for _ in range(3)]
    if PLANT == "repeat1":
        print(f"m4 {name} X={x} PLANT repetition 1 marked failed")
        _, tagged0, obs0 = runs[0]
        runs[0] = (False, tagged0, obs0)
    bad = sum(1 for ok, _, _ in runs if not ok)
    obs = [o for _, _, o in runs if o is not None]
    if len(obs) == 3:
        rows = [[ln for ln in o[0].splitlines() if ln.startswith(("C ", "W "))] for o in obs]
        for what, vals in (("digests", [o[3] for o in obs]), ("rows", rows)):
            same = all(v == vals[0] for v in vals)
            print(f"m4 {name} X={x} repeat {what} {'equal' if same else 'DIFF'}")
            bad += not same
    print(f"m4 {name} X={x} repeat bad={bad}")
    return 1 if bad else 0


def sweep(name: str, xs: list[int], driver: str, blind: str, roles: dict[str, Any], trace: dict[str, Any]) -> int:
    expect = SHAPES[name].expect
    runs = [run_once(name, x, driver, blind, roles, trace) for x in xs]
    bad = sum(1 for ok, _, _ in runs if not ok)
    if expect in ("tail-op", "pair"):
        own = [None if not t or ("RV", 0) not in t or ("BC", 0) not in t else t[("RV", 0)][2] - t[("BC", 0)][2]
               for _, t, _ in runs]
        print(f"m4 {name} refreshViews - buildCheckpoint suba by X={xs}: {own}")
        if expect == "pair":  # M4 §9 R11: the branch-boundary semantic + reopen check; the cost contrast is recorded
            print(f"m4 {name} sweep expect=pair {'ok' if not bad else 'FAIL'}")
            return 1 if bad else 0
        flat = None not in own and len(set(own)) == 1
        print(f"m4 {name} sweep expect=tail-op {'ok' if flat else 'NOT-FLAT'}")
        return 1 if bad or not flat else 0
    for key in sorted(set().union(*(t.keys() for _, t, _ in runs))):
        series = [t.get(key) for _, t, _ in runs]
        print(f"m4 {name} {key[0]} k={key[1]} tagged(sub,subp,suba) by X={xs}: {series}")
        if expect in ("flat", "tail-op") and len(set(series)) != 1:
            print(f"m4 {name} {key[0]} k={key[1]} NOT-FLAT")
            bad += 1
        if expect == "grow" and not all(a is not None and b is not None and b[2] > a[2]
                                        for a, b in zip(series, series[1:], strict=False)):
            print(f"m4 {name} {key[0]} k={key[1]} NOT-GROWING")
            bad += 1
    print(f"m4 {name} sweep expect={expect} bad={bad}")
    return 1 if bad else 0


def hist(shape: str, h: int, driver: str, blind: str, path: str) -> int:
    """M4 §9 R14 (e): hist-probe's count + the profile's exact role counts + the hist map's registered trace."""
    sym = hp.symbols(path)
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        rc = hp.count(shape, h, driver, blind, sym)
    text = buf.getvalue()
    sys.stdout.write(text)
    roles: Any = None
    trace: Any = None
    for line in text.splitlines():
        if line.startswith(f"hist {shape} H={h} roles "):
            roles = ast.literal_eval(line.split(" roles ", 1)[1].split(" phases ", 1)[0])
        elif line.startswith(f"hist {shape} H={h} trace "):
            trace = json.loads(line.split(" trace ", 1)[1])
    want_roles, want_trace = HIST_ROLES[PROFILE], sym.get("trace", {}).get(shape)
    ok = rc == 0 and roles == want_roles and trace == want_trace
    print(f"m4 hist {shape} H={h} count rc={rc} roles={roles} want={want_roles} trace={json.dumps(trace)} "
          f"want={json.dumps(want_trace)}")
    print(f"m4 hist {shape} H={h} count verdict={'ok' if ok else 'FAIL'}")
    return 0 if ok else 1


RP_REGIONS = {
    "n2s": [("latest", "m4_rd_latest_attempt"), ("count", "m4_rd_attempt_count"),
            ("evolve", "m4_rd_attempt_evolution"), ("shape", "m4_rd_row_shape")],
    "n3s": [("overflow", "m4_rd_overflow")],
    "t1err": [("refresh", RV), ("seal", "m4_rd_seal_err")]}


def export_store(h: int, driver: str, blind: str, out: Path) -> None:
    """T1-err's genuine store: f1 H sealed by DRIVER (model backend), exported to OUT = CURRENT + manifest.txt
    (`record|blob HEX`) + one file per HEX (the probe rebuilds the root with `startup`)."""
    ctx = hp.Ctx(blind)
    with ctx.transport.Harness(Path(driver), timeout=7200.0).session("model") as session:
        fx = Fx(ctx, session, {})
        f1_setup(fx, chunks(h))
        image = exported(session)
    out.mkdir(parents=True, exist_ok=True)
    lines = []
    for path, data in sorted(image.files.items()):
        parts = path.split("/")
        if path == "CURRENT":
            (out / "CURRENT").write_bytes(data)
        elif len(parts) == 3 and parts[0] in ("records", "blobs"):
            (out / (parts[1] + parts[2])).write_bytes(data)
            lines.append(f"{parts[0][:-1]} {parts[1] + parts[2]}")
    (out / "manifest.txt").write_text("\n".join(lines) + "\n")


def rp_size(kind: str, n: int, extra: list[str], exe: str, regions: list[tuple[str, str]],
            table: dict[str, list[tuple[int, int, int] | None]], store: Path, first: bool) -> int:
    """One size: the plain run (exit 0, one result line, the frozen results), then the observed run (each region
    called twice: cold + warm; the warm call's (live, peak, alloc) joins TABLE). Returns the problem count."""
    argv = [exe, kind, str(n), *extra]
    if kind == "t1err":
        export_store(n, extra[0], extra[1], store / str(n))
        argv = [exe, kind, str(n), str(store / str(n))]
    if PLANT == "probe-exit" or (PLANT == "probe-exit-first" and first):
        argv.append("--plant-exit")
    elif PLANT == "probe-once":
        argv.append("--plant-once")
    plain = subprocess.run(argv, capture_output=True, text=True, check=False)
    result = [ln for ln in plain.stdout.splitlines() if ln.startswith("m4-rd:")]
    problems = [] if plain.returncode == 0 else [f"plain run rc {plain.returncode}: {plain.stderr.strip()[:200]}"]
    if len(result) != 1:
        problems.append(f"plain run printed {len(result)} result lines")
    with tempfile.TemporaryDirectory(prefix="m4-rd.") as work:
        status = Path(work) / "status"
        try:
            text, more = observe.run(exe, regions, str(Path(work) / "r.out"), [*argv, "--status", str(status)])
        except SystemExit as e:  # an unresolvable region symbol or a failed attach = this size's finding
            text, more = "", [f"observer: {e}"]
        # bpftrace's exit code never carries the probe's: the probe's final status line does (`<line> rc=<exit>`).
        final = status.read_text().strip() if status.exists() else "(none)"
    if not result or final != f"{result[0]} rc=0":
        problems.append(f"observed run status {final!r}, want the plain run's line + rc=0")
    problems += more + observe.findings(text)
    found, _ = observe.rows(text)
    for name, _ in regions:
        calls = [(r[2], r[3], r[4]) for r in found if r[0] == name]
        if len(calls) != 2:
            problems.append(f"region {name}: {len(calls)} calls, want 2 (cold + warm)")
        table[name].append(calls[1] if len(calls) == 2 else None)
        print(f"m4-rd {kind} N={n} {name} cold,warm (live,peak,alloc)={calls}")
    print(f"m4-rd {kind} N={n} plain {result[0] if result else None}")
    want = {"n3s": "[1, 1]" if extra[:1] == ["a"] else "[2, 2]", "t1err": "[1, 1]"}.get(kind)
    if want and result and not result[0].endswith(f"results={want}"):
        problems.append(f"results {result[0]}, want {want}")
    for p in problems:
        print(f"m4-rd {kind} N={n} PROBLEM {p}")
    return len(problems)


RP_ARITY = {"n2s": 2, "n3s": 1, "t1err": 2}  # n2s CASE TARGET | n3s a|b | t1err DRIVER BLIND


def rp(kind: str, sizes: list[int], extra: list[str], probe: str, expect: str) -> int:
    exe = str(Path(probe).resolve())
    regions = RP_REGIONS[kind]
    bad = 0
    table: dict[str, list[tuple[int, int, int] | None]] = {name: [] for name, _ in regions}
    if kind == "t1err":
        print(f"m4-rd t1err driver={hp.sha(extra[0])} blind={hp.blind_tree(extra[1])}", flush=True)
    with tempfile.TemporaryDirectory(prefix="m4-store.") as tmp:
        for n in sizes:
            bad += rp_size(kind, n, extra, exe, regions, table, Path(tmp), n == sizes[0])
    graded = [name for name, _ in regions if kind != "t1err" or name == "refresh"]
    for name in graded:
        series = table[name]
        print(f"m4-rd {kind} {name} warm (live,peak,alloc) by N={sizes}: {series}")
        if expect == "flat" and len(set(series)) != 1:
            print(f"m4-rd {kind} {name} NOT-FLAT")
            bad += 1
        if expect == "grow" and not all(a is not None and b is not None and b[2] > a[2]
                                        for a, b in zip(series, series[1:], strict=False)):
            print(f"m4-rd {kind} {name} NOT-GROWING")
            bad += 1
        if expect.startswith("exact="):
            slope = int(expect[6:])
            cs = [None if s is None else s[2] - slope * n for s, n in zip(series, sizes, strict=True)]
            ok = None not in cs and len(set(cs)) == 1 and 0 <= (cs[0] or 0) <= 64
            print(f"m4-rd {kind} {name} exact alloc = {slope}·N + c, c by N={cs} {'ok' if ok else 'NOT-EXACT'}")
            bad += not ok
    print(f"m4-rd {kind} expect={expect} bad={bad}")
    return 1 if bad else 0



# SW-A6 meaning probe: the frozen NEW-root meaning (+ the SW-A6 twin once it lands) per family on a synthetic step,
# counted at each family's loop pin. The probe links the driver's GraphChecks/GraphBy object code (each pin's
# instruction is checked in the probe and, in the red job, on the driver). Pins (lane 9e2713ff disassembly) = the
# loop-top head load after the list-tag test (one hit per element); admission, delivery + descriptor = loops clang
# inlined into `meaning` (the out-of-line `List_elem…meaning_spec__8` has other driver callers: the probe's linker
# drops it). The window stays open across the region's two calls (a START while open does not reopen) ⇒ CHECK rows
# read cumulative hitn: per call = (cold, warm − cold), required equal; the warm call's own count is graded.
# MP_CELLS[(REGION, FAMILY, CASE)] = [(point, instruction, level)]: level ("flat", K) = hitn K at every X,
# ("exact", S, C) = S·X + C (a cell asserts the level, 0 included: a pin that never runs fails a K ≥ 1 cell).
MP_SPEC = "lp_fvapi_List_any___at___00Fvapi_Store_meaning_spec__"
MP_PIN = {
    "audit": (MP_SPEC + "4+0x7e", "mov 0x8(%rdi),%r13"),
    "origin": (MP_SPEC + "1+0x5e", "mov 0x8(%r13),%rbp"),
    "answer": (MP_SPEC + "5+0x5e", "mov 0x8(%r13),%rbp"),
    "entry": (MP_SPEC + "0+0x4e", "mov 0x8(%r15),%rax"),
    "row": ("lp_fvapi_List_any___at___00Fvapi_Store_meaningBy_spec__0+0xce", "mov 0x8(%rbx),%r13"),
    "admission": ("lp_fvapi_Fvapi_Store_meaning+0x1418", "mov 0x8(%r12),%rax"),
    "delivery": ("lp_fvapi_Fvapi_Store_meaning+0x15aa", "mov 0x8(%rbx),%rcx"),
    "descriptor": ("lp_fvapi_Fvapi_Store_meaning+0x87a", "mov 0x8(%r13),%rsi"),
}
MP_TAIL = ("audit", "origin", "row", "entry", "answer", "admission", "delivery")  # the frozen false tail: X + 1
MP_CELLS: dict[tuple[str, str, str], list[tuple[str, str, tuple[Any, ...]]]] = {
    **{("frozen", f, "bad"): [(*MP_PIN[f], ("exact", 1, 1))] for f in MP_TAIL},
    **{("frozen", f, "pos"): [(*MP_PIN[f], ("flat", 1))] for f in MP_PIN},
    **{("frozen", f, c): [(*MP_PIN[f], ("flat", 0))] for f in MP_TAIL for c in ("none", "kind")},
    ("frozen", "descriptor", "bad"): [(*MP_PIN["descriptor"], ("flat", 1))],
    ("frozen", "descriptor", "none"): [(*MP_PIN["descriptor"], ("flat", 0))],
    # synthetic control: the step holds X OLD + the NEW descriptor, the absent ref neither ⇒ X + 1 elements scanned
    ("frozen", "descriptor", "absent"): [(*MP_PIN["descriptor"], ("exact", 1, 1))],
}
# SW-A6 twin pins = A6_PINS (the shared spec pins equal MP_PIN's: GraphChecks.c unchanged since lane 9e2713ff).
MP_TWIN = A6_PINS
MP_SHARED = ("audit", "origin", "answer", "entry")


def mp_step(f: str, level: int) -> list[tuple[str, str, tuple[Any, ...]]]:
    """A step-region cell: the twin's pin at LEVEL, the frozen family pin at 0 where it is a distinct loop."""
    return [(*MP_TWIN[f], ("flat", level))] + ([] if f in MP_SHARED or level == 0 else [(*MP_PIN[f], ("flat", 0))])


MP_CELLS.update({
    ("frozen", "row", "headbad"): [(*MP_PIN["row"], ("exact", 1, 1))],  # the row arm's second failure point
    **{("step", f, c): mp_step(f, 1) for f in MP_TAIL for c in ("bad", "pos")},
    **{("step", f, c): mp_step(f, 0) for f in MP_TAIL for c in ("none", "kind")},
    **{("step", "descriptor", c): mp_step("descriptor", 1) for c in ("pos", "bad", "absent")},
    ("step", "descriptor", "none"): mp_step("descriptor", 0),
    ("step", "row", "headbad"): mp_step("row", 1),
})
MP_PARENT, MP_REGION = "m4_mp_run", {"frozen": "m4_mp_meaning", "step": "m4_mp_step"}
MP_RESULT = {"pos": "[1, 1]"}  # every other case answers false at every call


def mp_size(cell: tuple[str, str, str], x: int, exe: str, table: dict[str, list[int | None]], first: bool) -> int:
    """One size: the plain run (exit 0, one result line, [1, 1] pos | [0, 0] otherwise), then one observed run per
    pin of CELL (the warm call's own hitn joins TABLE). Returns the problem count."""
    region, family, case = cell
    argv = [exe, region, family, case, str(x)]
    if PLANT == "probe-exit" or (PLANT == "probe-exit-first" and first):
        argv.append("--plant-exit")
    elif PLANT == "probe-once":
        argv.append("--plant-once")
    plain = subprocess.run(argv, capture_output=True, text=True, check=False)
    result = [ln for ln in plain.stdout.splitlines() if ln.startswith("m4-mp:")]
    problems = [] if plain.returncode == 0 else [f"plain run rc {plain.returncode}: {plain.stderr.strip()[:200]}"]
    if len(result) != 1:
        problems.append(f"plain run printed {len(result)} result lines")
    want = MP_RESULT.get(case, "[0, 0]")
    if result and not result[0].endswith(f"results={want}"):
        problems.append(f"results {result[0]}, want {want}")
    for point, pin, _ in MP_CELLS[cell]:
        got = insn(exe, point)
        if got != pin:
            problems.append(f"pin {point} insn={got!r} want={pin!r}")
        win = ("M", MP_PARENT, f"call:{MP_REGION[region]}", f"ret:{MP_REGION[region]}", (), (point,))
        with tempfile.TemporaryDirectory(prefix="m4-mp.") as work:
            status = Path(work) / "status"
            try:
                text, more = observe.run(exe, [], str(Path(work) / "w.out"), [*argv, "--status", str(status)],
                                         "lean", "", [win])
            except SystemExit as e:  # an unresolvable symbol or a failed attach = this size's finding
                text, more = "", [f"observer: {e}"]
            final = status.read_text().strip() if status.exists() else "(none)"
        if not result or final != f"{result[0]} rc=0":
            problems.append(f"pin {point}: observed run status {final!r}, want the plain run's line + rc=0")
        problems += more + observe.findings(text)
        checks, _ = observe.wrows(text)
        total = [c.hitn or 0 for c in checks if c.name == "M"]
        calls = [total[0], total[1] - total[0]] if len(total) == 2 else []
        if len(total) != 2:
            problems.append(f"pin {point}: {len(total)} checks, want 2 (cold + warm)")
        elif calls[0] != calls[1]:
            problems.append(f"pin {point}: per-call hitn {calls} differ (cold vs warm)")
        table[point].append(calls[1] if calls else None)
        print(f"m4-mp {' '.join(cell)} X={x} pin {point} cumulative={total} per-call cold,warm hitn={calls}")
    print(f"m4-mp {' '.join(cell)} X={x} plain {result[0] if result else None}")
    for p in problems:
        print(f"m4-mp {' '.join(cell)} X={x} PROBLEM {p}")
    return len(problems)


def mp(cell: tuple[str, str, str], sizes: list[int], probe: str) -> int:
    exe = str(Path(probe).resolve())
    name = " ".join(cell)
    table: dict[str, list[int | None]] = {point: [] for point, _, _ in MP_CELLS[cell]}
    bad = sum(mp_size(cell, x, exe, table, x == sizes[0]) for x in sizes)
    shift = 1 if PLANT == "mp-level" else 0  # qualification: every expected level one higher must fail
    for point, _, level in MP_CELLS[cell]:
        series = table[point]
        want = [level[1] + shift if level[0] == "flat" else level[1] * x + level[2] + shift for x in sizes]
        ok = series == want
        print(f"m4-mp {name} {point} warm hitn by X={sizes}: {series} want {level} = {want} {'ok' if ok else 'MISSED'}")
        bad += not ok
    print(f"m4-mp {name} bad={bad}")
    return 1 if bad else 0

def main(argv: list[str]) -> int:
    global PLANT, PROFILE
    args = list(argv)
    path = ""
    hist_path = ""
    for flag in ("--profile", "--hist-symbols"):
        if flag in args:
            i = args.index(flag)
            if i + 1 >= len(args) or (flag == "--profile" and args[i + 1] not in PROFILES):
                print(__doc__, file=sys.stderr)
                return 2
            if flag == "--profile":
                PROFILE = args[i + 1]
            else:
                hist_path = args[i + 1]
            del args[i:i + 2]
    if "--plant" in args:
        i = args.index("--plant")
        if i + 1 >= len(args) or args[i + 1] not in PLANTS:
            print(__doc__, file=sys.stderr)
            return 2
        PLANT = args[i + 1]
        del args[i:i + 2]
    if "--symbols" in args:
        i = args.index("--symbols")
        if i + 1 >= len(args):
            print(__doc__, file=sys.stderr)
            return 2
        path = args[i + 1]
        del args[i:i + 2]
    expect = "flat"
    if "--expect" in args:
        i = args.index("--expect")
        expect = args[i + 1] if i + 1 < len(args) else ""
        del args[i:i + 2]
    try:
        roles_all, traces = role_map(path)
    except SystemExit as e:
        print(e, file=sys.stderr)
        return 2
    exact = expect.startswith("exact=") and expect[6:].isdigit()
    if args[:1] == ["hist"]:
        if len(args) != 5 or args[1] not in ("f1", "f2") or not args[2].isdigit() or path:
            print(__doc__, file=sys.stderr)
            return 2
        identity(args[3], args[4])
        print(f"m4 hist map={hp.sha(hist_path) if hist_path else 'stock'} profile={PROFILE}", flush=True)
        return hist(args[1], int(args[2]), args[3], args[4], hist_path)
    if args[:1] == ["mp"] and len(args) == 6 and (args[1], args[2], args[3]) in MP_CELLS:
        sizes = [int(v) for v in args[4].split(",")] if all(v.isdigit() for v in args[4].split(",")) else []
        if len(sizes) >= 2 and all(a < b for a, b in zip(sizes, sizes[1:], strict=False)):
            identity(args[5])
            return mp((args[1], args[2], args[3]), sizes, args[5])
        print(__doc__, file=sys.stderr)
        return 2
    if args[:1] == ["rp"] and len(args) >= 4 and args[1] in RP_REGIONS and (expect in ("flat", "grow") or exact):
        sizes = [int(v) for v in args[2].split(",")] if all(v.isdigit() for v in args[2].split(",")) else []
        if (len(sizes) >= 2 and all(a < b for a, b in zip(sizes, sizes[1:], strict=False))
                and len(args) - 4 == RP_ARITY[args[1]] and (args[1] != "n3s" or args[3] in ("a", "b"))):
            identity(args[-1])
            return rp(args[1], sizes, args[3:-1], args[-1], expect)
        print(__doc__, file=sys.stderr)
        return 2
    if args[:1] == ["grade-log"] and len(args) == 4 and args[1] in SHAPES and args[2].isdigit():
        return grade_log(args[1], int(args[2]), args[3])
    if args[:1] == ["fire"] and len(args) == 6 and args[1] in SHAPES and args[2].isdigit():
        identity(args[3], args[4])
        return fire(args[1], int(args[2]), args[3], args[4], args[5])
    if len(args) == 3 and args[0] == "census" and args[1] in SHAPES:
        identity(args[2])
        return census(args[1], args[2], roles_all[args[1]])
    if len(args) != 5 or args[1] not in SHAPES:
        print(__doc__, file=sys.stderr)
        return 2
    mode, name, xs, driver, blind = args
    roles, trace = roles_all[name], traces.get(name, {})
    grid = [int(v) for v in xs.split(",")] if all(v.isdigit() for v in xs.split(",")) else []
    if not grid or (mode not in ("sweep", "countsweep") and len(grid) != 1):
        print(__doc__, file=sys.stderr)
        return 2
    if mode in ("run", "repeat", "sweep") and not trace:
        print(f"m4-probe: no registered {name} trace (record it with count)", file=sys.stderr)
        return 2
    identity(driver, blind)
    if mode == "tby":
        return tby(grid[0], driver, blind)
    if mode == "dry":
        shape = SHAPES[name]
        ctx = hp.Ctx(blind)
        with ctx.transport.Harness(Path(driver), timeout=7200.0).session(shape.backend) as session:
            fx = Fx(ctx, session, shape.config(grid[0]))
            start = time.monotonic()
            measured = shape.build(fx, grid[0])
            print(f"m4 {name} X={grid[0]} setup={time.monotonic() - start:.1f}s {hp.vector(fx)}", flush=True)
            header = session.send({"op": "batch", "commands": measured}).header
        got = tags(header) if header.get("decision") == "ok" else [f"batch:{header.get('decision')}:{header.get('error')}"]
        want = shape.want(grid[0]) if callable(shape.want) else shape.want
        print(f"m4 {name} X={grid[0]} dry tags={got} want={want} "
              f"digests setup={fx.digest.hexdigest()} reply={hashlib.sha256(hp.canon(header)).hexdigest()}")
        return 0 if got == want else 1
    if mode == "fixture":
        shape = SHAPES[name]
        ctx = hp.Ctx(blind)
        with ctx.transport.Harness(Path(driver), timeout=7200.0).session(shape.backend) as session:
            fx = Fx(ctx, session, shape.config(grid[0]))
            start = time.monotonic()
            shape.build(fx, grid[0])
            print(f"m4 {name} X={grid[0]} setup={time.monotonic() - start:.1f}s {hp.vector(fx)}")
        return 0
    if mode == "count":
        return count(name, grid[0], driver, blind, roles)
    if mode == "run":
        return 0 if run_once(name, grid[0], driver, blind, roles, trace)[0] else 1
    if mode == "repeat":
        return repeat(name, grid[0], driver, blind, roles, trace)
    if mode == "sweep" and len(grid) >= 2 and all(a < b for a, b in zip(grid, grid[1:], strict=False)):
        return sweep(name, grid, driver, blind, roles, trace)
    if mode == "countsweep" and len(grid) >= 2 and all(a < b for a, b in zip(grid, grid[1:], strict=False)):
        return countsweep(name, grid, driver, blind, roles)
    print(__doc__, file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
