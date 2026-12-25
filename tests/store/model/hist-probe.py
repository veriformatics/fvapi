#!/usr/bin/env python3
"""Tier B G2-M-D: the history no-copy probe over the dev driver's MODEL batch (vflab: sudo bpftrace through
fresh-observe.py; run from the repo root; the blind suite's TestsU4 comes from BLIND by path).
Fixtures (setup before attach; replay-built through the driver, so reachable by construction):
  f1 H = 1 created request + (H - 1) idempotent replays in batches of 1,024 (the batch schema cap): audits +
    authority = H, one row;
  f2 H = H misses over 10 key groups in cycles: one batch of 100 misses (10 rounds x 10 groups, serial basis), then
    one batch declining every group's open row (a fresh row next cycle); H in 100..300 by 100 (the dev model
    backend stops a session `known_not_committed` past ~300 misses: 400, 500 + 700 observed).
Measured request = ONE model batch of two misses (a path every arm converts): f1 = a new row (key f1-a) + a
same-batch miss coalescing into it; f2 = group-0's miss coalescing into its open row + a fresh key's new row. The
first miss suspends for entropy: its guards, coalescing read + id set run while the program is constructed, the
rest in the forecast and again in the real run.
Graded program = three SUB windows over PARENT (the model batch handler), opened at START = call:PROGRAM (before
construction): A = CHECK ret:WRITER (4 = 2 misses x forecast + real), B = CHECK ret:FORECAST, C = CHECK ret:EVAL;
SUB = WRITER, READER, ALLOC. Verdict = no observer finding or problem + both misses replied with the shape's effects
(f1: new + coalescing into that row; f2: coalescing + a new row) + c8b-probe.py's complete-trace grade (every C/W
line parsed, no orphan row, one closed episode per window, checks = its rows, k = 0..n-1, restarts 0) with each
row's subn = the registered trace (count mode records it).
Modes:
  census DRIVER [--symbols FILE] — nm presence + objdump call sites of every role (rc 1 on an absent one);
  fixture SHAPE H DRIVER BLIND — build the fixture; family counters, tape draws, setup seconds (no observer);
  count SHAPE H DRIVER BLIND [--symbols FILE] — the trace shape on fresh identical sessions: the graded program
    (its subn per row = the trace to register), phases (E = CHECK call:FORECAST, F = ret:FORECAST, R = ret:EVAL:
    eager = E, forecast = F - E, real = R - F), one window per role (CHECK ret:EVAL, SUB = that role alone) and,
    where the map names them, SEAL (descriptive) + FORBID; each program prints its raw observer text (`count LABEL
    raw LINE`) + gets the complete-trace grade without value predicates (count registers the values); rc 1 unless
    that grade passes, writer = 4, reader >= 3 + alloc >= 3 (each miss reads + allocates in every pass it runs), the
    roles sum to the graded C row's subn and FORBID stays 0;
  run SHAPE H DRIVER BLIND [--symbols FILE] — build, attach, send the measured batch: rows, identities, verdict;
  repeat SHAPE H DRIVER BLIND [--symbols FILE] — `run` twice: rc 0 iff both pass with equal setup + reply digests
    (normalized: `*_ms` keys dropped) and equal C/W rows (the fixture is deterministic across sessions);
  sweep SHAPE H1,H2,... DRIVER BLIND --expect flat|grow [--symbols FILE] — `run` per H (a grid = >= 2 sizes,
    strictly increasing: one point is trivially flat); per window + CHECK the tagged (sub, subp, suba): flat =
    identical across H, grow = suba strictly increasing (the lists' red baseline); a failed or incomplete cell
    stays in the table (None) and counts;
  reader PROBE N1,N2,... TARGET REGIONS --expect flat|grow — G2-M-R: PROBE (`fvapi-store-hist-reader-probe` or an
    arm's build of it) per N under `fresh-observe.py` regions (TARGET oldest | newest | absent; REGIONS = a comma
    list of coalesce, member, latest, prefix, extend); each region is called twice, the warm (second) call's
    (live at return, peak, alloc) graded per region: flat = identical across N, grow = alloc strictly increasing.
--symbols FILE = JSON with the keys parent, program, forecast, eval, writer, reader, alloc (an arm's symbols; default
= the stock driver's; reader + alloc may each be a list = every compiled entry of the role, e.g. a function + the boxed
wrapper its closures call when the C compiler inlined the body into that wrapper) + optional seal (a symbol), forbid
(symbols the measured request must never enter: the conversions to the logical lists) and trace ({"f1"|"f2":
{"A"|"B"|"C": [subn per row]}}; run, repeat + sweep need the shape's trace). Each mode prints the identities (driver,
harness, observer, grader, blind tree).
rc 0 = pass, 1 = a finding, missing symbol, incomplete trace or failed expectation, 2 = usage."""

from __future__ import annotations

import hashlib
import importlib
import importlib.util
import json
import os
import subprocess
import sys
import tempfile
import time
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
grader = _load("c8b_probe", "c8b-probe.py")

D = "lp_fvapi___private_Fvapi_Store_DevRuntime_0__Fvapi_Store_DevRuntime_"
ROLES = ("parent", "program", "forecast", "eval", "writer", "reader", "alloc")
STOCK: dict[str, Any] = {
    "parent": D + "modelBatch", "program": D + "batchEvaluation",
    "forecast": "lp_fvapi_Fvapi_Store_DevRuntime_forecast",
    "eval": "lp_fvapi_Fvapi_Store_DevRuntime_ModelOps_driveEvaluation", "writer": "lp_fvapi_Fvapi_Store_extend",
    "reader": "lp_fvapi_Fvapi_Store_coalescingRow", "alloc": "lp_fvapi_Fvapi_Store_allocatedIds",
    "seal": "lp_fvapi_Fvapi_Store_sealBatchMemo",
    "trace": {"f1": {"A": [5, 10, 12, 17], "B": [10], "C": [17]}, "f2": {"A": [5, 10, 12, 17], "B": [10], "C": [17]}}}
WANT = {"A": 4, "B": 1, "C": 1}
WANT_EFFECTS = {"f1": ["new", "coalesce"], "f2": ["coalesce", "new"]}
GROUPS, ROUNDS, BATCH, TAPE, SETUP_CAP = 10, 10, 1024, 1024, 600.0
KEY = "tierb-history"


def names(value: Any) -> tuple[str, ...]:
    """A role's compiled entry symbols: one name, or a list (reader + alloc)."""
    return (value,) if isinstance(value, str) else tuple(value)


def symbols(path: str) -> dict[str, Any]:
    if not path:
        return json.loads(json.dumps(STOCK))
    table = json.loads(Path(path).read_text())
    listed = all(isinstance(table.get(r), str) or (isinstance(table.get(r), list) and table[r] and all(
        isinstance(s, str) for s in table[r])) for r in ("reader", "alloc"))
    if not set(ROLES) <= set(table) <= {*ROLES, "seal", "forbid", "trace"} or not listed or not all(
            isinstance(table[r], str) for r in ROLES if r not in ("reader", "alloc")) or not isinstance(
            table.get("seal", ""), str) or not all(isinstance(s, str) for s in table.get("forbid", [])):
        raise SystemExit(f"--symbols: keys {list(ROLES)} (symbols; reader + alloc may be lists) + optional seal, "
                         "forbid (a list), trace")
    return table


def norm(x: Any) -> Any:
    if isinstance(x, dict):
        return {k: norm(v) for k, v in x.items() if not k.endswith("_ms")}
    return [norm(v) for v in x] if isinstance(x, list) else x


def canon(x: Any) -> bytes:
    return json.dumps(norm(x), sort_keys=True, separators=(",", ":")).encode()


def sha(path: str | Path) -> str:
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def blind_tree(blind: str) -> str:
    """= c8b-graded.sh `blind`: sha256 of the C-sorted `sha256sum` listing of BLIND's regular *.py files."""
    files = [f"{root}/{n}" for root, _, names in os.walk(blind) for n in names if n.endswith(".py")]
    files = [p for p in files if os.path.isfile(p) and not os.path.islink(p)]
    return hashlib.sha256("".join(f"{sha(p)}  {p}\n" for p in sorted(files, key=os.fsencode)).encode()).hexdigest()


def identity(exe: str, blind: str = "") -> None:
    print(f"hist identity exe={sha(exe)} harness={sha(__file__)} observer={sha(HERE / 'fresh-observe.py')} "
          f"grader={sha(HERE / 'c8b-probe.py')}" + (f" blind={blind_tree(blind)}" if blind else ""))


def window(sym: dict[str, Any], name: str, check: str, subs: tuple[str, ...]) -> Any:
    return (name, sym["parent"], f"call:{sym['program']}", check, subs)


def graded(sym: dict[str, Any]) -> list[Any]:
    subs = (sym["writer"], *names(sym["reader"]), *names(sym["alloc"]))
    return [window(sym, "A", f"ret:{sym['writer']}", subs), window(sym, "B", f"ret:{sym['forecast']}", subs),
            window(sym, "C", f"ret:{sym['eval']}", subs)]


def counted(sym: dict[str, Any]) -> list[tuple[str, list[Any]]]:
    """Count mode's programs (<= 3 SUB windows each: the driver's load budget, `.claude/rules/observer.md`)."""
    subs, end = (sym["writer"], *names(sym["reader"]), *names(sym["alloc"])), f"ret:{sym['eval']}"
    progs = [("graded", graded(sym)),
             ("phases", [window(sym, "E", f"call:{sym['forecast']}", subs),
                         window(sym, "F", f"ret:{sym['forecast']}", subs), window(sym, "R", end, subs)]),
             ("roles", [window(sym, r, end, names(sym[r])) for r in ("writer", "reader", "alloc")])]
    extra = ([window(sym, "seal", end, (sym["seal"],))] if sym.get("seal") else []) + (
        [window(sym, "forbid", end, tuple(sym["forbid"]))] if sym.get("forbid") else [])
    return progs + ([("extra", extra)] if extra else [])


class Ctx:
    """The blind harness modules (TestsU4 from BLIND)."""

    def __init__(self, blind: str) -> None:
        sys.path.insert(0, blind)
        self.model = importlib.import_module("TestsU4.model")
        self.oracle = importlib.import_module("TestsU4.oracle")
        self.transport = importlib.import_module("TestsU4.transport")


class Fixture:
    """A session's World used for its command builders alone: batches go straight to the driver (the oracle's
    per-allocation id set is O(H) per command), the basis follows each reply's snapshot."""

    def __init__(self, ctx: Ctx, session: Any) -> None:
        big = ctx.oracle.MAX
        config = ctx.oracle.configure(queue_retained_bytes=big, batch_retained_bytes=big, queue_reply_bytes=big,
                                      reply_bytes=big, tail_bytes=big, batch_commands=BATCH, queue_commands=BATCH)
        self.session = session
        self.w = ctx.model.World(session, configuration=config)
        self.basis: dict[str, Any] = self.w.state.basis()
        self.snapshot: dict[str, Any] = {}
        self.rows: dict[int, tuple[str, int]] = {}
        self.created = 0
        self.digest = hashlib.sha256()

    def batch(self, commands: list[dict[str, Any]]) -> list[dict[str, Any]]:
        header = self.session.send({"op": "batch", "commands": commands}).header
        if header.get("decision") != "ok":
            raise SystemExit(f"hist-probe: setup batch refused: {header}")
        result = header["result"]
        self.digest.update(canon(result))
        snap = result["snapshot"]
        self.snapshot = snap
        self.basis = {"store_id": snap["store_id"], "generation": snap["generation"],
                      "operation": snap["last_operation"], "decision_operation": snap["last_operation"],
                      "catalog_revision": snap["catalog_revision"]}
        return result["results"]

    def miss(self, group: str, position: int = 0) -> dict[str, Any]:
        """A miss at serial POSITION of its batch: the basis names the operation that precedes it (each earlier
        command of the batch advances one operation; the blind case C03 same-batch serial basis)."""
        basis = {**self.basis, "decision_operation": self.basis["decision_operation"] + position}
        return self.w.miss({"spec_id": group}, basis=basis)

    def ok(self, results: list[dict[str, Any]], where: str) -> list[dict[str, Any]]:
        bad = [r for r in results if "result" not in r]
        if bad:
            raise SystemExit(f"hist-probe: {where}: command error {bad[0]}")
        return [r["result"] for r in results]


def build(shape: str, h: int, fx: Fixture) -> list[dict[str, Any]]:
    """Setup through the driver; returns the measured batch's two commands."""
    if shape == "f1":
        request = fx.w.request(statement="tier-b history fixture", idempotency_key=KEY)
        left = h
        while left > 0:
            n = min(BATCH, left)
            tags = [r["tag"] for r in fx.ok(fx.batch([request] * n), "f1 setup")]
            fx.created += tags[0] == "created"
            left -= n
        return [fx.miss("f1-a"), fx.miss("f1-a", 1)]
    if shape == "f2":
        cycle = GROUPS * ROUNDS
        if h % cycle or not 0 < h <= 300:
            raise SystemExit(f"hist-probe: f2 H must be a multiple of {cycle} in {cycle}..300")
        for c in range(h // cycle):
            misses = [fx.miss(f"group-{j % GROUPS}", j) for j in range(cycle)]
            for j, result in enumerate(fx.ok(fx.batch(misses), "f2 misses")):
                row = result["row"]["payload"]
                fx.created += row["revision"] == 1
                fx.rows[j % GROUPS] = (row["id"], row["revision"])
            if c + 1 < h // cycle:
                closes = [fx.w.update(fx.rows[g][0], action="decline", state="declined", reason="closed",
                                      expected_revision=fx.rows[g][1]) for g in range(GROUPS)]
                fx.ok(fx.batch(closes), "f2 declines")
        return [fx.miss("group-0"), fx.miss("measured-new", 1)]
    raise SystemExit(f"hist-probe: unknown shape {shape}")


def vector(fx: Fixture) -> str:
    s = fx.snapshot
    draws = (s.get("last_answer") or 0) + fx.created + 3
    return (f"authority={s.get('last_operation')} audits={s.get('last_request')} answers={s.get('last_answer')} "
            f"revisions={s.get('last_change_seq')} rows_created={fx.created} generation={s.get('generation')} "
            f"tape>={draws}/{TAPE}")


def outcome(header: dict[str, Any]) -> tuple[bool, str]:
    if header.get("decision") != "ok":
        return False, f"{header.get('decision')}:{header.get('error')}"
    results = header["result"]["results"]
    tags = [((r.get("result") or {}).get("tag") or r.get("error")) for r in results]
    return len(results) == 2 and all("result" in r for r in results), f"ok:tags={tags}"


def effects(header: dict[str, Any]) -> list[tuple[str, Any]]:
    """Per measured miss: new (row revision 1) | coalesce, + its row id."""
    rows = [((r.get("result") or {}).get("row") or {}).get("payload") or {} for r in header["result"]["results"]]
    return [("new" if row.get("revision") == 1 else "coalesce", row.get("id")) for row in rows]


Obs = tuple[str, list[str], str, str]


def observed(shape: str, h: int, driver: str, blind: str, wins: list[Any]) -> Obs:
    """One fresh session: build SHAPE H, attach WINS, send the measured batch → (observer text, problems,
    outcome, digests)."""
    ctx = Ctx(blind)
    exe = str(Path(driver).resolve())
    problems: list[str] = []
    with ctx.transport.Harness(Path(driver), timeout=7200.0).session("model") as session:
        fx = Fixture(ctx, session)
        start = time.monotonic()
        measured = build(shape, h, fx)
        setup = time.monotonic() - start
        print(f"hist {shape} H={h} setup={setup:.1f}s {vector(fx)}")
        if setup > SETUP_CAP:
            problems.append(f"setup {setup:.0f}s past the {SETUP_CAP:.0f}s cap")
        with tempfile.TemporaryDirectory(prefix="hist-probe.") as work:
            out = str(Path(work) / "w.out")
            proc, probes = observe.attach(session.process.pid, exe, [], out, "lean", "", wins)
            begin = time.monotonic()
            header = session.send({"op": "batch", "commands": measured}).header
            took = time.monotonic() - begin
            text, more = observe.detach(proc, out, probes)
    replied, said = outcome(header)
    digests = f"setup={fx.digest.hexdigest()} reply={hashlib.sha256(canon(header)).hexdigest()}"
    got = effects(header) if replied else []
    print(f"hist {shape} H={h} measured={took:.2f}s outcome={said} effects={[k for k, _ in got]} digests {digests}")
    problems += more + observe.findings(text)
    if not replied:
        problems.append(f"measured batch: {said}")
    elif [k for k, _ in got] != WANT_EFFECTS[shape] or (got[0][1] == got[1][1]) != (shape == "f1"):
        problems.append(f"measured effects {got}, want {WANT_EFFECTS[shape]} (f1: one row, f2: two rows)")
    return text, problems, said, digests


Tagged = dict[tuple[str, int], tuple[int, int, int]]


def run_once(shape: str, h: int, driver: str, blind: str, sym: dict[str, Any]) -> tuple[bool, Tagged, Obs | None]:
    try:
        obs = observed(shape, h, driver, blind, graded(sym))
    except SystemExit as e:
        print(f"hist {shape} H={h} INCOMPLETE {e}")
        return False, {}, None
    text, problems = obs[0], list(obs[1])
    for line in text.splitlines():
        if line.startswith(("C ", "W ")):
            print(f"hist {shape} H={h} {line}")
    trace = sym["trace"][shape]
    expect = {name: [[{"subn": n} for n in trace[name]]] for name in WANT}
    problems += [msg for _, _, msg in grader.grade(list(WANT), text, expect, [])]
    problems += [f"window {name}: {len(trace[name])} registered rows, want {n}" for name, n in WANT.items()
                 if len(trace[name]) != n]
    checks, _ = observe.wrows(text)
    tagged = {(c.name, c.k): (c.sub or 0, c.subp or 0, c.suba or 0) for c in checks if c.name in WANT}
    for p in problems:
        print(f"hist {shape} H={h} PROBLEM {p}")
    print(f"hist {shape} H={h} verdict={'ok' if not problems else 'FAIL'}")
    return not problems, tagged, obs


def whole_trace(text: str, declared: list[str]) -> list[str]:
    """Count mode's complete-trace grade (design § 6 v2.2 V5): c8b-probe's `grade` with one episode per declared
    window and no value predicate (count mode registers the values) ⇒ malformed, orphan, episode, k, checks and
    restart findings; `hist-count-plants.py` fires each."""
    checks, _ = observe.wrows(text)
    whole: dict[str, list[list[dict[str, Any]]]] = {
        n: [[{} for c in checks if c.name == n and c.ep == 0]] for n in declared}
    return [msg for _, _, msg in grader.grade(declared, text, whole, [])]


def count(shape: str, h: int, driver: str, blind: str, sym: dict[str, Any]) -> int:
    bad, subn = 0, dict[tuple[str, str], list[int]]()
    for label, wins in counted(sym):
        try:
            text, problems, _, _ = observed(shape, h, driver, blind, wins)
        except SystemExit as e:
            print(f"hist {shape} H={h} count {label} INCOMPLETE {e}")
            bad += 1
            continue
        for line in text.splitlines():
            print(f"hist {shape} H={h} count {label} raw {line}")
        problems = [*problems, *whole_trace(text, [w[0] for w in wins])]
        checks, closes = observe.wrows(text)
        for name in [w[0] for w in wins]:
            cs = [c for c in checks if c.name == name]
            ws = [w for w in closes if w.name == name]
            state = (f"closed checks={ws[0].checks} restarts={ws[0].restarts}" if len(ws) == 1 and ws[0].checks
                     is not None else f"closes={[(w.ep, w.checks) for w in ws]}")
            print(f"hist {shape} H={h} count {label} {name} rows={len(cs)} subn={[c.subn for c in cs]} "
                  f"suba={[c.suba for c in cs]} subp={[c.subp for c in cs]} alloc={[c.alloc for c in cs]} {state}")
            subn[(label, name)] = [c.subn for c in cs]
            bad += not state.startswith("closed") or (ws[0].restarts or 0) > 0
        for p in problems:
            print(f"hist {shape} H={h} count {label} PROBLEM {p}")
        bad += len(problems)
    trace = {name: subn.get(("graded", name), []) for name in WANT}
    print(f"hist {shape} H={h} trace {json.dumps(trace)}")
    roles = {r: (subn.get(("roles", r)) or [-1])[-1] for r in ("writer", "reader", "alloc")}
    total = (trace["C"] or [-1])[-1]
    phases = [(subn.get(("phases", n)) or [-1])[-1] for n in ("E", "F", "R")]
    print(f"hist {shape} H={h} roles {roles} phases eager,forecast-end,real-end={phases}")
    checks = [("writer = 4", roles["writer"] == 4), ("reader >= 3", roles["reader"] >= 3),
              ("alloc >= 3", roles["alloc"] >= 3),
              ("roles sum = graded C", -1 not in roles.values() and sum(roles.values()) == total),
              ("phases R = graded C", phases[2] == total),
              ("A rows = 4", len(trace["A"]) == WANT["A"])]
    if sym.get("forbid"):
        checks.append(("forbid = 0", subn.get(("extra", "forbid")) == [0]))
    for what, held in checks:
        print(f"hist {shape} H={h} count {what}: {'ok' if held else 'FAIL'}")
        bad += not held
    print(f"hist {shape} H={h} count bad={bad}")
    return 1 if bad else 0


def repeat(shape: str, h: int, driver: str, blind: str, sym: dict[str, Any]) -> int:
    runs = [run_once(shape, h, driver, blind, sym) for _ in range(2)]
    bad = sum(1 for ok, _, _ in runs if not ok)
    obs = [o for _, _, o in runs if o is not None]
    if len(obs) == 2:
        rows = [[x for x in o[0].splitlines() if x.startswith(("C ", "W "))] for o in obs]
        for what, a, b in (("digests", obs[0][3], obs[1][3]), ("rows", rows[0], rows[1])):
            print(f"hist {shape} H={h} repeat {what} {'equal' if a == b else 'DIFF'}")
            bad += a != b
    print(f"hist {shape} H={h} repeat bad={bad}")
    return 1 if bad else 0


def sweep(shape: str, sizes: list[int], driver: str, blind: str, sym: dict[str, Any], expect: str) -> int:
    runs = [run_once(shape, h, driver, blind, sym) for h in sizes]
    bad = sum(1 for ok, _, _ in runs if not ok)
    keys = sorted(set().union(*(t.keys() for _, t, _ in runs)))
    for key in keys:
        series = [t.get(key) for _, t, _ in runs]
        print(f"hist {shape} {key[0]} k={key[1]} tagged(sub,subp,suba) by H={sizes}: {series}")
        if expect == "flat" and len(set(series)) != 1:
            print(f"hist {shape} {key[0]} k={key[1]} NOT-FLAT")
            bad += 1
        if expect == "grow" and not all(a is not None and b is not None and b[2] > a[2]
                                        for a, b in zip(series, series[1:], strict=False)):
            print(f"hist {shape} {key[0]} k={key[1]} NOT-GROWING")
            bad += 1
    print(f"hist {shape} sweep expect={expect} bad={bad}")
    return 1 if bad else 0


READERS = {"coalesce": "hist_rd_coalesce", "member": "hist_rd_member", "latest": "hist_rd_latest",
           "prefix": "hist_rd_prefix", "extend": "hist_rd_extend"}


def reader(probe: str, sizes: list[int], target: str, names: list[str], expect: str) -> int:
    exe = str(Path(probe).resolve())
    regions = [(name, READERS[name]) for name in names]
    bad = 0
    table: dict[str, list[tuple[int, int, int] | None]] = {name: [] for name in names}
    for n in sizes:
        with tempfile.TemporaryDirectory(prefix="hist-rd.") as work:
            out = str(Path(work) / "r.out")
            text, problems = observe.run(exe, regions, out, [exe, str(n), target, ",".join(names)])
        found, _ = observe.rows(text)
        problems = problems + observe.findings(text)
        for name in names:
            calls = [(r[2], r[3], r[4]) for r in found if r[0] == name]
            if len(calls) != 2:
                problems.append(f"region {name}: {len(calls)} calls, want 2 (cold + warm)")
            table[name].append(calls[1] if len(calls) == 2 else None)
            print(f"hist-rd N={n} {target} {name} cold,warm (live,peak,alloc)={calls}")
        for line in text.splitlines():
            if line.startswith("hist-rd:"):
                print(line)
        for p in problems:
            print(f"hist-rd N={n} PROBLEM {p}")
        bad += len(problems)
    for name, series in table.items():
        print(f"hist-rd {target} {name} warm (live,peak,alloc) by N={sizes}: {series}")
        if expect == "flat" and len(set(series)) != 1:
            print(f"hist-rd {target} {name} NOT-FLAT")
            bad += 1
        if expect == "grow" and not all(a is not None and b is not None and b[2] > a[2]
                                        for a, b in zip(series, series[1:], strict=False)):
            print(f"hist-rd {target} {name} NOT-GROWING")
            bad += 1
    print(f"hist-rd {target} expect={expect} bad={bad}")
    return 1 if bad else 0


def census(driver: str, sym: dict[str, Any]) -> int:
    exe = str(Path(driver).resolve())
    defined = set()
    for line in subprocess.run(["nm", "--defined-only", exe], capture_output=True, text=True,
                               check=True).stdout.splitlines():
        parts = line.split()
        if len(parts) == 3:
            defined.add(parts[2])
    named = [(r, s) for r in ROLES for s in names(sym[r])] + ([("seal", sym["seal"])] if sym.get("seal") else []) + [
        ("forbid", s) for s in sym.get("forbid", [])]
    bad = 0
    for role, name in named:
        present = name in defined
        print(f"census {role} {name} {'present' if present else 'MISSING'}")
        bad += not present
    lines = subprocess.run(["objdump", "-d", "--no-show-raw-insn", exe], capture_output=True, text=True,
                           check=True).stdout.splitlines()
    for role in ("program", "forecast", "eval", "writer", "reader", "alloc"):
        calls = sum(1 for line in lines for s in names(sym[role]) if line.rstrip().endswith(f"<{s}>")
                    and ("\tcall" in line or "\tjmp" in line))
        print(f"census {role} call|jmp sites={calls}")
        bad += calls == 0
    print(f"census missing={bad}")
    return 1 if bad else 0


def grid(text: str) -> list[int] | None:
    parts = text.split(",")
    if len(parts) < 2 or not all(p.isdigit() for p in parts):
        return None
    out = [int(p) for p in parts]
    return out if all(a < b for a, b in zip(out, out[1:], strict=False)) else None


def main(argv: list[str]) -> int:
    args = list(argv)
    opts: dict[str, str] = {}
    for flag in ("--symbols", "--expect"):
        if flag in args:
            i = args.index(flag)
            if i + 1 >= len(args):
                break
            opts[flag] = args[i + 1]
            del args[i:i + 2]
    sym = symbols(opts.get("--symbols", ""))
    mode = args[:1]
    if mode == ["census"] and len(args) == 2:
        identity(args[1])
        return census(args[1], sym)
    if mode == ["reader"] and len(args) == 5 and (sizes := grid(args[2])) and opts.get("--expect") in (
            "flat", "grow") and set(args[4].split(",")) <= set(READERS):
        identity(args[1])
        return reader(args[1], sizes, args[3], args[4].split(","), opts["--expect"])
    if len(args) != 5 or args[1] not in ("f1", "f2"):
        print(__doc__, file=sys.stderr)
        return 2
    shape, size, driver, blind = args[1:]
    if mode != ["count"] and mode != ["fixture"] and any(
            len(sym.get("trace", {}).get(shape, {}).get(n, [])) == 0 for n in WANT):
        print(f"hist-probe: no registered {shape} trace in the symbol map (record it with count)", file=sys.stderr)
        return 2
    identity(driver, blind)
    if mode == ["fixture"] and size.isdigit():
        ctx = Ctx(blind)
        with ctx.transport.Harness(Path(driver), timeout=7200.0).session("model") as session:
            fx = Fixture(ctx, session)
            start = time.monotonic()
            build(shape, int(size), fx)
            print(f"hist {shape} H={size} setup={time.monotonic() - start:.1f}s {vector(fx)}")
        return 0
    if mode == ["count"] and size.isdigit():
        return count(shape, int(size), driver, blind, sym)
    if mode == ["run"] and size.isdigit():
        return 0 if run_once(shape, int(size), driver, blind, sym)[0] else 1
    if mode == ["repeat"] and size.isdigit():
        return repeat(shape, int(size), driver, blind, sym)
    if mode == ["sweep"] and (sizes := grid(size)) and opts.get("--expect") in ("flat", "grow"):
        return sweep(shape, sizes, driver, blind, sym, opts["--expect"])
    print(__doc__, file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
