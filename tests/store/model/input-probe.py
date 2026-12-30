#!/usr/bin/env python3
"""E-A40 C2 native controls for the μ input charge (`FvapiRef/Store/CostInput.lean`; vflab: sudo bpftrace; run
from the repo root). The blind suite's `TestsU4` comes from BLIND_DIR by path; PROBE = exe
`fvapi-store-input-probe`; the observer = `fresh-observe.py`. argv: DRIVER BLIND_DIR PROBE OUT_DIR MODE …:
  frame FORM K S BACKEND — one batch on a default profile (FORM created: K requests with S-char statements;
    retained: the blind `retained_command` shape; noop), the observer (region `decode`) attached by pid before
    the frame. An idle driver already sits inside `readFrame`, so row #0 = the frame header's decode. M1:
    fresh_ret(#0) ≤ the probe's decode bound; for created S = 65,536 the plant (a string = its characters,
    no object) must fall below fresh_ret. M3: the probe's input charge parts + `DevBudget.retainedBytes` on the recorded
    staged objects + header (genesis selected: exact for a session's first batch).
  shapes BACKEND — M1 over decoded shapes sent as staged record attachments (the same `Json.decode`; the
    driver answers an error and continues): row #1 of each window (row #0 = the stage frame's own header) ≤
    the probe's `value` bound; a valid blob stage follows each shape (`stage` raises unless ok). Shapes =
    canonical bytes, `u-escapes` excepted (backslash-u escapes incl. a surrogate pair).
  stage BACKEND — M2: fresh sessions staging N ∈ {64, 128} distinct blobs of m ∈ {1,024, 8,192} bytes under
    the observer (region = the driver's `stage` op; G = FINAL live): G(128, m) − G(64, m) ≤ 64 · sourceHeld m + n₀ · treeNode, n₀ =
    the genesis objects + the World's 2 staged blobs; the plant (sourceHeld m = m bytes) must fall below.
`--plant` grades every M1 row against its plant (a string = its characters alone) and M2 against
`sourceHeld m = m`: rc 1 + FAIL lines on `frame created 2 65536` + `stage` (the firing record).
rc 1 on a failed check, a silent required plant, a missing row or a fail-closed observer finding."""

from __future__ import annotations

import importlib
import importlib.util
import json
import subprocess
import sys
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("fresh_observe", HERE / "fresh-observe.py")
assert spec is not None and spec.loader is not None
observe = importlib.util.module_from_spec(spec)
spec.loader.exec_module(observe)
DECODE = ("decode", "lp_fvapi_Fvapi_Json_decode")
STAGE = "lp_fvapi___private_Fvapi_Store_DevRuntime_0__Fvapi_Store_DevRuntime_stage"
SERVE = "_DevRuntime_serve___at___"  # the pure + model backends' step: the native one has a `stage` of its own
SHAPES: dict[str, Any] = {
    "short-strings": {"s": ["ab"] * 1000},
    "escapes": {"e": ["line\nbreak", "tab\there", 'quote"q', "back\\slash", "é", "日本", "😀"] * 64},
    "big-ints": {"i": [2**31, 2**31 + 7, 2**32 + 1, 2**53 - 1, -(2**31) - 1, -(2**53 - 1), 0, 1, -1] * 64},
    "null-bool": {"b": [True, False] * 500, "n": [None] * 1000},
    "empty": {"a": [[]] * 100, "o": [{}] * 100},
    "members": {f"k{i:04d}": i for i in range(1000)},
    "mixed": {"m": [{"k": [1, "a", None, True, {"z": []}]} for _ in range(100)]},
    # Not canonical: `canonical` writes non-ASCII raw ⇒ `ensure_ascii` gives the `\u00e9` + surrogate-pair paths.
    "u-escapes": json.dumps({"u": ["é", "😀", "aé😀b", "\u0001"] * 64}, ensure_ascii=True,
                            separators=(",", ":")).encode(),
}


class Suite:
    """The blind suite's pieces, by path."""

    def __init__(self, blind: str) -> None:
        sys.path.insert(0, blind)
        model = importlib.import_module("TestsU4.model")
        oracle = importlib.import_module("TestsU4.oracle")
        self.world = model.World
        self.configure = oracle.configure
        self.canonical = oracle.canonical
        self.id128 = oracle.id128
        self.founder = oracle.FOUNDER
        self.store_id = oracle.STORE_ID
        transport = importlib.import_module("TestsU4.transport")
        self.harness = transport.Harness
        self.frame = transport.frame


class Recording:
    """A session that records every staged object (kind, bytes) in order; the rest delegates."""

    def __init__(self, session: Any) -> None:
        self.session = session
        self.staged: list[tuple[str, bytes]] = []

    def stage(self, data: bytes, kind: str | None = None) -> Any:
        self.staged.append((kind or "blob", data))
        return self.session.stage(data, kind)

    def __getattr__(self, name: str) -> Any:
        return getattr(self.session, name)


def probe(exe: str, *args: str) -> dict[str, str]:
    """The probe's `head key=value …` lines as `head.key` → value."""
    out = subprocess.run([exe, *args], capture_output=True, text=True, check=True).stdout
    fields: dict[str, str] = {}
    for line in out.splitlines():
        head, *items = line.split()
        for item in items:
            key, _, value = item.partition("=")
            fields[f"{head}.{key}"] = value
    return fields


def decode_row(text: str, index: int) -> int | None:
    found, _ = observe.rows(text)
    hits = [r for r in found if r[0] == "decode" and r[1] == index]
    return hits[0][2] if len(hits) == 1 else None


def check(label: str, got: int | None, facts: dict[str, str], plant_required: bool, planted: bool) -> list[str]:
    if got is None:
        return [f"{label}: decode row missing"]
    bound, plant = int(facts["decode.bound"]), int(facts["decode.plant"])
    limit = plant if planted else bound
    fires = got > plant
    print(f"M1 {label} fresh_ret={got} bound={bound} plant={plant} {'PASS' if got <= limit else 'FAIL'} "
          f"plant={'fires' if fires else 'silent'}{' (graded on plant)' if planted else ''}", flush=True)
    bad = [f"{label}: fresh_ret {got} > {'plant' if planted else 'bound'} {limit}"] if got > limit else []
    return bad + ([f"{label}: plant silent ({plant} >= {got})"] if plant_required and not fires and not planted
                  else [])


def header_bytes(suite: Suite, request: dict[str, Any]) -> bytes:
    """The header bytes `Session.send` writes: its own `frame`, length prefix parsed off."""
    data = suite.frame(request)
    length, rest = data.split(b"\n", 1)
    assert rest[int(length):] == b"0\n", "batch frame carries no attachments"
    return rest[:int(length)]


def frame_mode(suite: Suite, driver: str, probe_exe: str, out_dir: Path, form: str, k: int, s: int,
               backend: str, planted: bool) -> list[str]:
    work = out_dir / f"frame-{form}-{k}-{s}-{backend}"
    objects = work / "objects"
    objects.mkdir(parents=True, exist_ok=True)
    out = str(work / "observe.out")
    bad: list[str] = []
    configuration = suite.configure()
    with suite.harness(Path(driver), timeout=3600.0).session(backend) as session:
        recording = Recording(session)
        w = suite.world(recording, configuration=configuration)
        if form == "noop":
            commands = [{"type": "noop", "caller_id": suite.founder}]
        elif form == "retained":
            commands = [w.request(statement="x" * s, idempotency_key="retained-repeat") for _ in range(k)]
        else:
            commands = [w.request(statement="x" * s) for _ in range(k)]
        request = {"op": "batch", "commands": commands}
        (work / "header.json").write_bytes(header_bytes(suite, request))
        for i, (kind, data) in enumerate(recording.staged):
            (objects / f"{i:04d}.{kind}").write_bytes(data)
        proc, probes = observe.attach(session.process.pid, str(Path(driver).resolve()), [DECODE], out)
        reply = session.send(request)
        text, problems = observe.detach(proc, out, probes)
        if reply.header.get("decision") != "ok":
            bad.append(f"batch decision {reply.header.get('decision')}")
    bad += problems + observe.findings(text)
    facts = probe(probe_exe, "batch", suite.founder, suite.store_id, str(configuration["clock_ms"]),
                  str(work / "header.json"), str(objects))
    label = f"frame {form} K={k} S={s} {backend}"
    bad += check(label, decode_row(text, 0), facts, form == "created" and s == 65536, planted)
    print(f"M3 {label} " + " ".join(f"{key}={facts[key]}" for key in sorted(facts) if key.startswith(
        ("input.", "legacy."))), flush=True)
    return bad


def shapes_mode(suite: Suite, driver: str, probe_exe: str, out_dir: Path, backend: str,
                planted: bool) -> list[str]:
    work = out_dir / f"shapes-{backend}"
    work.mkdir(parents=True, exist_ok=True)
    bad: list[str] = []
    with suite.harness(Path(driver), timeout=3600.0).session(backend) as session:
        suite.world(session, configuration=suite.configure())
        for number, (name, shape) in enumerate(SHAPES.items()):
            data = shape if isinstance(shape, bytes) else suite.canonical(shape)
            (work / f"{name}.json").write_bytes(data)
            out = str(work / f"{name}.out")
            ident = suite.id128(700000 + number)
            proc, probes = observe.attach(session.process.pid, str(Path(driver).resolve()), [DECODE], out)
            reply = session.send({"op": "stage", "class": "record", "kind": "request-content", "id": ident},
                                 [(ident, data)])
            text, problems = observe.detach(proc, out, probes)
            bad += [f"shape {name}: {p}" for p in problems + observe.findings(text)]
            if reply.header.get("decision") != "error":
                bad.append(f"shape {name}: decision {reply.header.get('decision')} (want error)")
            facts = probe(probe_exe, "value", str(work / f"{name}.json"))
            bad += check(f"shape {name} ({len(data)} B)", decode_row(text, 1), facts, False, planted)
            session.stage(b"c2 survives " + name.encode())
    return bad


def stage_mode(suite: Suite, driver: str, probe_exe: str, out_dir: Path, backend: str,
               planted: bool) -> list[str]:
    work = out_dir / f"stage-{backend}"
    work.mkdir(parents=True, exist_ok=True)
    bad: list[str] = []
    configuration = suite.configure()
    genesis = probe(probe_exe, "genesis", suite.founder, suite.store_id, str(configuration["clock_ms"]))
    n0 = int(genesis["genesis.selected"]) + 2
    g: dict[tuple[int, int], int] = {}
    for m in (1024, 8192):
        for n in (64, 128):
            out = str(work / f"n{n}-m{m}.out")
            with suite.harness(Path(driver), timeout=3600.0).session(backend) as session:
                suite.world(session, configuration=configuration)
                exe = str(Path(driver).resolve())
                region = ("stage", observe.compiled(exe, STAGE, SERVE))
                proc, probes = observe.attach(session.process.pid, exe, [region], out)
                for i in range(n):
                    session.stage(i.to_bytes(4, "big") * (m // 4))
                text, problems = observe.detach(proc, out, probes)
            bad += [f"stage n={n} m={m}: {p}" for p in problems + observe.findings(text)]
            found, final = observe.rows(text)
            g[(n, m)] = final["live"] if final else 0
            rets = [r[2] for r in found if r[0] == "stage"]
            if len(rets) != n:
                bad.append(f"stage n={n} m={m}: {len(rets)} stage rows (want {n})")
            print(f"M2 n={n} m={m} G={g[(n, m)]} stage_rows={len(rets)} "
                  f"fresh_ret_mean={sum(rets) // max(len(rets), 1)}", flush=True)
    for m in (1024, 8192):
        source = probe(probe_exe, "source", str(m))
        held, node = int(source["source.held"]), int(source["source.node"])
        diff = g[(128, m)] - g[(64, m)]
        bound, plant = 64 * held + n0 * node, 64 * m + n0 * node
        limit = plant if planted else bound
        print(f"M2 m={m} G128-G64={diff} bound={bound} plant={plant} n0={n0} "
              f"{'PASS' if diff <= limit else 'FAIL'} plant={'fires' if diff > plant else 'silent'}"
              f"{' (graded on plant)' if planted else ''}", flush=True)
        if diff > limit:
            bad.append(f"stage m={m}: G128-G64 {diff} > {'plant' if planted else 'bound'} {limit}")
        if diff <= plant and not planted:
            bad.append(f"stage m={m}: plant silent ({plant} >= {diff})")
    slope = ((g[(128, 8192)] - g[(64, 8192)]) - (g[(128, 1024)] - g[(64, 1024)])) / (64 * 7168)
    print(f"M2 slope={slope:.4f} B/byte (List UInt8 cell = 24)", flush=True)
    return bad


def main(argv: list[str]) -> int:
    planted = "--plant" in argv
    argv = [arg for arg in argv if arg != "--plant"]
    if len(argv) < 5:
        print(__doc__, file=sys.stderr)
        return 2
    driver, blind, probe_exe, out, mode, *rest = argv
    suite = Suite(blind)
    out_dir = Path(out)
    if mode == "frame" and len(rest) == 4:
        bad = frame_mode(suite, driver, probe_exe, out_dir, rest[0], int(rest[1]), int(rest[2]), rest[3],
                         planted)
    elif mode == "shapes" and len(rest) == 1:
        bad = shapes_mode(suite, driver, probe_exe, out_dir, rest[0], planted)
    elif mode == "stage" and len(rest) == 1:
        bad = stage_mode(suite, driver, probe_exe, out_dir, rest[0], planted)
    else:
        print(__doc__, file=sys.stderr)
        return 2
    for line in bad:
        print(f"input-probe: FAIL {line}")
    print(f"input-probe: mode={mode}{' planted' if planted else ''} failures={len(bad)}")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
