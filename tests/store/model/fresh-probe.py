#!/usr/bin/env python3
"""E-A40 C6 driver frame under `fresh-observe.py` (vflab: sudo bpftrace; run from the repo root): ONE `batch`
frame of K requests with an S-char statement on BACKEND (pure | model), default limits, the observer attached
by pid (readiness = its BEGIN line) + the RSS peak growth (clear_refs 5 resets VmHWM). REGIONS = one of
`fresh-regions-{a,b,c}.txt` (one BPF program each loads <= 10 regions). rc 1 on a fail-closed finding: probe
count, lost/failed/error text, a missing FINAL row, FINAL cross != 0 or any row with overlap != 0 (`findings`).
The blind suite's `TestsU4` (World, configure, Harness) comes from BLIND_DIR by path. `--routes`: count every candidate
allocator entry of EXE + libc over the frame instead, keyed `exe:SYM` | `libc:SYM`; rc 1 when a nonzero entry
is one the observer does not probe. argv: DRIVER BLIND_DIR K S REGIONS OUT [BACKEND] [--routes]."""

from __future__ import annotations

import importlib
import importlib.util
import re
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("fresh_observe", HERE / "fresh-observe.py")
assert spec is not None and spec.loader is not None
observe = importlib.util.module_from_spec(spec)
spec.loader.exec_module(observe)
ROUTE = re.compile(r"^(mi_(heap_)?(malloc|zalloc|calloc|realloc|rezalloc|recalloc|expand|new|strn?dup|mallocn|"
                   r"reallocn|reallocf|free)\w*|malloc|calloc|realloc|reallocarray|free|free_sized|"
                   r"free_aligned_sized|aligned_alloc|memalign|posix_memalign|valloc|pvalloc)$")


def status(pid: int) -> dict[str, int]:
    out = {}
    for line in Path(f"/proc/{pid}/status").read_text().splitlines():
        key, _, value = line.partition(":")
        if key in ("VmRSS", "VmHWM"):
            out[key] = int(value.split()[0]) * 1024
    return out


def routes_program(exe: str) -> tuple[str, int, set[str]]:
    libc = observe.libc_of(exe)
    lines, candidates = ['BEGIN { printf("' + observe.READY + '\\n"); }'], set()
    for tag, binary in (("exe", exe), ("libc", libc)):
        for sym in sorted(s for s in observe.symbols(binary) if ROUTE.match(s)):
            lines.append(f'uprobe:{binary}:{sym} {{ @n["{tag}:{sym}"] = count(); }}')
            candidates.add(f"{tag}:{sym}")
    return "\n".join(lines) + "\n", len(lines), candidates


def main(argv: list[str]) -> int:
    routes = "--routes" in argv
    args = [a for a in argv if a != "--routes"]
    driver, blind, k, s, regions_file, out = args[0], args[1], int(args[2]), int(args[3]), args[4], args[5]
    backend = args[6] if len(args) > 6 else "pure"
    sys.path.insert(0, blind)
    world = importlib.import_module("TestsU4.model").World
    configure = importlib.import_module("TestsU4.oracle").configure
    harness = importlib.import_module("TestsU4.transport").Harness
    exe = str(Path(driver).resolve())
    with harness(Path(driver), timeout=3600.0).session(backend) as session:
        w = world(session, configuration=configure())
        commands = [w.request(statement="x" * s) for _ in range(k)]
        pid = session.process.pid
        if routes:
            program, probes, candidates = routes_program(exe)
            proc = observe.attach_program(pid, program, out)
        else:
            proc, probes = observe.attach(pid, exe, observe.regions_of(regions_file), out)
            candidates = set()
        Path(f"/proc/{pid}/clear_refs").write_text("5")
        before = status(pid)
        t0 = time.monotonic()
        reply = session.send({"op": "batch", "commands": commands})
        seconds = time.monotonic() - t0
        after = status(pid)
        text, problems = observe.detach(proc, out, probes)
        tags = [((r.get("result") or {}).get("tag") or r.get("error")) for r in reply.ok()["results"]]
    print(f"phase backend={backend} K={k} S={s} seconds={seconds:.3f} results={tags} "
          f"rss_before={before['VmRSS']} hwm_after={after['VmHWM']} rss_after={after['VmRSS']} "
          f"peak_growth={after['VmHWM'] - before['VmRSS']} kept_growth={after['VmRSS'] - before['VmRSS']}",
          flush=True)
    if routes:
        probed = {f"{b}:{sym}" for b, sym, *_ in observe.ALLOC + observe.REALLOC + observe.FREE}
        counts = {m.group(1): int(m.group(2)) for m in re.finditer(r'@n\[([\w:]+)\]: (\d+)', text)}
        for sym, n in sorted(counts.items()):
            print(f"route {sym} calls={n} probed={'yes' if sym in probed else 'NO'}")
        problems += [f"route {sym} nonzero ({n}) but unprobed" for sym, n in counts.items()
                     if n and sym not in probed]
        if not any(counts.values()):  # a frame always allocates: none counted = parse/attach failure
            problems.append("routes: no allocator entry counted")
        print(f"routes candidates={len(candidates)} nonzero={sum(1 for n in counts.values() if n)}")
    else:
        print(text, end="")
        problems += observe.findings(text)
    for p in problems:
        print(f"fresh-probe: FAIL {p}")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
