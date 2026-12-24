#!/usr/bin/env python3
"""P7b mutation currency: check = the stored evidence against today's keys + three replayed cells;
update = execute what is missing or stale, one pipeline per mutant; packets = what a reviewer has to
judge; rule = the reviewer's verdicts, bound to today's inputs."""

import argparse
import concurrent.futures as futures
import fcntl
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
CONFIG = Path("verify/mutation/config.json")


def helper(name: str) -> Any:
    spec = importlib.util.spec_from_file_location(name.replace("-", "_"), ROOT / "tools" / (name + ".py"))
    if spec is None or spec.loader is None:
        raise ValueError(f"mutation helper unavailable: {name}")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


RUN, R, SCOPE, Q = (helper(n) for n in ("mutation-run", "mutation-rulings", "mutation-scope", "mutation-qualification"))
T, K = RUN.T, RUN.K


def tracked() -> dict[str, str]:
    result = subprocess.run(["git", "ls-files", "-co", "--exclude-standard", "-z"], cwd=ROOT,
                            check=True, capture_output=True)
    store = K.Manifests(ROOT)
    entries: dict[str, str] = {}
    for path in result.stdout.split(b"\0"):
        if path:
            entries.update(store.tree(os.fsdecode(path)))
    return entries


def assert_read_only(before: dict[str, str], writable: set[str]) -> None:
    after = tracked()
    writable = {"fs/" + name for name in writable}
    changed = [name for name in sorted(before.keys() | after.keys())
               if before.get(name) != after.get(name) and name not in writable]
    if changed:
        raise ValueError(f"G5 tracked inputs changed: {changed}")


def capsule_path() -> Path:
    result = subprocess.run(["bash", "tools/build-capsule.sh"], cwd=ROOT, capture_output=True, text=True, check=True)
    sys.stderr.write(result.stderr)
    return Path(result.stdout.strip())


def replay_sample(table: dict[str, Any], raw: bytes, context: Any, cells: Any) -> list[str]:
    """G4: three stored cells, drawn by the table's own bytes, run again."""
    stored = T.cells_of(table)
    selected = T.sampler(sorted(stored), raw)
    for identity in selected:
        row, name, before = stored[identity]
        observed = cells.replay(None if row is None else context.inventory[row["id"]], name)
        if observed["key"] != before["key"]:
            raise ValueError(f"G4 cell key mismatch: {identity}")
        T.require_stable(before, observed, f"G4 seeded replay {identity}")
    return selected


def undiagnosed(table: dict[str, Any], cells: Any) -> None:
    """U2: evidence whose key gave another result on this host is no evidence until someone knows why."""
    for identity, (row, name, cell) in T.cells_of(table).items():
        if (None if row is None else row["mutant"], name, cell["key"]) in cells.drifted:
            raise ValueError(f"U2 undiagnosed drift: {identity}: {cells.cache}/drift.jsonl")


def explain(table: dict[str, Any], context: Any, cells: Any) -> None:
    """K0: a stale baseline names the inputs that moved, as far as this host has seen the old ones."""
    for name, cell in sorted(table["baselines"].items()):
        if name in context.baselines and cell["key"] != context.baselines[name]["key"]:
            moved = T.changed_inputs(cell["key"], context.baselines[name]["key"], cells.nodes, context.store.nodes)
            labels = [change["label"] or "its old inputs are not on record here" for change in moved]
            print(f"mutation: stale {name}: {', '.join(labels[:4])}{' …' if len(labels) > 4 else ''}", file=sys.stderr)


def assemble(context: Any, evidence: dict[str, dict[str, Any]], baselines: dict[str, Any], rulings: Any,
             manifests: dict[str, Any]) -> dict[str, Any]:
    """The table of every row whose evidence is complete + current; the rest is missing, never wrong."""
    result = T.empty_table()
    result["baselines"] = {name: baselines[name] for name in context.baselines if name in baselines}
    roots: list[str] = []
    for identity, cells in sorted(evidence.items()):
        row = context.inventory[identity]
        try:
            decided = T.outcome(cells, context.applicable(row), result["baselines"], context.baselines, identity)
        except ValueError:
            continue
        if decided is None:
            continue
        ruling = None if decided in T.DECISIVE else rulings.rulings.get(row["mutant"])
        if ruling is not None:
            roots += [ruling["subject"], ruling["authority"], *ruling["citations"].values()]
        result["rows"].append({"id": identity, "mutant": row["mutant"], "outcome": decided, "cells": cells,
                               "ruling": None if ruling is None else ruling["key"]})
    nodes = {**manifests, **context.store.nodes}
    pending = [root for root in roots if root in nodes]
    while pending:
        identity = pending.pop()
        if identity not in result["manifests"]:
            result["manifests"][identity] = nodes[identity]
            pending.extend(value for value in nodes[identity].values() if value in nodes)
    return result


def update(context: Any, cells: Any, table: dict[str, Any], args) -> tuple[dict[str, Any], list[str], int]:
    """Every stage's baseline, then one pipeline per mutant → evidence, errors, mutants not reached. An
    error costs its mutant alone until too many point at the harness."""
    previous = {row["id"]: row for row in table["rows"]}
    selected = [row for row in context.inventory.values()
                if args.group in (None, row["group"]) and (args.match is None or args.match in row["id"])]
    if not selected:
        raise ValueError(f"nothing selected: {args.group}/{args.match}")
    needed = {name for row in selected for name in context.applicable(row)} | {"facts"} \
        if args.group or args.match else set(context.stages)
    started, evidence, errors, failed = time.monotonic(), {}, [], set()

    def judge(row):
        before = previous.get(row["id"])
        first = None if before is None else next(
            (name for name, cell in before["cells"].items() if cell["status"] in T.DECISIVE), None)
        return cells.judge(row, args.all, first)

    with futures.ThreadPoolExecutor(args.workers) as pool:
        for job in [pool.submit(cells.baseline, name, args.all) for name in context.stages if name in needed]:
            job.result()
        print(f"mutation-update: {len(needed)} baselines pass, {time.monotonic() - started:.0f} s", flush=True)
        jobs = {}
        waiting = iter(selected)
        done = 0
        while True:
            while len(jobs) < 2 * args.workers and len(errors) <= args.errors and \
                    time.monotonic() - started < args.seconds:
                row = next(waiting, None)
                if row is None:
                    break
                jobs[pool.submit(judge, row)] = row
            if not jobs:
                break
            for job in futures.wait(jobs, return_when=futures.FIRST_COMPLETED).done:
                row = jobs.pop(job)
                done += 1
                try:
                    evidence[row["id"]] = job.result()
                except (ValueError, OSError, subprocess.SubprocessError) as error:
                    failed.add(row["id"])  # no earlier credit survives a run that could not repeat it
                    errors.append(f"{row['id']}: {error}")
                    print(f"mutation-update: ERROR {errors[-1]}", file=sys.stderr, flush=True)
                    continue
                last = list(evidence[row["id"]].items())[-1]
                print(f"mutation-update: {done}/{len(selected)} {time.monotonic() - started:.0f} s "
                      f"{row['id']} {last[1]['status']} {last[0]}", flush=True)
    for identity, row in previous.items():  # what this run did not touch stays, while it is current
        if identity in context.inventory and identity not in evidence and identity not in failed and not any(
                (row["mutant"], name, cell["key"]) in cells.drifted for name, cell in row["cells"].items()):
            evidence[identity] = row["cells"]
    return evidence, errors, len(selected) - done


def qualify(context: Any, cells: Any, platform: str, checks: bool) -> dict[str, Any]:
    """Each stage's baseline + the boundary controls, executed on this host now."""
    result: dict[str, Any] = {"platform": platform, "checks": {}, "stages": {}}
    # Two hosts whose signatures differ find the part that does here.
    print("mutation-qualify: " + json.dumps({"X": context.store.nodes[context.core], "E": {
        K.value_sha(e)[:12]: e for e in context.environments.values()}}, sort_keys=True), flush=True)
    if checks:
        with tempfile.TemporaryDirectory(prefix="qualify-", dir=cells.scratch) as directory:
            for name, scripts in Q.CHECKS.items():
                output = b""
                for script, *arguments in scripts:
                    done = subprocess.run([sys.executable, "-I", "-B", f"tests/mutation/{script}", *arguments, "--work",
                                           str(Path(directory) / f"{name}-{Path(script).stem}")], cwd=ROOT,
                                          stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
                    output += done.stdout
                    if done.returncode:
                        raise ValueError(f"qualification {name}/{script}: rc {done.returncode}\n" +
                                         done.stdout.decode(errors="replace")[-3000:])
                (cells.cache / "logs" / f"qualify-{name}.log").write_bytes(output)
                result["checks"][name] = {"signature": Q.check_signature(context, name), "log": K.sha(output)}
                print(f"mutation-qualify: {name} passes", flush=True)
    broken = []  # every stage runs: one report names all that fail
    for name in context.stages:
        try:
            cell = cells.baseline(name, again=name not in cells.measured)
        except (ValueError, OSError, subprocess.SubprocessError) as error:
            broken.append(name)
            print(f"mutation-qualify: ERROR {name}: {error}", file=sys.stderr, flush=True)
            continue
        result["stages"][name] = {"signature": Q.signature(context, name), **cells.measured[name],
                                  **{field: cell[field] for field in ("outputs",) if field in cell}}
        print(f"mutation-qualify: {name} {cells.measured[name]}", flush=True)
    if broken:
        raise ValueError(f"qualification: {len(broken)} stages fail: {' '.join(broken)}")
    return result


def publish(path: Path, table: dict[str, Any]) -> None:
    incoming = path.with_suffix(".incoming")
    incoming.write_bytes(K.canonical(table))
    incoming.replace(path)


def main(argv: list[str] | None = None) -> int:
    # Snapshot parents exist before a cell does; their modes must not inherit the caller's mask.
    os.umask(0o022)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("check", "update", "list", "packets", "rule", "qualify", "merge", "caps"))
    parser.add_argument("evidence", nargs="*", type=Path, help="merge/caps: qualification records; rule: verdicts")
    parser.add_argument("--all", action="store_true", help="re-execute every baseline + pipeline; drift blocks credit")
    parser.add_argument("--group")
    parser.add_argument("--match", help="mutants whose id contains this text")
    parser.add_argument("--workers", type=int, default=3)
    parser.add_argument("--errors", type=int, default=20, help="stop after more failed mutants than this")
    parser.add_argument("--seconds", type=int, default=21600, help="start no further mutant after this long")
    parser.add_argument("--memory", default="12G")
    parser.add_argument("--platform", choices=Q.PLATFORMS)
    parser.add_argument("--no-checks", action="store_true", help="qualify: the stages alone")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args(argv)
    if args.mode != "update" and (args.all or args.group or args.match):
        raise ValueError("only update takes a selection")
    config = json.loads((ROOT / CONFIG).read_bytes())
    table_path, rulings_path, qualification = (ROOT / config[name] for name in ("results", "rulings", "qualification"))
    if args.mode in ("merge", "caps"):
        records = [json.loads(path.read_bytes()) for path in args.evidence]
        if args.mode == "caps":
            print("\n".join(Q.write_caps(ROOT, records)) or "caps unchanged")
            return 0
        document = T.read_document(qualification)
        for record in records:
            document = Q.merge(document, record, K.load_stages(ROOT))
        qualification.write_bytes(K.canonical(document))
        return 0
    if not os.environ.get("FVAPI_MUTATION_PARENT"):
        # A started mutant may still run its longest pipeline once --seconds is over.
        return subprocess.run([sys.executable, "-I", "-B", "tools/mutation-parent.py", "run", "--memory", args.memory,
                               "--deadline", str(args.seconds + 7200), "--", sys.executable, "-I", "-B",
                               "tools/mutation.py", *(sys.argv[1:] if argv is None else argv)],
                              cwd=ROOT, check=False).returncode
    cache = ROOT / config["cache"]
    cache.mkdir(parents=True, exist_ok=True)
    with (cache / "lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        before = tracked()
        writable: set[str] = set()
        try:
            context = RUN.Context(SCOPE.source_files(ROOT, config["groups"], config["ungraded"]), config["exe_roots"],
                                  capsule_path(), cache)
            raw = table_path.read_bytes()
            table = T.read_document(table_path)
            T.validate_shape(table)
            cells = RUN.Cells(context, table)
            if args.mode == "qualify":
                if args.platform is None or args.output is None:
                    raise ValueError("qualify needs --platform + --output")
                args.output.write_bytes(K.canonical(qualify(context, cells, args.platform, not args.no_checks)))
                return 0
            explain(table, context, cells)
            cells.baseline("facts")
            context.discover(cells.trees["facts"])
            rulings = R.Rulings(ROOT, context, R.load(rulings_path), cache)
            rulings.archive()
            declarations = SCOPE.inventory(ROOT, context.listings)
            scope = {"declarations": len(declarations),
                     "prop_valued": sum(row["sites"] is None for row in declarations)}
            if args.mode == "list":
                counts: dict[str, int] = {}
                for row in context.inventory.values():
                    counts[row["group"]] = counts.get(row["group"], 0) + 1
                zero = [row["id"] for row in declarations if row["sites"] == 0]
                print(json.dumps({"groups": counts, "mutants": len(context.inventory), **scope, "zero_sites": zero},
                                 sort_keys=True))
                return 0
            if args.mode == "rule":
                document = rulings.document
                for path in args.evidence:
                    document = rulings.rule(json.loads(path.read_bytes()), declarations)
                    rulings = R.Rulings(ROOT, context, document, cache)
                writable.add(config["rulings"])
                rulings_path.write_bytes(K.canonical(document))
                print(json.dumps(rulings.digests, indent=1, sort_keys=True))
                return 0
            if args.mode == "packets":
                output = args.output or cache / "packets.json"
                found = rulings.packets(table)
                output.write_bytes(K.canonical({"schema": 3, "packets": found}))
                print(f"mutation-packets: {len(found)}; {output}")
                return 0
            if args.mode == "check":
                undiagnosed(table, cells)
                scope["zero_sites"] = rulings.zero_sites(declarations)
                Q.validate(T.read_document(qualification), context)
                report = {**T.check_table(table, context, rulings.ruled), **scope,
                          "G4": replay_sample(table, raw, context, cells)}
                print("mutation: " + json.dumps(report, sort_keys=True))
                return 0
            evidence, errors, unreached = update(context, cells, table, args)
            baselines = {name: cell for name, expected in context.baselines.items()
                         if (None, name, expected["key"]) not in cells.drifted
                         and (cell := cells.find(None, name, expected["key"])) is not None}
            published = assemble(context, evidence, baselines, rulings, table["manifests"])
            writable.add(config["results"])
            publish(table_path, published)
            outcomes: dict[str, int] = {}
            for row in published["rows"]:
                outcomes[row["outcome"]] = outcomes.get(row["outcome"], 0) + 1
            print(f"mutation-update: {len(published['rows'])} of {len(context.inventory)} rows, {outcomes}, "
                  f"{len(errors)} errors, {unreached} mutants not reached")
            try:
                report = T.check_table(published, context, rulings.ruled)
            except ValueError as error:
                print(f"mutation-update: evidence saved; incomplete: {error}", file=sys.stderr)
                return 1
            print("mutation-update: " + json.dumps(report, sort_keys=True))
            return int(bool(errors) or unreached > 0)
        finally:
            assert_read_only(before, writable)


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (ValueError, KeyError, OSError, subprocess.SubprocessError) as error:
        print(f"mutation: incomplete: {error}", file=sys.stderr)
        sys.exit(2)
