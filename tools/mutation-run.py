#!/usr/bin/env python3
"""P7b evidence: what today's sources, registry + pinned runtime expect of every cell, + the cells
executed under those expectations. Part of X: these bytes decide what a cell receives + records."""

import concurrent.futures as futures
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import threading
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
ENGINE = "FVATest.Mutate.Run"


def helper(name: str) -> Any:
    spec = importlib.util.spec_from_file_location(name.replace("-", "_"), ROOT / "tools" / (name + ".py"))
    if spec is None or spec.loader is None:
        raise ValueError(f"mutation helper unavailable: {name}")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


T, CELL = helper("mutation-table"), helper("mutation-cell")
K = T.K


def engine_manifest(store, capsule: Path) -> str:
    """F2: every compiled engine module the selector loads, by its bytes; the lock alone would leave a
    rebuilt or replaced one unseen. Modules outside the capsule = the keyed toolchain's."""
    package = capsule / "fva"
    entries = {"capsule.lock": store.inputs(["verify/capsule.lock"])}
    todo = [ENGINE]
    while todo:
        module = todo.pop()
        path = Path(*module.split("."))
        if module in entries:
            continue
        built = (package / ".lake/build/lib/lean" / path.parent).glob(path.name + ".*")
        artifacts = sorted(p for p in built if re.fullmatch(r"\.(olean|ir)(\..+)?", p.name[len(path.name):]) and
                           p.suffix not in (".hash", ".trace"))
        if not any(p.name == path.name + ".olean" for p in artifacts):
            raise ValueError(f"engine module is not built in the capsule: {module}")
        entries[module] = K.value_sha({p.name: K.sha(p.read_bytes()) for p in artifacts})
        for line in (package / path.with_suffix(".lean")).read_text().splitlines():
            found = re.match(r"(?:public )?(?:meta )?import (?:all )?(\S+)\s*$", line)
            if found and (package / Path(*found[1].split("."))).with_suffix(".lean").is_file():
                todo.append(found[1])
    return store.intern(entries)


class Context:
    """What today's sources, registry + pinned runtime expect of every cell; `files` = the graded
    production sources with their groups."""

    def __init__(self, files: dict[str, str], exe_roots: list[str], capsule: Path, cache: Path):
        self.files, self.exe_roots, self.capsule, self.cache = files, exe_roots, capsule, cache
        self.stages = K.load_stages(ROOT)
        self.store = K.Manifests(ROOT)
        self.profiles: dict[str, dict[str, Any]] = {}
        self.environments: dict[str, dict[str, str]] = {}
        for name, stage in self.stages.items():
            profile = CELL.make_profile(stage["tools"], stage["profile"])
            self.profiles[name] = profile
            self.environments[name] = {
                "rootfs": profile["rootfs"]["sha256"], "toolchain-runtime": profile["toolchain"]["sha256"],
                "profile": K.value_sha({"id": profile["id"], "execution": profile["execution"]}),
                **{"mount" + tool["target"]: tool["tree"]["sha256"] for tool in profile["tools"]}}
        # Host-side Lean runs: the pinned toolchain itself + nothing inherited from the caller.
        prefix = Path(self.profiles["facts"]["toolchain"]["path"])
        self.lean = [str(prefix / "bin/lean"), "--run"]
        self.environment = {"PATH": f"{prefix}/bin:/usr/bin:/bin", "HOME": os.environ.get("HOME", "/")}
        self.engine = engine_manifest(self.store, capsule)
        self.core = self.store.intern({"core-bytes": self.store.inputs(list(K.CORE)), "engine": self.engine,
                                       "rootfs": self.environments["facts"]["rootfs"]})
        self.projections, self.graph = self.project()
        self.entries: dict[str, dict[str, str]] = {}
        self.baselines: dict[str, dict[str, Any]] = {}
        for name, stage in sorted(self.stages.items(), key=lambda item: item[1]["kind"] != "build"):
            projection, build = self.projections[stage["build"] or name], stage["build"]
            self.entries[name] = K.cell_manifest(self.store, stage, projection, self.environments[name], self.core,
                                                 None if build is None else self.baselines[build]["key"])
            self.baselines[name] = {"stage": name, "kind": stage["kind"], "build": build, "mutant": None, "file": None,
                                    "key": self.store.intern(self.entries[name]), "sources": set(projection["sources"]),
                                    "witness": bool(stage["groups"])}
        self.inventory: dict[str, dict[str, Any]] = {}
        self.listings: dict[str, dict[str, Any]] = {}
        self.listing_paths: dict[str, Path] = {}

    def ask(self, script: str, *arguments: str, **environment: str) -> Any:
        """The one JSON answer of a Lean program run on the pinned toolchain."""
        result = subprocess.run([*self.lean, script, *arguments], cwd=ROOT, env={**self.environment, **environment},
                                stdin=subprocess.DEVNULL, capture_output=True, text=True)
        if result.returncode:
            raise ValueError(f"{script} {' '.join(arguments)[:200]}: rc {result.returncode}: "
                             f"{(result.stderr + result.stdout)[-2000:]}")
        return json.loads(result.stdout)

    def project(self) -> tuple[dict[str, Any], dict[str, Any]]:
        requests = [{"id": name, "roots": stage["roots"], "targets": stage["targets"]}
                    for name, stage in self.stages.items() if stage["kind"] == "build"]
        requests += [{"id": "subject/" + module, "roots": [module], "targets": ["+" + module]}
                     for module in map(K.module_of, self.files)]
        path = self.cache / "projection-requests.json"
        path.write_bytes(K.canonical(requests))
        response = self.ask("tools/lean/LakeProjection.lean", str(path))
        if set(response["requests"]) != {request["id"] for request in requests}:
            raise ValueError("Lake projection returned missing/extra requests")
        return response["requests"], response["build_graph"]

    def engine_path(self) -> str:
        """The engine's modules alone: neither the checkout's build nor an inherited LEAN_PATH."""
        return str(self.capsule / "fva/.lake/build/lib/lean")

    def select(self, command: str, tree: dict[str, str], *arguments: str) -> Any:
        return self.ask("tools/lean/MutRun.lean", command, tree["path"], *arguments, LEAN_PATH=self.engine_path())

    def discover(self, tree: dict[str, str]) -> None:
        """The inventory, listed on the authenticated facts tree (F1)."""
        modules = [K.module_of(f) for f in self.files if K.module_of(f) not in self.exe_roots]
        skips = self.select("skips", tree, json.dumps(modules))
        with futures.ThreadPoolExecutor(4) as pool:
            jobs = {file: pool.submit(self.select, "one", tree, file, json.dumps(skips.get(K.module_of(file), [])))
                    for file in self.files}
            self.listings = {file: job.result() for file, job in jobs.items()}
        directory = self.cache / "listings"
        directory.mkdir(exist_ok=True)
        for file, listing in self.listings.items():
            if listing["errors"]:
                raise ValueError(f"selector listing incomplete: {file}: {listing['errors']}")
            payload = K.canonical(listing)
            self.listing_paths[file] = directory / (K.sha(payload) + ".json")
            self.listing_paths[file].write_bytes(payload)
            for edit in listing["mutants"]:
                identity = K.mutant_id(edit)
                if edit["file"] != file or identity in self.inventory:
                    raise ValueError(f"selector mutant escaped its file/duplicate: {identity}")
                self.inventory[identity] = {"id": identity, "group": self.files[file], "file": file, "edit": edit,
                                            "mutant": self.store.intern(K.mutant_manifest(ROOT, edit, self.engine))}
                if not self.applicable(self.inventory[identity]):
                    raise ValueError(f"no applicable stage: {self.files[file]}: {identity}")

    def expect(self, row: dict[str, Any], name: str) -> dict[str, Any]:
        return dict(self.baselines[name], mutant=row["mutant"], file=row["file"],
                    key=K.manifest_sha({**self.entries[name], "M": row["mutant"]}))

    def applicable(self, row: dict[str, Any]) -> dict[str, dict[str, Any]]:
        """N3: the stages of the mutant's group whose build reaches its file, in pipeline order, each
        after its build."""
        result: dict[str, dict[str, Any]] = {}
        for role in ("groups", "late"):
            for name, stage in self.stages.items():
                if row["group"] in stage[role] and row["file"] in self.baselines[name]["sources"]:
                    if stage["build"] is not None and stage["build"] not in result:
                        result[stage["build"]] = self.expect(row, stage["build"])
                    result[name] = self.expect(row, name)
        return result

    def invocation(self, name: str) -> dict[str, Any]:
        stage = self.stages[name]
        return {"name": name, "kind": stage["kind"], "argv": stage["argv"], "targets": stage["targets"],
                **stage["caps"], "env": stage["env"]}


class Cells:
    """Executions, each remembered in a durable journal under its complete key. A key met again must
    reproduce its status, witness class + build tree (U2), whichever run saw it first; one that did not
    is recorded as drift + stays without credit until its record leaves drift.jsonl, diagnosed."""

    def __init__(self, context: Context, table: dict[str, Any]):
        self.context, self.cache = context, context.cache
        scratch = os.environ.get("FVAPI_MUTATION_SCRATCH")
        if scratch is None:
            raise ValueError("mutation parent scratch is unavailable; no host execution")
        self.scratch = Path(scratch)
        self.known: dict[tuple[str | None, str], dict[str, dict[str, Any]]] = {}
        self.measured: dict[str, dict[str, Any]] = {}
        self.trees: dict[str, dict[str, str]] = {}
        self.sources: dict[str, dict[str, str]] = {}
        self.facts: dict[str, Path] = {}
        self.runners: dict[str, Any] = {}
        self.lock = threading.RLock()
        self.single = {name: threading.RLock() for name in context.stages}
        for name in ("trees", "logs"):
            (self.cache / name).mkdir(exist_ok=True)
        for row, name, cell in T.cells_of(table).values():
            self.known.setdefault((None if row is None else row["mutant"], name), {})[cell["key"]] = cell
        for record in self.journal("cells.jsonl"):
            self.remember(record["mutant"], record["stage"], record["cell"], "journal")
        self.stored = {(record["stage"], record["key"]): record["tree"] for record in self.journal("trees.jsonl")}
        self.nodes = {record["id"]: record["entries"] for record in self.journal("nodes.jsonl")}
        kept = {Path(tree["path"]).parent for (name, key), tree in self.stored.items()
                if name in context.baselines and key == context.baselines[name]["key"]}
        for directory in (self.cache / "trees").iterdir():
            if directory not in kept:  # an older key's tree: its cell stays, a replay would rebuild it
                shutil.rmtree(directory)
        self.drifted = {(record["mutant"], record["stage"], record["key"]) for record in self.journal("drift.jsonl")}

    def journal(self, name: str) -> list[dict[str, Any]]:
        path = self.cache / name
        if not path.exists():
            return []
        payload = path.read_bytes()
        complete = payload.rfind(b"\n") + 1
        if complete != len(payload):
            with path.open("r+b") as stream:
                stream.truncate(complete)
            print(f"mutation: discarded the incomplete last record of {name}; its cell re-executes", file=sys.stderr)
        try:
            return [json.loads(line, object_pairs_hook=T.no_duplicates) for line in payload[:complete].splitlines()]
        except ValueError as error:
            raise ValueError(f"corrupt journal {name}: {error}") from error

    def append(self, name: str, *values: dict[str, Any]) -> None:
        with self.lock, (self.cache / name).open("ab") as stream:
            stream.write(b"".join(map(K.canonical, values)))
            stream.flush()
            os.fsync(stream.fileno())

    def remember(self, mutant: str | None, name: str, cell: dict[str, Any], cause: str) -> None:
        with self.lock:
            cells = self.known.setdefault((mutant, name), {})
            before = cells.get(cell["key"])
            if before is not None:
                T.require_stable(before, cell, f"U2 {cause}: unchanged key {T.cell_id(mutant, name)}")
            cells[cell["key"]] = cell

    def record(self, expected: dict[str, Any], cell: dict[str, Any], identity: str) -> None:
        """One execution's result: drift against the same key first (a setup failure where it once
        passed included), then its own shape, then the journal."""
        mutant, name = expected["mutant"], expected["stage"]
        with self.lock:
            before = self.known.get((mutant, name), {}).get(cell["key"])
            try:
                self.remember(mutant, name, cell, "execution")
            except ValueError:
                self.drifted.add((mutant, name, cell["key"]))
                self.append("drift.jsonl", {"mutant": mutant, "stage": name, "key": cell["key"], "before": before,
                                            "after": cell})
                raise
            try:
                T.validate_cell(cell, expected, identity)
            except ValueError:
                del self.known[mutant, name][cell["key"]]
                raise
            self.append("cells.jsonl", {"mutant": mutant, "stage": name, "cell": cell})
            if mutant is None:
                fresh = {i: self.context.store.nodes[i] for i in self.reachable(cell["key"]) if i not in self.nodes}
                self.nodes.update(fresh)
                self.append("nodes.jsonl", *({"id": i, "entries": entries} for i, entries in fresh.items()))

    def reachable(self, key: str) -> set[str]:
        """A key's manifest + every manifest under it: what a later run needs to name a change (K0)."""
        found, todo, nodes = set(), [key], self.context.store.nodes
        while todo:
            identity = todo.pop()
            if identity not in found and identity in nodes:
                found.add(identity)
                todo += nodes[identity].values()
        return found

    def find(self, mutant: str | None, name: str, key: str) -> dict[str, Any] | None:
        with self.lock:
            if (mutant, name, key) in self.drifted:
                raise ValueError(f"U2 undiagnosed drift: {T.cell_id(mutant, name)}: {self.cache}/drift.jsonl")
            return self.known.get((mutant, name), {}).get(key)

    def snapshot(self, name: str) -> dict[str, str]:
        """The stage's immutable declared inputs; every cell copies its own writable view."""
        with self.single[name]:
            if name not in self.sources:
                stage = self.context.stages[name]
                projection = self.context.projections[stage["build"] or name]
                directory = Path(tempfile.mkdtemp(prefix=f"sources-{name}-", dir=self.scratch))
                tree = CELL.snapshot(
                    ROOT, directory, [*projection["sources"], *projection["inputs"], *stage["inputs"],
                                      *stage["helpers"], "lean-toolchain", "lake-manifest.json"],
                    projection["lakefile"], K.source_ignored, K.source_mode)
                # The key was read from the checkout, the cells read the copy: they must be one.
                keyed, copied = (K.staged(s, stage, projection) for s in (self.context.store, K.Manifests(directory)))
                if keyed != copied:
                    raise ValueError(f"staged inputs differ from their key: {name}: "
                                     f"{[part for part in keyed if keyed[part] != copied[part]]}")
                self.sources[name] = tree
            return self.sources[name]

    def ranges(self, name: str) -> Path:
        """Declaration ranges of a build stage's unmutated tree, read once per run."""
        with self.single[name]:
            if name not in self.facts:
                stage = self.context.stages[name]
                modules = json.dumps([K.module_of(s) for s in self.context.projections[name]["sources"]
                                      if not s.startswith("vendor/")])
                together = all(target.startswith("+") for target in stage["targets"])
                merged: dict[str, Any] = {}
                for roots in [stage["roots"]] if together else [[root] for root in stage["roots"]]:
                    for module, found in self.context.select("ranges", self.trees[name], json.dumps(roots),
                                                             modules).items():
                        if merged.setdefault(module, found) != found:
                            raise ValueError(f"declaration ranges disagree: {name}: {module}")
                path = self.scratch / f"ranges-{name}.json"
                path.write_bytes(K.canonical(merged))
                self.facts[name] = path
            return self.facts[name]

    def runner(self, name: str) -> Any:
        with self.lock:
            identity = K.value_sha(self.context.environments[name])
            if identity not in self.runners:
                selector = [*self.context.lean, str(ROOT / "tools/lean/MutRun.lean")]
                environment = {**self.context.environment, "LEAN_PATH": self.context.engine_path()}
                self.runners[identity] = CELL.Runner(self.context.profiles[name], selector, environment,
                                                     self.cache / "trees")
            return self.runners[identity]

    def execute(self, row: dict[str, Any] | None, name: str, artifacts: dict[str, str] | None,
                output: Path | None = None) -> dict[str, Any]:
        context, stage = self.context, self.context.stages[name]
        expected = context.baselines[name] if row is None else context.expect(row, name)
        mutant = expected["mutant"]
        identity = T.cell_id(mutant, name)
        log = self.cache / "logs" / (identity.replace("/", "-") + ".log")
        raw = self.runner(name).run({
            "id": identity, "mutant": None if row is None else row["edit"], "stage": context.invocation(name),
            "inputs": self.snapshot(name), "artifacts": artifacts, "log_out": str(log),
            "artifacts_out": None if output is None else str(output),
            "artifact_invalidation": None if row is None or stage["kind"] != "build" else
            K.artifact_invalidation(context.graph, context.projections[name], row["file"]),
            "key_manifest_refs": {"cell": expected["key"], "M": mutant},
            "classification": {"listing": None if row is None else str(context.listing_paths[row["file"]])},
            "ranges": lambda: str(self.ranges(name))})
        self.append("raw.jsonl", {"mutant": mutant, "name": None if row is None else row["id"], "record": raw})
        cell = {"key": expected["key"], "status": raw["status"], "log": raw["log_sha256"]}
        if raw["status"] != "pass":
            cell["terminal"] = raw["terminal"]
            if raw["witness"] is not None:
                cell["witness"] = raw["witness"]
        elif row is not None:
            log.unlink()
            log.with_name(log.name + ".unit").unlink()
        if artifacts is not None:
            cell["from"] = artifacts["sha256"]
        if output is not None and raw["status"] == "pass":
            cell["outputs"] = raw["outputs"]["artifacts"]["sha256"]
        try:
            self.record(expected, cell, identity)
        except ValueError as error:
            raise ValueError(f"{error}: {raw.get('reason')}; {log}") from error
        if row is None:
            self.measured[name] = {**{k: raw["provenance"][k] for k in ("wall_ms", "memory_peak_bytes")},
                                   "log": cell["log"], "key": cell["key"]}
        return cell

    def baseline(self, name: str, again: bool = False) -> dict[str, Any]:
        """The stage's passing unmutated cell; a build also has its exported tree at hand."""
        with self.single[name]:
            expected, stage = self.context.baselines[name], self.context.stages[name]
            cell = self.find(None, name, expected["key"])
            if stage["kind"] == "test":
                if cell is None or again:
                    self.baseline(stage["build"])
                    cell = self.execute(None, name, self.trees[stage["build"]])
            elif name not in self.trees or again:
                tree = self.stored.get((name, expected["key"]))
                if cell is None or tree is None or again or not Path(tree["path"]).is_dir() or \
                        CELL.tree_sha256(Path(tree["path"])) != cell["outputs"]:
                    directory = Path(tempfile.mkdtemp(prefix=f"{name}-", dir=self.cache / "trees"))
                    cell = self.execute(None, name, None, directory / "tree")
                    tree = {"path": str(directory / "tree"), "sha256": cell["outputs"]}
                    self.append("trees.jsonl", {"stage": name, "key": expected["key"], "tree": tree})
                self.trees[name] = tree
            if cell is None or cell["status"] != "pass":
                raise ValueError(f"baseline failed: {name}: no mutant evidence; {self.cache}/logs/baseline-{name}.log")
            return cell

    def build(self, row: dict[str, Any], name: str, work: Path) -> tuple[dict[str, Any], dict[str, str] | None]:
        """The mutant's own build; its tree lives in `work`, as long as its pipeline."""
        self.baseline(name)
        cell = self.execute(row, name, self.trees[name], work / name)
        tree = {"path": str(work / name), "sha256": cell["outputs"]} if cell["status"] == "pass" else None
        return cell, tree

    def judge(self, row: dict[str, Any], again: bool = False, first: str | None = None) -> dict[str, dict[str, Any]]:
        """F4: the applicable stages in order, `first` (the previous killer) before them, ended by the
        first decisive cell."""
        applicable = self.context.applicable(row)
        names = [name for name, stage in applicable.items() if stage["witness"]]
        names.sort(key=lambda name: first is None or first not in (name, applicable[name]["build"]))
        cells: dict[str, dict[str, Any]] = {}
        trees: dict[str, dict[str, str]] = {}

        def current(name: str) -> dict[str, Any] | None:
            return None if again else self.find(row["mutant"], name, applicable[name]["key"])

        with tempfile.TemporaryDirectory(prefix="mutant-", dir=self.scratch) as directory:
            for name in names:
                build, cell = applicable[name]["build"], current(name)
                if build is not None:
                    made = cells.get(build) or current(build)
                    if made is None or (cell is None and made["status"] == "pass" and build not in trees):
                        made, tree = self.build(row, build, Path(directory))
                        if tree is not None:
                            trees[build] = tree
                    cells[build] = made
                    if made["status"] in T.DECISIVE:
                        return {build: made}
                    if made["status"] != "pass":
                        continue
                if cell is None:
                    self.baseline(name)
                    cell = self.execute(row, name, self.trees[name] if build is None else trees[build])
                cells[name] = cell
                if cell["status"] in T.DECISIVE:
                    return {n: cells[n] for n in (build, name) if n is not None}
        return cells

    def replay(self, row: dict[str, Any] | None, name: str) -> dict[str, Any]:
        """One stored cell again, from its producers up."""
        if row is None:
            return self.baseline(name, again=True)
        with tempfile.TemporaryDirectory(prefix="mutant-", dir=self.scratch) as directory:
            build = self.context.stages[name]["build"]
            if build is None:
                served = any(stage["build"] == name for stage in self.context.stages.values())
                self.baseline(name)
                return self.execute(row, name, self.trees[name], Path(directory) / name if served else None)
            made, tree = self.build(row, build, Path(directory))
            if tree is None:
                raise ValueError(f"mutant build no longer passes: {row['id']}: {build}: {made['status']}")
            return self.execute(row, name, tree)
