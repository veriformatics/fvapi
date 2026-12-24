#!/usr/bin/env python3
"""P7b K: canonical, metadata-aware manifests; the stage registry; what one cell's key holds."""

import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import stat
from typing import Any

SCHEMA = "fvapi.mutation.manifest.v1"
HEX = re.compile(r"[0-9a-f]{64}\Z")
PROFILE = "p7b-systemd-v1"
# X = the files whose bytes decide a cell's execution, key or classification. The scheduler, the
# table, the rulings + the reports stay out: each check holds every stored cell to the current
# expectation.
CORE = (
    "tools/mutation-key.py", "tools/mutation-run.py", "tools/mutation-cell.py", "tools/mutation-runtime.py",
    "tools/mutation-parent.py", "tools/mutation-rootfs.lock", "tools/lean/MutRun.lean",
    "tools/lean/LakeProjection.lean",
)
BUILD_FIELDS = {"schema", "name", "kind", "order", "targets", "roots", "inputs", "caps", "groups"}
TEST_FIELDS = {"schema", "name", "kind", "order", "build", "argv", "helpers", "inputs", "env", "tools",
               "profile", "caps", "groups", "late"}


def canonical(value: Any) -> bytes:
    return (json.dumps(value, ensure_ascii=True, sort_keys=True, separators=(",", ":"),
                       allow_nan=False) + "\n").encode("utf-8")


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def value_sha(value: Any) -> str:
    return sha(canonical(value))


def relative(value: str) -> str:
    path = PurePosixPath(value)
    if not value or path.is_absolute() or ".." in path.parts or str(path) != value or "\x00" in value:
        raise ValueError(f"invalid relative input path: {value!r}")
    return value


def module_of(path: str) -> str:
    return path.removesuffix(".lean").replace("/", ".")


def manifest_bytes(entries: dict[str, str]) -> bytes:
    if any(not isinstance(label, str) or not HEX.fullmatch(digest)
           for label, digest in entries.items()):
        raise ValueError("manifest labels/hashes malformed")
    # JSON-escaped labels keep spaces/newlines unambiguous in the line-based K0 encoding.
    lines = [SCHEMA] + [f"{json.dumps(k, ensure_ascii=True)} {v}" for k, v in sorted(entries.items())]
    return ("\n".join(lines) + "\n").encode()


def manifest_sha(entries: dict[str, str]) -> str:
    return sha(manifest_bytes(entries))


def source_mode(mode: int) -> int:
    """K0's fixed normalization: a file's mode as git records it, a directory's always 755. The rest
    of a checkout's bits is its host's (umask, sync tool) + reaches neither a key nor a cell."""
    return 0o755 if stat.S_ISDIR(mode) or mode & stat.S_IXUSR else 0o644


def source_ignored(_directory: str, names: list[str]) -> list[str]:
    # Source fixtures never load host-created bytecode; the independently pinned Python tree is whole.
    return [name for name in names if name == "__pycache__" or name.endswith((".pyc", ".pyo"))]


class Manifests:
    def __init__(self, root: Path):
        self.root = root
        self.nodes: dict[str, dict[str, str]] = {}
        self.paths: dict[str, dict[str, str]] = {}

    def intern(self, entries: dict[str, str]) -> str:
        identity = manifest_sha(entries)
        self.nodes[identity] = dict(entries)
        return identity

    def tree(self, name: str) -> dict[str, str]:
        relative(name)
        if name in self.paths:
            return self.paths[name]
        result: dict[str, str] = {}

        def walk(path: Path, label: str) -> None:
            try:
                node = path.lstat()
            except FileNotFoundError:
                result[label] = value_sha({"kind": "absent"})
                return
            mode = source_mode(node.st_mode)
            if stat.S_ISLNK(node.st_mode):
                payload: Any = {"kind": "symlink", "target": str(path.readlink())}
            elif stat.S_ISREG(node.st_mode):
                payload = {"kind": "file", "mode": mode, "sha256": sha(path.read_bytes())}
            elif stat.S_ISDIR(node.st_mode):
                children = sorted(path.iterdir(), key=lambda p: p.name)
                ignored = set(source_ignored(str(path), [p.name for p in children]))
                children = [p for p in children if p.name not in ignored]
                payload = {"kind": "directory", "members": [p.name for p in children]}
                for child in children:
                    walk(child, label + "/" + child.name)
            else:
                raise ValueError(f"unsupported filesystem node: {label}")
            result[label] = value_sha(payload)

        walk(self.root / name, "fs/" + name)
        self.paths[name] = result
        return result

    def inputs(self, paths: list[str]) -> str:
        entries: dict[str, str] = {}
        for name in sorted(set(paths)):
            entries.update(self.tree(name))
        return self.intern(entries)


def mutant_id(mutant: dict[str, Any]) -> str:
    return f"{mutant['file']}:{mutant['decl']}:{mutant['op']}:{mutant['k']}"


def mutant_manifest(root: Path, mutant: dict[str, Any], engine: str) -> dict[str, str]:
    path = relative(mutant["file"])
    source = (root / path).read_bytes()
    if not HEX.fullmatch(engine):
        raise ValueError("listing identity must be a full sha256")
    edits = mutant["edits"]
    previous = 0
    for edit in edits:
        start, stop, text = edit["start"], edit["stop"], edit["text"]
        if type(start) is not int or type(stop) is not int or not previous <= start <= stop <= len(source) \
                or not isinstance(text, str):
            raise ValueError(f"malformed ordered edit list: {mutant_id(mutant)}")
        previous = stop
    if not edits or not isinstance(mutant["op"], str):
        raise ValueError("empty mutant edit/operator")
    return {"schema": value_sha(1), "path": value_sha(path), "module": sha(source),
            "edits": value_sha(edits), "operator": value_sha(mutant["op"]), "listing": engine}


def load_stages(root: Path) -> dict[str, dict[str, Any]]:
    """The registry in pipeline order. A build with groups is a witness stage of its own (proofs);
    one without serves the tests that name it. A test's `late` groups meet it after every stage of
    their own: another domain's cases that reach them (N3's preserved grading map)."""
    stages: dict[str, dict[str, Any]] = {}
    for path in sorted((root / "verify/mutation/stages").glob("*.json")):
        stage = json.loads(path.read_bytes())
        kind = stage.get("kind")
        fields = {"build": BUILD_FIELDS, "test": TEST_FIELDS}.get(kind)
        if fields is None or set(stage) != fields or stage["schema"] != 2 or stage["name"] != path.stem:
            raise ValueError(f"stage registry schema/name: {path.name}")
        if kind == "build":
            stage.update(argv=["lake", "build", *stage["targets"]], build=None, helpers=[], env={},
                         tools=[], profile=PROFILE, late=[])
        for field in ("argv", "helpers", "inputs", "groups", "late", "tools",
                      *(("targets", "roots") if kind == "build" else ())):
            if not isinstance(stage[field], list) or any(not isinstance(s, str) for s in stage[field]):
                raise ValueError(f"stage {field}: {path.name}")
        if len(stage["argv"]) < (3 if kind == "build" else 1) or type(stage["order"]) is not int or \
                set(stage["groups"]) & set(stage["late"]):
            raise ValueError(f"stage argv/order/groups: {path.name}")
        for name in [*stage["helpers"], *stage["inputs"]]:
            relative(name)
        if set(stage["caps"]) != {"deadline_s", "memory_mib"} or any(
                type(v) is not int or v < 1 for v in stage["caps"].values()):
            raise ValueError(f"stage fixed caps: {path.name}")
        if not isinstance(stage["env"], dict) or any(not isinstance(k, str) or not isinstance(v, str)
                                                   for k, v in stage["env"].items()):
            raise ValueError(f"stage env: {path.name}")
        stages[stage["name"]] = stage
    if not stages:
        raise ValueError("empty stage registry")
    served = set()
    for name, stage in stages.items():
        if stage["kind"] == "test":
            build = stages.get(stage["build"])
            if build is None or build["kind"] != "build" or build["groups"] or not stage["groups"]:
                raise ValueError(f"test stage needs a registered build + groups: {name}")
            stage.update(targets=build["targets"], roots=build["roots"])
            served.add(stage["build"])
    idle = [name for name, stage in stages.items() if stage["kind"] == "build" and not stage["groups"] and
            name not in served and name != "facts"]
    if idle:
        raise ValueError(f"build stage serves no test: {idle}")
    signatures = [value_sha([sorted(s["targets"]), sorted(s["roots"])]) for s in stages.values() if s["kind"] == "build"]
    if len(set(signatures)) != len(signatures):
        raise ValueError("two build stages share one target set")
    return dict(sorted(stages.items(), key=lambda item: (item[1]["order"], item[0])))


def stage_manifest(store: Manifests, stage: dict[str, Any]) -> dict[str, str]:
    return {"registry": store.inputs([f"verify/mutation/stages/{stage['name']}.json"]),
            "adapter-closure": store.inputs(stage["helpers"])}


def staged(store: Manifests, stage: dict[str, Any], projection: dict[str, Any]) -> dict[str, str]:
    """The files a cell receives, by the part of its key that names them."""
    return {"sources": store.inputs(projection["sources"]), "data": store.inputs(stage["inputs"]),
            "configuration": store.inputs(["lean-toolchain", "lake-manifest.json", *projection["inputs"]]),
            "adapters": store.inputs(stage["helpers"])}


def cell_manifest(store: Manifests, stage: dict[str, Any], projection: dict[str, Any],
                  environment: dict[str, str], core: str, build: str | None) -> dict[str, str]:
    """The complete non-M key of a stage; a mutant's key = these entries + its M."""
    files = staged(store, stage, projection)
    sources = {"sources": files["sources"], "import-headers": value_sha(projection["headers"])}
    lake = {"projected-lakefile": value_sha(projection["lakefile"]), "configuration": files["configuration"],
            "owners": value_sha(projection["owners"]), "targets": value_sha(projection["targets"])}
    result = {"S": store.intern(stage_manifest(store, stage)), "B": store.intern(sources),
              "L": store.intern(lake), "D": files["data"], "E": store.intern(environment), "X": core}
    if build is not None:
        result["build"] = build
    return result


def artifact_invalidation(graph: dict[str, Any], projection: dict[str, Any], mutated: str) -> dict[str, Any]:
    relative(mutated)
    modules = graph["modules"]
    if mutated not in modules or mutated not in projection["sources"]:
        raise ValueError(f"mutated module missing from full/current build graph: {mutated}")
    affected = {mutated}
    while True:
        added = {name for name, info in modules.items() if affected.intersection(info["imports"])}
        if added <= affected:
            break
        affected.update(added)
    # The full graph finds reverse dependents; only this primary's closure has reusable artifacts.
    included = sorted(affected.intersection(projection["sources"]))
    selected = set(projection["selected_targets"])
    executables = {name: info for name, info in graph["executables"].items()
                   if name in selected and affected.intersection(info["sources"])}
    aggregates = [info for name, info in graph["aggregates"].items()
                  if name in selected and affected.intersection(info["sources"])]
    paths = {path for name in included for path in modules[name]["paths"]}
    paths.update(path for info in [*executables.values(), *aggregates] for path in info["paths"])
    for path in paths:
        relative(path)
        if not path.startswith("build/"):
            raise ValueError(f"project artifact lies outside the pristine build tree: {path}")
    return {"modules": included, "executables": sorted(executables), "paths": sorted(paths)}

