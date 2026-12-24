#!/usr/bin/env python3
"""Mutation-only immutable TestsU3 corpus: exact input/tool key + rehashed output bytes.

The full gate still generates + crosschecks the oracle. Campaigns generate it once before
fvamut snapshots; every mutant runs the unmodified prepared suite/laws/resource checks.
"""

import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent.parent
OUTPUTS = ("json.tsv", "nist.tsv", "monte.tsv", "hash.tsv")


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def key():
    # Workers have no .git. -I scripts consume source/data, never Python bytecode caches.
    paths = [p for p in (ROOT / "TestsU3").rglob("*") if p.is_file() and
             "__pycache__" not in p.parts and p.suffix not in (".pyc", ".pyo")]
    inputs = sorted((p.relative_to(ROOT).as_posix(), sha(p)) for p in paths)
    if not inputs or not (ROOT / "TestsU3/corpus.py").is_file():
        raise ValueError("corpus inputs missing")
    tools = {}
    for name in ("python3", "jq", "sha256sum"):
        path = shutil.which(name)
        if not path:
            raise ValueError(f"corpus tool missing: {name}")
        tools[name] = sha(Path(path).resolve())
    identity = json.dumps({"inputs": inputs, "tools": tools}, sort_keys=True, separators=(",", ":"))
    return hashlib.sha256(identity.encode()).hexdigest()


def validate(directory, identity):
    manifest = json.loads((directory / "manifest.json").read_text())
    if manifest.get("key") != identity or set(manifest.get("outputs", {})) != set(OUTPUTS):
        raise ValueError("corpus key/output inventory mismatch")
    for name in OUTPUTS:
        if sha(directory / name) != manifest["outputs"][name]:
            raise ValueError(f"corpus output hash mismatch: {name}")
    return directory


def prepare():
    identity = key()
    base = ROOT / ".lake/build/mutation-u3-corpus"
    directory = base / identity
    if directory.exists():
        return validate(directory, identity)
    base.mkdir(parents=True, exist_ok=True)
    temporary = Path(tempfile.mkdtemp(prefix="incoming-", dir=base))
    try:
        subprocess.run(["python3", "-I", "TestsU3/corpus.py", str(temporary)], cwd=ROOT,
                       stdout=subprocess.DEVNULL, check=True)
        manifest = {"version": 1, "key": identity,
                    "outputs": {name: sha(temporary / name) for name in OUTPUTS}}
        (temporary / "manifest.json").write_text(json.dumps(manifest, sort_keys=True) + "\n")
        validate(temporary, identity)
        temporary.rename(directory)
        return directory
    finally:
        if temporary.exists():
            shutil.rmtree(temporary)


if __name__ == "__main__":
    try:
        print(prepare())
    except (ValueError, KeyError, OSError, subprocess.SubprocessError) as error:
        print(f"mutation-corpus: {error}", file=sys.stderr)
        sys.exit(2)
