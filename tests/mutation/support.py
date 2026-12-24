#!/usr/bin/env python3
"""Shared by the qualification controls: the real launcher + profile, its engine calls stubbed (a
control runs no mutant), one mechanism at a time replaced by a planted defect."""

import argparse
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
from typing import Any

ROOT = Path(__file__).resolve().parents[2]


def load(name: str, path: Path) -> Any:
    spec = importlib.util.spec_from_file_location(name, path)
    if spec is None or spec.loader is None:
        raise ValueError(f"module unavailable: {path}")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


CELL = load("fvapi_mutation_cell", ROOT / "tools/mutation-cell.py")


class ControlRunner(CELL.Runner):
    """`patch` overrides unit settings (`extra_bind` adds one mount); `pid1` plants another first process."""

    def __init__(self, profile, output_root, patch=None, pid1=None):
        super().__init__(profile, ["no-engine"], {}, output_root)
        self.patch = patch or {}
        if pid1 is not None:
            self.profile = dict(profile, execution=dict(profile["execution"], pid1=pid1))

    def engine(self, command, *paths):
        if command != "classify":
            raise ValueError("controls run unmutated cells alone")
        terminal = json.loads(Path(paths[0]).read_bytes())["terminal"]
        status = "inconclusive" if terminal["kind"] in ("timeout", "resource") else \
            "pass" if terminal == {"kind": "exit", "rc": 0} else "setup"
        return {"status": status, "reason": terminal["kind"], "witness": None}

    def systemd_settings(self, *args):
        settings = super().systemd_settings(*args)
        for key, value in self.patch.items():
            if key == "extra_bind":
                settings["BindReadOnlyPaths"] += " " + value
            else:
                settings[key] = value
        return settings


def request(identity, inputs, argv, *, kind="test", deadline=90, memory=256, **fields) -> dict[str, Any]:
    return {"id": identity, "mutant": None, "artifacts": None, "key_manifest_refs": {},
            "classification": {"listing": None},
            "stage": {"name": "control", "kind": kind, "argv": argv, "targets": [],
                      "deadline_s": deadline, "memory_mib": memory, "env": {}},
            "inputs": {"path": str(inputs), "sha256": CELL.tree_sha256(inputs)}, **fields}


def parented() -> int | None:
    """Cells live in a mutation parent's unit: outside one, this command runs again inside it."""
    if os.environ.get("FVAPI_MUTATION_PARENT"):
        return None
    return CELL.lifetime().run([sys.executable, "-I", "-B", *sys.argv], 5400, "12G")


def main(modes) -> int:
    """`modes` = one function of the work directory, or a table of them chosen by the first argument."""
    rc = parented()
    if rc is not None:
        return rc
    parser = argparse.ArgumentParser()
    if isinstance(modes, dict):
        parser.add_argument("mode", choices=modes)
    parser.add_argument("--work", required=True, type=Path)
    args = parser.parse_args()
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    try:
        (modes[args.mode] if isinstance(modes, dict) else modes)(work)
        return 0
    except (ValueError, KeyError, OSError, subprocess.SubprocessError) as error:
        print(f"{Path(sys.argv[0]).stem}: {error}", file=sys.stderr)
        return 1
