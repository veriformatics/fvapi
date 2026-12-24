#!/usr/bin/env python3
"""P7b Q: what a stage's evidence rests on = its definition (S), environment (E) + the harness (X),
seen passing on both hosts. Source edits need current baselines, not a new qualification."""

import importlib.util
import json
import math
from pathlib import Path
from typing import Any

SPEC = importlib.util.spec_from_file_location("qualification_key", Path(__file__).with_name("mutation-key.py"))
if SPEC is None or SPEC.loader is None:
    raise ValueError("mutation key helper unavailable")
K = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(K)
SCHEMA = 3
PLATFORMS = ("vflab", "ci")
# Each check = the scripts of tests/mutation whose controls pass + whose plants fire.
CHECKS = {
    "raw_status": (("timeout.py",),),
    "selector_differential": (("differential.py",),),
    "boundary": (("cell.py",), ("systemd.py", "boundary")),
    "cleanup": (("systemd.py", "lifecycle"),),
}


def signature(context, name: str) -> str:
    return K.value_sha({"S": K.stage_manifest(context.store, context.stages[name]),
                        "E": context.environments[name], "X": context.core})


def check_signature(context, name: str) -> str:
    """A boundary check speaks for the harness + the environments it ran on and for its own controls."""
    scripts = ["support.py", *(script for script, *_ in CHECKS[name])]
    return K.value_sha({"X": context.core, "E": sorted({K.value_sha(e) for e in context.environments.values()}),
                        "scripts": context.store.inputs([f"tests/mutation/{s}" for s in scripts])})


def empty() -> dict[str, Any]:
    return {"schema": SCHEMA, "platforms": {}}


def validate(document: dict[str, Any], context) -> None:
    if set(document) != {"schema", "platforms"} or document["schema"] != SCHEMA:
        raise ValueError("execution profile qualification incomplete: schema")
    for platform in PLATFORMS:
        evidence = document["platforms"].get(platform)
        if evidence is None:
            raise ValueError(f"execution profile qualification incomplete: {platform}")
        for check in CHECKS:
            record = evidence["checks"].get(check, {})
            if record.get("signature") != check_signature(context, check) or \
                    not K.HEX.fullmatch(str(record.get("log"))):
                raise ValueError(f"execution profile qualification incomplete: {platform}/{check}")
        for name in context.stages:
            record = evidence["stages"].get(name, {})
            if record.get("signature") != signature(context, name) or \
                    not all(K.HEX.fullmatch(str(record.get(field))) for field in ("key", "log")):
                raise ValueError(f"execution profile qualification stale S/E/X: {platform}/{name}")
    for name, stage in context.stages.items():
        # One key = one tree wherever it is built: a check replays stored cells on either host (G4).
        records = [document["platforms"][platform]["stages"][name] for platform in PLATFORMS]
        if stage["kind"] == "build" and len({r["key"] for r in records}) == 1 and \
                len({r.get("outputs") for r in records}) != 1:
            raise ValueError(f"execution profile qualification: two hosts, two build trees: {name}")


def merge(document: dict[str, Any], evidence: dict[str, Any], stages) -> dict[str, Any]:
    """One host's new records over its earlier ones; retired stages leave."""
    result = {"schema": SCHEMA, "platforms": dict(document["platforms"])}
    platform = evidence["platform"]
    if platform not in PLATFORMS:
        raise ValueError(f"unknown qualification platform: {platform}")
    before = result["platforms"].get(platform, {"checks": {}, "stages": {}})
    joined = {**before["stages"], **evidence["stages"]}
    result["platforms"][platform] = {"checks": {**before["checks"], **evidence["checks"]},
                                     "stages": {name: value for name, value in joined.items() if name in stages}}
    return result


def write_caps(root: Path, measured: list[dict[str, Any]]) -> list[str]:
    """Ruled caps: 3 x the largest measured wall + 2 x the largest cgroup peak, over the hosts; the
    floors keep a sub-second stage clear of scheduling noise."""
    changed = []
    for path in sorted((root / "verify/mutation/stages").glob("*.json")):
        stage = json.loads(path.read_bytes())
        records = [m["stages"][stage["name"]] for m in measured if stage["name"] in m["stages"]]
        if not records:
            continue
        caps = {"deadline_s": max(60, math.ceil(3 * max(r["wall_ms"] for r in records) / 1000)),
                "memory_mib": max(1024, math.ceil(2 * max(r["memory_peak_bytes"] for r in records) / 2**20))}
        if stage["caps"] != caps:
            stage["caps"] = caps
            path.write_text(json.dumps(stage, indent=2) + "\n")
            changed.append(f"{stage['name']}: {caps}")
    return changed
