#!/usr/bin/env python3
"""P7b I/G: the strict canonical table: typed witnesses, baselines, outcomes, drift, the G4 sample."""

import hashlib
import importlib.util
import json
from pathlib import Path
from typing import Any


def load_helper(name: str) -> Any:
    path = Path(__file__).with_name(name + ".py")
    spec = importlib.util.spec_from_file_location(name.replace("-", "_"), path)
    if spec is None or spec.loader is None:
        raise ValueError(f"mutation helper missing: {path}")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


K = load_helper("mutation-key")
SCHEMA = "fvapi.mutation.table.v3"
SAMPLER = "sha256-rank-v1"
DECISIVE = ("killed", "unviable", "downstream-unviable")
STATUSES = {"pass", *DECISIVE, "inconclusive"}
PASS = {"kind": "exit", "rc": 0}


def no_duplicates(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    result: dict[str, Any] = {}
    for name, value in pairs:
        if name in result:
            raise ValueError(f"duplicate JSON member: {name}")
        result[name] = value
    return result


def read_document(path: Path) -> dict[str, Any]:
    raw = path.read_bytes()
    value = json.loads(raw, object_pairs_hook=no_duplicates)
    if K.canonical(value) != raw:
        raise ValueError(f"noncanonical encoding: {path}")
    return value


def empty_table() -> dict[str, Any]:
    return {"schema": SCHEMA, "sampler": SAMPLER, "rows": [], "baselines": {}, "manifests": {}}


def cell_id(mutant: str | None, stage: str) -> str:
    return f"{mutant or 'baseline'}/{stage}"


def signature(cell: dict[str, Any]) -> tuple[str, str | None]:
    witness = cell.get("witness")
    return cell["status"], None if witness is None else witness["class"]


def require_stable(stored: dict[str, Any], observed: dict[str, Any], cause: str) -> None:
    if signature(stored) != signature(observed):
        raise ValueError(f"{cause}: status/witness-class drift: {signature(stored)} -> {signature(observed)}")
    if stored.get("outputs") != observed.get("outputs"):
        raise ValueError(f"{cause}: two build trees: {stored.get('outputs')} -> {observed.get('outputs')}")


def validate_cell(cell: dict[str, Any], expected: dict[str, Any], name: str) -> None:
    """One execution's evidence against the current expectation. The key holds every input of the
    execution (stage, sources, options, data, environment, harness, edits), so an equal key = the same
    invocation; terminal state, status + witness must then agree with each other as E3 maps them."""
    if not isinstance(cell, dict) or set(cell) - {"terminal", "witness", "outputs", "from"} != {"key", "status", "log"}:
        raise ValueError(f"cell schema: {name}")
    if cell["key"] != expected["key"]:
        raise ValueError(f"stale cell: {name}")
    status, terminal, witness = cell["status"], cell.get("terminal", PASS), cell.get("witness")
    if status not in STATUSES:
        raise ValueError(f"cell setup/incomplete: {name} ({status})")
    if not isinstance(cell["log"], str) or not K.HEX.fullmatch(cell["log"]):
        raise ValueError(f"cell log sha256: {name}")
    kind = expected["kind"]
    # A test starts from the tree its build exported, a mutant's build from its stage's unmutated one;
    # a build exports a tree for the cells that start from it, never where it is itself the witness.
    if ("from" in cell) != (kind == "test" or expected["mutant"] is not None) or \
            ("outputs" in cell) != (kind == "build" and status == "pass" and (
                expected["mutant"] is None or not expected["witness"])) or \
            any(not isinstance(cell[f], str) or not K.HEX.fullmatch(cell[f]) for f in ("from", "outputs") if f in cell):
        raise ValueError(f"cell artifact trees: {name}")
    if status == "pass":
        if "terminal" in cell or witness is not None:
            raise ValueError(f"passing cell terminal/witness mismatch: {name}")
        return
    if set(terminal) != {"kind", "rc"} or terminal["kind"] not in ("exit", "timeout", "resource") or terminal == PASS:
        raise ValueError(f"cell launcher/setup failure: {name}")
    rc = terminal["rc"]
    if terminal["kind"] == "exit" and type(rc) is not int:
        raise ValueError(f"cell exit without a status: {name}")
    ordinary = terminal["kind"] == "exit" and 0 < rc < 128
    if status == "inconclusive":
        # A crash, a deadline or exhausted memory; a build may also end on a resource diagnostic.
        if witness is not None or (ordinary and kind == "test" and rc != 3):
            raise ValueError(f"inconclusive cell terminal/witness mismatch: {name}")
        return
    if not ordinary:
        raise ValueError(f"decisive cell has no ordinary nonzero exit: {name}")
    if not isinstance(witness, dict) or set(witness) != {"class", "stage", "diagnostic", "killer"} or \
            witness["stage"] != expected["stage"] or not isinstance(witness["killer"], str):
        raise ValueError(f"typed witness schema/stage: {name}")
    if kind == "test":
        if status != "killed" or witness["class"] != "test" or rc != 1 or witness["diagnostic"] is not None:
            raise ValueError(f"test kill requires assertion rc 1: {name}")
        return
    diagnostic = witness["diagnostic"]
    if witness["class"] != ("proof" if status == "killed" else status) or not isinstance(diagnostic, dict) or \
            set(diagnostic) != {"file", "line", "column", "kind"} or \
            type(diagnostic["line"]) is not int or diagnostic["line"] < 1 or \
            type(diagnostic["column"]) is not int or diagnostic["column"] < 0:
        raise ValueError(f"build witness class/diagnostic: {name}")
    if diagnostic["file"] not in expected["sources"]:
        raise ValueError(f"build diagnostic module is outside the current build closure: {name}")
    if (diagnostic["kind"] in ("theorem", "example", "guard")) != (status == "killed") or \
            (status != "killed" and (diagnostic["file"] == expected["file"]) != (status == "unviable")):
        raise ValueError(f"build diagnostic declaration kind/class mismatch: {name}")


def require_baseline(cells: dict[str, Any], expected: dict[str, Any], name: str) -> dict[str, Any]:
    if name not in cells:
        raise ValueError(f"baseline missing: {name}")
    cell, build = cells[name], expected[name]["build"]
    validate_cell(cell, expected[name], cell_id(None, name))
    if cell["status"] != "pass":
        raise ValueError(f"baseline failed: {name}: no mutant evidence")
    if build is not None and cell["from"] != require_baseline(cells, expected, build)["outputs"]:
        raise ValueError(f"baseline did not start from its build's tree: {name}")
    return cell


def outcome(cells: dict[str, Any], applicable: dict[str, Any], baselines: dict[str, Any],
            expected: dict[str, Any], identity: str) -> str | None:
    """A row's outcome from its cells, None while a survivor's evidence is incomplete. The first
    decisive cell ends a pipeline, so a decisive row holds that cell + the build it consumed; any
    other row covers every applicable stage, a test through its own cell or its build's failure to
    decide."""
    for name, cell in cells.items():
        if name not in applicable:
            raise ValueError(f"retired/inapplicable stage: {identity}: {name}")
        validate_cell(cell, applicable[name], f"{identity}/{name}")
        base = require_baseline(baselines, expected, name)
        build = applicable[name]["build"]
        if build is not None and cells.get(build, {}).get("status") != "pass":
            raise ValueError(f"test evidence without its passing mutant build: {identity}/{name}")
        if cell["from"] != (base if build is None else cells[build])["outputs"]:
            raise ValueError(f"cell did not start from its producer's tree: {identity}/{name}")
    decisive = [name for name, cell in cells.items() if cell["status"] in DECISIVE]
    if decisive:
        if len(decisive) != 1:
            raise ValueError(f"several decisive cells: {identity}")
        name = decisive[0]
        if set(cells) != {name, applicable[name]["build"]} - {None}:
            raise ValueError(f"decisive row holds other cells: {identity}")
        return cells[name]["status"]
    undecided = False
    for name, stage in applicable.items():
        if not stage["witness"]:
            continue
        cell = cells.get(name)
        if cell is None:
            cell = cells.get(stage["build"] or "")
            if cell is None or cell["status"] != "inconclusive":
                return None
        undecided = undecided or cell["status"] == "inconclusive"
    needed = {n for name, s in applicable.items() if s["witness"] and name in cells for n in (name, s["build"])}
    extra = [name for name in cells if name not in needed and cells[name]["status"] == "pass"]
    if extra:
        raise ValueError(f"unused build evidence: {identity}: {extra}")
    return "inconclusive" if undecided else "survived"


def validate_shape(table: dict[str, Any]) -> None:
    if set(table) != {"schema", "sampler", "rows", "baselines", "manifests"} or \
            table["schema"] != SCHEMA or table["sampler"] != SAMPLER:
        raise ValueError("table schema/sampler")
    ids = [row["id"] for row in table["rows"]]
    if ids != sorted(ids) or len(set(ids)) != len(ids):
        raise ValueError("duplicate/noncanonical row order")
    for row in table["rows"]:
        if set(row) != {"id", "mutant", "outcome", "cells", "ruling"} or not row["cells"]:
            raise ValueError(f"table row schema: {row['id']}")
    for digest, manifest in table["manifests"].items():
        if K.manifest_sha(manifest) != digest:
            raise ValueError(f"corrupted key manifest: {digest}")


def cells_of(table: dict[str, Any]) -> dict[str, tuple[dict[str, Any] | None, str, dict[str, Any]]]:
    """Every stored execution by identity, with its row (None = a baseline): the G4 population."""
    result: dict[str, tuple[dict[str, Any] | None, str, dict[str, Any]]] = {
        cell_id(None, name): (None, name, cell) for name, cell in table["baselines"].items()}
    for row in table["rows"]:
        for name, cell in row["cells"].items():
            result[cell_id(row["mutant"], name)] = (row, name, cell)
    return result


def sampler(identities: list[str], table_bytes: bytes) -> list[str]:
    if len(set(identities)) != len(identities):
        raise ValueError("duplicate sampler cell identity")
    seed = hashlib.sha256(table_bytes).digest()[:8]
    # sha256-rank-v1: all identities participate; sorted ties make the order total.
    ordered = sorted(sorted(identities), key=lambda identity: (K.sha(seed + identity.encode()), identity))
    return ordered[:min(3, len(ordered))]


def check_table(table: dict[str, Any], context: Any, ruled: Any) -> dict[str, Any]:
    """G2 + G3; `ruled(row, identity)` = the validated ruling of a survivor, the known one of a killed
    mutant or None."""
    validate_shape(table)
    rows = {row["id"]: row for row in table["rows"]}
    for group in sorted({row["group"] for row in context.inventory.values()}):
        missing = [i for i, row in context.inventory.items() if row["group"] == group and i not in rows]
        if missing:
            raise ValueError(f"inventory {group}: missing={len(missing)}: {missing[0]}")
    retired = sorted(set(rows) - set(context.inventory))
    if retired:
        raise ValueError(f"inventory: retired/extra={len(retired)}: {retired[0]}")
    if set(table["baselines"]) != set(context.baselines):
        raise ValueError(f"baseline inventory: {sorted(set(table['baselines']) ^ set(context.baselines))}")
    for name in context.baselines:
        require_baseline(table["baselines"], context.baselines, name)
    counts: dict[str, int] = {}
    witnesses = {"test": 0, "proof": 0}
    for identity, expected in sorted(context.inventory.items()):
        row = rows[identity]
        if row["mutant"] != expected["mutant"]:
            raise ValueError(f"stale mutant identity: {expected['group']}: {identity}")
        result = outcome(row["cells"], context.applicable(expected), table["baselines"], context.baselines, identity)
        if result is None or result != row["outcome"]:
            raise ValueError(f"row outcome mismatch/incomplete: {identity}: recorded {row['outcome']}, cells {result}")
        ruling = ruled(row)
        if result in DECISIVE:
            if row["ruling"] is not None:
                raise ValueError(f"decisive row retained ruling: {identity}")
            if result == "killed":
                if ruling is not None and ruling["verdict"] == "equivalent":
                    raise ValueError(f"ruling defect: equivalent mutant killed; ledger + retire ruling: {identity}")
                witness = next(c["witness"] for c in row["cells"].values() if c["status"] == "killed")
                witnesses[witness["class"]] += 1
        elif ruling is None or row["ruling"] != ruling["key"]:
            raise ValueError(f"unruled survivor: {identity}")
        counts[result] = counts.get(result, 0) + 1
    viable = len(rows) - counts.get("unviable", 0) - counts.get("downstream-unviable", 0)
    return {"outcomes": counts, "witnesses": witnesses,
            "score": None if viable == 0 else round(counts.get("killed", 0) / viable, 4)}


def changed_inputs(old: str, new: str, old_nodes: dict[str, dict[str, str]],
                   new_nodes: dict[str, dict[str, str]], prefix: str = "") -> list[dict[str, Any]]:
    before, after = old_nodes.get(old), new_nodes.get(new)
    if before is None or after is None:
        return [{"label": prefix.rstrip("/"), "before": old, "after": new}]
    result = []
    for label in sorted(before.keys() | after.keys()):
        left, right = before.get(label), after.get(label)
        if left == right:
            continue
        path = prefix + label
        if left in old_nodes and right in new_nodes:
            result += changed_inputs(left, right, old_nodes, new_nodes, path + "/")
        else:
            result.append({"label": path, "before": left, "after": right})
    return result
