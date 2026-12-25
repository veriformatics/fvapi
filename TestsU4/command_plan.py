"""C01/C06/C07/C09/C10 exact normal headers; independent test-owned serial plan."""

from __future__ import annotations

import copy
from typing import Any

from TestsU4.model import SerialOracle
from TestsU4.oracle import FOUNDER, reference
from TestsU4.transport import check


def batch_plan(oracle: SerialOracle, commands: list[dict[str, Any]]) -> tuple[dict[str, Any], SerialOracle]:
    trial = copy.deepcopy(oracle)
    expected, snapshot = trial.batch(commands)
    results: list[dict[str, Any]] = []
    effects: list[dict[str, Any]] = []
    operation = oracle.state.operation
    for command, exp in zip(commands, expected, strict=True):
        if exp.failure is not None:
            results.append({"error": exp.failure})
            continue
        check(exp.tag in {"created", "replay", "admitted", "issued", "provisioned", "noop"}, "closed source-plan command subset")
        result = {"tag": exp.tag, **copy.deepcopy(exp.extra)}
        row = exp.payload if exp.tag == "replay" else exp.row
        if row is not None:
            result["row"] = {"record": reference("row-revision", row), "payload": copy.deepcopy(row)}
        results.append({"result": result})
        if exp.effect_tag is None:
            continue
        operation += 1
        caller = command.get("caller_id", command.get("context", {}).get("actor", {}).get("caller_id", FOUNDER))
        effect: dict[str, Any] = {"operation": operation, "generation": snapshot["generation"],
                                  "command": exp.effect_tag, "caller_id": caller}
        if exp.audit is not None:
            effect["request"] = reference("request-record", exp.audit)
        if exp.row is not None:
            effect["row"] = reference("row-revision", exp.row)
        if exp.tag == "created":
            check(exp.row is not None, "created source plan has a row")
            assert exp.row is not None
            effect["origin"] = exp.row["origin"]
        if exp.tag == "admitted":
            effect.update(entry=command["entry"], receipt=command["receipt"])
        if exp.tag == "issued":
            effect["receipt"] = command["receipt"]
        if exp.tag == "provisioned":
            effect["descriptor"] = command["record"]
        effects.append(effect)
    return {"results": results, "snapshot": snapshot, "effects": effects}, trial
