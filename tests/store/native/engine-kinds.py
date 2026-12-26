"""Every kind of command through the engine (docs/contracts/U4B-native.md § 5): a session of the pure driver, held to the
blind suite's oracle (the kinds of tests/store/model/active-work.py: a request, new, keyed + repeated; a miss, new +
repeated; claim, release, decline + resolve of a row; admissions with one target, with thirty, of a waiting row; a hit; a
check; a further issuance; provisions; a failure; nothing), then each of its batches, every command with all the objects it
reaches, through an engine (Engine.lean, `recorded`) under the same clock + candidates: the same answers, the same CURRENT;
once more with the audit left out that a hit's + a check's receipt names, which the engine brings itself (R8).
A command that names a record without bytes: the driver answers an error, the engine does not take it on.
Usage (vflab, repo root): python3 -I tests/store/native/engine-kinds.py PROBE DRIVER BLIND"""
from __future__ import annotations

import importlib
import importlib.util
import json
import subprocess
import sys
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
LACKING = {"refused": {"tag": "caller_reference"}}
Source = tuple[str | None, bytes]  # a record's kind, else a blob
Frame = tuple[dict[str, Any], list[tuple[str, bytes]], Any]


def load(name: str, path: Path) -> Any:
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


work = load("active_work", HERE.parent / "model" / "active-work.py")


def digests(value: Any) -> set[str]:
    """Every sha256 it holds anywhere."""
    if isinstance(value, dict):
        own = {value["sha256"]} if isinstance(value.get("sha256"), str) else set()
        return own.union(*(digests(item) for item in value.values()))
    return set().union(*(digests(item) for item in value)) if isinstance(value, list) else set()


def closure(command: dict[str, Any], staged: dict[str, list[Source]]) -> tuple[list[Source], int]:
    """The staged objects a command reaches, how many digests nothing was staged for."""
    found: list[Source] = []
    lost, seen, left = 0, set[str](), sorted(digests(command))
    while left:
        digest = left.pop()
        if digest in seen:
            continue
        seen.add(digest)
        lost += digest not in staged
        for kind, data in staged.get(digest, []):
            found.append((kind, data))
            if kind is not None:
                left += sorted(digests(json.loads(data)))
    return found, lost


def play(ctx: Any, driver: Path) -> list[Frame]:
    """Every frame of the session + its reply."""
    sent: list[Frame] = []
    kind = ctx.transport.Session
    send = kind.send

    def told(self: Any, request: dict[str, Any], bodies: list[tuple[str, bytes]] | None = None) -> Any:
        reply = send(self, request, bodies)
        sent.append((request, bodies or [], reply))
        return reply

    kind.send = told
    try:
        scene = work.Scene(ctx, driver, False, False, {"tail_operations": 1024})
        work.base(scene)
        for command in [work.one(scene, name) for name in work.KINDS]:
            scene.batch([command])
        scene.session.send({"op": "export"})
        scene.close()
    finally:
        kind.send = send
    return sent


def asked_of(ctx: Any, session: list[Frame], audits: bool) -> bytes:
    """The session as the harness takes it; audits: hits + checks bring the audits their receipts name."""
    frame, equal, check = ctx.transport.frame, ctx.transport.equal, ctx.transport.check
    out: list[bytes] = []
    staged: dict[str, list[Source]] = {}
    clock, kinds, lacking, owed = 0, set[str](), 0, 0
    for request, bodies, reply in session:
        match request["op"]:
            case "configure":
                check(not out, "one configuration")
                clock = request["clock_ms"]
                out.append(frame(request))
            case "init":
                out.append(frame(request))
            case "clock":
                clock = request["clock_ms"]
            case "stage":
                staged.setdefault(reply.ok()["reference"]["sha256"], []).append((request.get("kind"), bodies[0][1]))
            case "batch":
                asked: list[dict[str, Any]] = []
                brought: list[tuple[str, bytes]] = []
                for command, result in zip(request["commands"], reply.ok()["results"], strict=True):
                    kinds.add(command["type"])
                    sources, lost = closure(command, staged)
                    if "error" in result and lost:
                        result, lacking = LACKING, lacking + 1
                    if not audits and command["type"] in ("lookup-hit", "check-answer"):
                        brings = [source for source in sources if source[0] != "request-record"]
                        owed += len(sources) - len(brings)
                        sources = brings
                    named: list[dict[str, str]] = []
                    for kind, data in sources:
                        name = f"{len(brought) + 1:032x}"
                        brought.append((name, data))
                        named.append({"id": name} if kind is None else {"id": name, "kind": kind})
                    asked.append({"command": command, "outcome": result, "sources": named})
                out.append(frame({"op": "ask", "clock_ms": clock, "commands": asked}, brought))
            case "export":
                current = importlib.import_module("TestsU4.image").Image.from_export(reply).files["CURRENT"]
                out.append(frame({"op": "end"}, [(f"{1:032x}", current)]))
            case operation:
                check(operation in ("close", "read", "observe"), f"the recorder knows {operation}")
    equal(kinds, {"request", "lookup-hit", "lookup-miss", "check-answer", "row-update", "admit", "issue-reference",
                  "semantic-failure", "provision", "noop"}, "every kind of command")
    equal(lacking, 1, "commands that name what nobody brought")
    equal(owed, 0 if audits else 2, "audits left out")
    return b"".join(out)


def main(argv: list[str]) -> int:
    if len(argv) != 3:
        print(__doc__, file=sys.stderr)
        return 2
    probe, driver, blind = argv
    ctx = work.m4.hp.Ctx(blind)
    session = play(ctx, Path(driver))
    # A probe that hangs is no pass: the limit raises.
    ended = [subprocess.run([probe, "recorded"], input=asked_of(ctx, session, audits), check=False, timeout=400).returncode
             for audits in (True, False)]
    return 0 if ended == [0, 0] else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
