"""Calls that go wrong under the native driver (tables S00-S16, K10, K11; docs/contracts/U4B-native.md § 5): one
session of commands is played once per fault, every call + answer beside the reviewed kernel text; then a second
process without a fault opens what is left. The first process never ends by itself; the second one finds the last
state the first one answered, or the one after the batch that then failed; an init that failed may leave nothing to open.
Then the same session once per cut (V06, V16): FVAPI_STORE_CUT kills the process there, the directory holds the files
of the model stopped at the same point, a second process opens the last state answered or the one under way.

usage: python3 -I tests/store/native/faults.py DRIVER BLIND [--all] [--jobs N] [--list]
DRIVER = fvapi-store-native-conform. Without --all: the first call of each shape, the first + the last of each cut.
--list = every outcome."""

from __future__ import annotations

import argparse
import copy
import os
import re
import shlex
import sys
import tempfile
from collections import Counter
from collections.abc import Callable
from concurrent.futures import ThreadPoolExecutor
from itertools import pairwise
from pathlib import Path
from typing import Any

if len(sys.argv) < 3:
    print(__doc__, file=sys.stderr)
    sys.exit(2)
sys.path.insert(0, str(Path(sys.argv[2]).resolve()))

from TestsU4.image import Image  # noqa: E402
from TestsU4.model import World  # noqa: E402
from TestsU4.oracle import configure, id128  # noqa: E402
from TestsU4.transport import DriverCrash, Failure, Harness, Reply, Session, SetupError  # noqa: E402

# (calls in a row, errno or 0, part): refused, done all the same, cut short, nothing done, a signal 64 | 65 times.
KINDS = {
    "refused": (1, 5, 0),
    "done": (1, 5, 1),
    "short": (1, 0, 1),
    "zero": (1, 0, 0),
    "signal64": (64, 4, 0),
    "signal65": (65, 4, 0),
}
MOVES = ("read", "write", "random")
Cut = tuple[str, int, str]  # hook, occurrence, role or ""


def wrong(value: object) -> str | None:
    """The first error at any depth of an answer."""
    if isinstance(value, dict):
        if (error := value.get("error")) is not None:
            return "/".join(str(part) for part in error.values() if not isinstance(part, dict))
        return next((found for child in value.values() if (found := wrong(child))), None)
    if isinstance(value, list):
        return next((found for child in value if (found := wrong(child))), None)
    return None


def wrapped(driver: Path, root: Path, **told: object) -> Harness:
    script = root.parent / f"{root.name}-{len(told)}.sh"
    words = [f"{name}={value}" for name, value in told.items()]
    words += [str(driver), "dev", "store", "run", "--backend", "native", "--root", str(root)]
    script.write_text(f"#!/bin/sh\nexec env {shlex.join(words)}\n")
    script.chmod(0o755)
    return Harness(script)


class Script:
    """The frames of one session of the model backend + the state after each batch."""

    def __init__(self, s: Session):
        self.frames: list[tuple[Any, Any]] = []
        self.states: list[dict[str, Any]] = []
        self.session = s
        send = s.send

        def recorded(*frame: Any, **attached: Any) -> Reply:
            self.frames.append((copy.deepcopy(frame), attached))
            return send(*frame, **attached)

        s.send = recorded  # type: ignore[method-assign]
        world = World(s)
        self.state(send)
        for number, statement in enumerate(("first", "second"), start=1):
            s.send({"op": "enqueue", "ticket": id128(630000 + number), "command": world.request(statement=statement)})
        s.send({"op": "drain"}).ok()
        self.state(send)
        s.send({"op": "batch", "commands": [world.request(statement="third")]}).ok()
        self.state(send)
        s.send({"op": "close"}).ok()

    def state(self, send: Callable[..., Reply]) -> None:
        self.states.append(send({"op": "pin", "pin": id128(630100 + len(self.states))}).ok()["snapshot"])

    def play(self, s: Session, states: list[dict[str, Any]]) -> str:
        """The first error answered, with its operation; STATES gets the state each frame answers with."""
        first = ""
        for frame, attached in self.frames:
            header = s.send(*frame, **attached).header
            operation, result = frame[0]["op"], header.get("result", {})
            error = wrong(header)
            first = first or (f"{operation} {error}" if error else "")
            states.append(result.get("snapshot", states[-1] if operation != "init" or error else result))
        return first

    def stopped(self, s: Session, cut: Cut) -> dict[str, bytes] | None:
        """The files of the model where CUT stops it; None = nothing is selected there yet."""
        hook, occurrence, role = cut
        for frame, attached in self.frames:
            if "stopped" in s.send(*frame, **attached).header:
                reply = s.send({"op": "export", "include_unselected": True})
                return None if wrong(reply.header) else Image.from_export(reply).files
            if frame[0]["op"] == "configure":
                s.send({"op": "cut", "hook": hook, "occurrence": occurrence, **({"role": role} if role else {})}).ok()
        raise AssertionError(f"the model never reaches {cut}")


def main(driver: Path, everything: bool, listed: bool, jobs: int, work: Path) -> int:
    with Harness(driver).session() as model:
        script = Script(model)

    log = work / "calls"
    with wrapped(driver, work / "clean", FVAPI_CONFORM_LOG=log).session("native") as s:
        clean = script.play(s, [{}])
        events = s.send({"op": "observe"}).ok()["events"]
    calls = [re.sub(r".*StoreNative\.Call\.", "", line.split(" ", 1)[1]) for line in log.read_text().splitlines()]
    if clean:
        print(f"faults: the clean run answered {clean}")
        return 1

    def shape(call: str) -> str:
        return re.sub(r"[0-9a-f]{8,}|\d+", "#", call.split(" -> ")[0])[:90]

    seen: set[str] = set()
    runs = []
    for number, call in enumerate(calls, start=1):
        if not everything and shape(call) in seen:
            continue
        seen.add(shape(call))
        name = call.split(" ", 1)[0]
        runs += [(number, name, kind) for kind in KINDS if kind not in ("short", "zero") or name in MOVES]

    places: dict[tuple[str, str], list[int]] = {}
    for event in events:
        if event["kind"] != "completion":
            hook, role = (event["hook"], "") if event["kind"] == "phase" else (f"{event['kind'][5:]}.{event['call']}", event["role"])
            places.setdefault((hook, role), []).append(event["occurrence"])
    cuts: list[Cut] = [(hook, number, role) for (hook, role), numbers in places.items()
                       for number in (numbers if everything else sorted({numbers[0], numbers[-1]}))]

    def left(root: Path, state: dict[str, Any], trouble: str) -> tuple[bool, str]:
        """What a second process finds of a first one that answered STATE last."""
        with wrapped(driver, root).session("native") as s:
            s.send(configure()).ok()
            reply = s.send({"op": "open"})
        if refused := wrong(reply.header):
            return state == {} and trouble != "", f"{trouble} -> {refused}"
        found = reply.ok()
        nexts = [after for before, after in pairwise(({}, *script.states)) if before == state]
        same = "the state answered" if found == state else "the next state" if found in nexts else "another state"
        return found == state or found in nexts and trouble != "", f"{trouble or 'no error'} -> {same}"

    def one(run: tuple[int, str, str]) -> tuple[bool, str]:
        number, name, kind = run
        count, code, part = KINDS[kind]
        root = work / f"{number}-{kind}"
        s, states = wrapped(driver, root, FVAPI_CONFORM_FAULT=f"{number}:{count}:{code}:{part}").session("native"), [{}]
        try:
            with s:
                first = script.play(s, states)
        except (DriverCrash, Failure, SetupError):
            return False, f"{name} {kind}: the driver ended with {s.process.wait(10)}"
        good, what = left(root, states[-1], first)
        return good, f"{name} {kind}: {what}"

    def killed(cut: Cut) -> tuple[bool, str]:
        name = " ".join((cut[0], cut[2])).strip()
        root = work / f"{name}-{cut[1]}".replace(" ", "-")
        told = ":".join(str(part) for part in cut).rstrip(":")
        s, states = wrapped(driver, root, FVAPI_STORE_CUT=told).session("native"), [{}]
        try:
            with s:
                script.play(s, states)
            return False, f"{name}: outlived"
        except (DriverCrash, Failure, SetupError):
            if (code := s.process.wait(10)) != -9:
                return False, f"{name}: the driver ended with {code}"
        with Harness(driver).session() as model:
            wanted = script.stopped(model, cut)
        files = {str(path.relative_to(root)): path.read_bytes() for path in root.rglob("*") if path.is_file()}
        if wanted is not None and files != wanted:
            return False, f"{name}: other files than the model's"
        good, what = left(root, states[-1], "killed")
        return good, f"{name}: {what}"

    with ThreadPoolExecutor(jobs) as pool:
        results = [*pool.map(one, runs), *pool.map(killed, cuts)]
    failed = sum(not good for good, _ in results)
    for (good, line), times in sorted(Counter(results).items()):
        if listed or not good:
            print(f"{'PASS' if good else 'FAIL'} {times:4d} {line}")
    print(f"faults: calls={len(calls)} runs={len(runs)} cuts={len(cuts)} failed={failed}")
    return 1 if failed or not runs or not cuts else 0


if __name__ == "__main__":
    parser = argparse.ArgumentParser(add_help=False)
    parser.add_argument("driver", type=Path)
    parser.add_argument("blind")
    parser.add_argument("--all", action="store_true")
    parser.add_argument("--list", action="store_true")
    parser.add_argument("--jobs", type=int, default=3)
    asked = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="fvapi-faults-", dir=os.environ.get("FVAPI_NATIVE_DIR")) as place:
        sys.exit(main(asked.driver.resolve(), asked.all, asked.list, asked.jobs, Path(place)))
