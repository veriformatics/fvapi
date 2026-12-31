"""Entries with checkers for the tests of checks (docs/contracts/U10-check.md I): two packages built once, exports, programs
+ bundles of their checkers, the state of a service whose store has them."""

from __future__ import annotations

import json
import os
import shutil
import subprocess
import sys
from collections.abc import Sequence
from dataclasses import dataclass
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT), str(ROOT / "tests/serve"), str(ROOT / "tests/bundle"), str(ROOT / "tests/client")]
import bundles  # noqa: E402
import live  # noqa: E402
import real  # noqa: E402

from TestsU4.candidates import Candidates  # noqa: E402
from TestsU4.oracle import configure as configure  # noqa: E402
from TestsU4N.binding import Trial  # noqa: E402
from TestsU7.reference import canonical as canonical  # noqa: E402
from TestsU7.reference import keyfile  # noqa: E402
from TestsU7.store import CALLER, STORE, TOKEN, Founder  # noqa: E402

TARGETS = json.loads((ROOT / "verify/profile.json").read_text())["comparator"]["targets"]


def output(argv: Sequence[str | Path], **more: Any) -> str:
    done = subprocess.run(argv, capture_output=True, text=True, **more)
    if done.returncode:
        raise RuntimeError(f"{argv[:4]}: {done.returncode} {done.stdout[-600:]} {done.stderr[-1200:]}")
    return done.stdout


class Package:
    """A directory's sources + the kit as a package of their own, as an archive has them, built."""

    def __init__(self, at: Path, sources: Path, module: str) -> None:
        self.at, self.module = at, module
        at.mkdir(parents=True)
        for file in [*sources.iterdir(), ROOT / "FvapiKit.lean", ROOT / "lean-toolchain"]:
            shutil.copy(file, at / file.name)
        self.names = sorted(file.name for file in at.iterdir())
        output(["lake", "build", "--quiet", module], cwd=at)
        self.env = {**os.environ, "LEAN_PATH": str(at / ".lake/build/lib/lean")}
        self.prefix = Path(output(["lean", "--print-prefix"], cwd=at).strip())

    def export(self, *names: str) -> bytes:
        """What the bundle of an entry has: its theorem, its checker, what a certificate needs of the kit."""
        return output([self.prefix / "bin/leanexport", self.module, "--", *names, "FvapiKit.answer", "FvapiKit.input",
                       *real.AXIOMS, *TARGETS], env=self.env).encode()

    def program(self, checker: str) -> Path:
        out = self.at / f"{checker}.program"
        if not out.exists():
            output(["bash", ROOT / "tools/checker-program.sh", self.at, self.module, checker, out])
        return out


@dataclass
class Stock:
    """An entry of the service's store: its bundle; its checker's program, where it has one."""

    made: real.Made
    program: Path | None

    @property
    def id(self) -> str:
        return self.made.own["id"]

    @property
    def spec(self) -> str:
        return self.made.own["targets"][0]["spec_id"]

    @property
    def name(self) -> str:
        """Of the archive."""
        return bundles.sha256(self.made.archive)


class Shop:
    def __init__(self, work: Path) -> None:
        self.bench = real.Bench(work / "bench", live.FVAPI)
        self.balance = Package(work / "balance", ROOT / "tests/check/entry", "Balance")
        self.odd = Package(work / "odd", ROOT / "tests/check/odd", "Odd")

    def digest(self, package: Package, theorem: str) -> str:
        return output([live.FVAPI, "digest", package.at / f"{package.module}.lean", theorem], env=package.env).strip()

    def entry(self, spec: str, checker: str = "", theorem: str = "", coverage: str = "full") -> Stock:
        """The entry `vf.SPEC` with this checker."""
        package = self.odd if checker.startswith("Odd.") else self.balance
        own = {"id": f"vf.{spec}", "revision": 1, "title": "A synthetic entry", "kind": "checker" if checker else "theorem",
               "claim": "Accepted: the weights of every row add up to 0.",
               "subject": {"name": spec, "artifact_sha256": bundles.sha256(spec.encode())},
               "targets": [{"spec_id": spec, "module": package.module, "declaration": theorem or "Odd.vouched",
                            "statement_digest": self.digest(package, theorem) if theorem else "sd1:" + bundles.sha256(spec.encode())}],
               "toolchain": "leanprover/lean4:v4.35.0", "licence_spdx": "Apache-2.0",
               "terms": "provisional: internal evaluation only"}
        if checker:
            own["checker"] = {"spec_id": spec, "declaration": checker, "coverage": coverage}
        files = [(name, (package.at / name).read_bytes()) for name in package.names]
        export = package.export(*[name for name in (theorem, checker) if name])
        return Stock(self.bench.lay(own, files, export, real.AXIOMS), package.program(checker) if checker else None)


class Shelf(Founder):
    """The seed's synthetic entry stands for a bundle's own, its checker too."""

    made: real.Made

    def stage_blob(self, data: bytes) -> dict[str, Any]:
        return super().stage_blob(self.made.archive if data.startswith(b"synthetic public archive ") else data)

    def stage_record(self, kind: str, p: dict[str, Any]) -> dict[str, Any]:
        own = self.made.own
        if kind == "admission-receipt":
            p["binding"].update(subject=own["subject"], unpacked_bytes=sum(len(text) for _, text in self.made.files))
        if kind == "entry-revision":
            told = ("title", "claim", "toolchain", "licence_spdx", "terms", "checker")
            p.update({name: own[name] for name in told if name in own})
        return super().stage_record(kind, p)


def session(work: Path, state: Path) -> Any:
    """The test driver over the store of a service that has ended."""
    return Trial(live.FVAPI, work, work / "unused", work, timeout=60).session(state / STORE, record=False)


def programmed(state: Path, stock: Stock, text: str | None = None) -> Path:
    """The checker's program in its place, or a script in its stead: a new file under the old name."""
    place = state / "programs" / stock.name
    place.mkdir(mode=0o700, parents=True, exist_ok=True)
    fresh = place / "fresh"
    if text is None:
        assert stock.program is not None
        shutil.copy(stock.program, fresh)
    else:
        fresh.write_text(text)
    fresh.chmod(0o555)
    fresh.replace(place / "program")
    return place


def stocked(work: Path, stocks: Sequence[Stock]) -> Path:
    """The state of a service whose store has these entries; beside it their pieces, programs + exports."""
    state = work / "state"
    state.mkdir(mode=0o700)
    with session(work, state) as driver:
        world = Shelf(driver, store_id=STORE, founder=CALLER)
        facts = Candidates(world)
        world.made = stocks[0].made
        world.batch([{"type": "provision", "caller_id": CALLER, "record": ref} for ref in facts.descriptors()])
        for stock in stocks:
            world.made = stock.made
            draft = facts.draft(stock.id, 1, checker=stock.program is not None, targets=stock.made.own["targets"])
            world.batch([facts.admit(draft)])
        world.close()
    keys = state / "keys.json"
    keys.write_bytes(keyfile(TOKEN, CALLER, STORE))
    keys.chmod(0o600)
    for stock in stocks:
        for piece in stock.made.pieces:
            name = bundles.sha256(piece)
            file = state / "pieces" / name[:2] / name[2:]
            file.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
            file.write_bytes(piece)
        if stock.program is not None:
            (programmed(state, stock) / "export").write_bytes(stock.made.export)
    return state


class Export:
    """An export's constants by name: `at[NAME]` = its record, to be changed in place."""

    def __init__(self, text: bytes) -> None:
        self.lines: list[dict[str, Any]] = [json.loads(line) for line in text.decode().splitlines()]
        self.names, self.at = {0: ""}, dict[str, dict[str, Any]]()
        for line in self.lines:
            if "in" in line:
                part = line.get("str") or line["num"]
                self.names[line["in"]] = f"{self.names[part['pre']]}.{part['str'] if 'str' in part else part['i']}".lstrip(".")
            for kind in ("def", "thm", "axiom", "opaque"):
                if kind in line:
                    self.at[self.names[line[kind]["name"]]] = line[kind]
            for kind in ("types", "ctors", "recs"):
                self.at.update({self.names[one["name"]]: one for one in line.get("inductive", {}).get(kind, [])})

    def text(self) -> bytes:
        return b"".join(json.dumps(line, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode() + b"\n" for line in self.lines)

    def type(self, name: str) -> str:
        """A digest of this constant's type: equal terms give the same one, the names of what they bind aside."""
        held: dict[str, dict[int, str]] = {"il": {0: "0"}, "ie": {}}

        def told(kind: str, part: Any) -> str:
            # Which numbers stand for a name, a level, a term.
            where = {"const": {"name": "in", "us": "il"}, "app": {"fn": "ie", "arg": "ie"}, "lam": {"type": "ie", "body": "ie"},
                     "forallE": {"type": "ie", "body": "ie"}, "letE": {"type": "ie", "value": "ie", "body": "ie"}, "sort": "il",
                     "proj": {"typeName": "in", "struct": "ie"}, "succ": "il", "max": "il", "imax": "il", "param": "in"}.get(kind)

            def one(into: str, number: Any) -> Any:
                if isinstance(number, list):
                    return [one(into, item) for item in number]
                return self.names[number] if into == "in" else held[into][number]
            if isinstance(where, str):
                part = one(where, part)
            elif where is not None:
                part = {key: one(where[key], value) if key in where else value for key, value in part.items()
                        if key in where or key in ("idx", "nondep")}
            return bundles.sha256(json.dumps([kind, part]).encode())
        for line in self.lines:
            for index in ("il", "ie"):
                if index in line:
                    kind = next(key for key in line if key != index)
                    held[index][line[index]] = told(kind, line[kind])
        return held["ie"][self.at[name]["type"]]


def certificate(folder: Path, data: bytes, export: Path, checker: str, verdict: str, output: Any, *,
                axioms: Sequence[str] = real.AXIOMS, given: Path | None = None,
                targets: Sequence[str] = TARGETS) -> tuple[int, dict[str, Any]]:
    """The maker's exit + word about this answer; FOLDER/export = the certificate, but where one is given."""
    folder.mkdir()
    (folder / "input").write_bytes(data)
    asked = {"axioms": list(axioms), "certificate": str(given) if given else None, "declaration": checker, "export": str(export),
             "output": output, "targets": list(targets), "verdict": verdict}
    done = subprocess.run([live.FVAPI.parent / "fvapi-digest", "--certificate", folder], input=canonical(asked) + b"\n",
                          capture_output=True, timeout=120)
    try:
        return done.returncode, json.loads(done.stdout)
    except ValueError:
        return done.returncode, {"stdout": done.stdout[-600:], "stderr": done.stderr[-600:]}


def document(rows: list[list[int]], **more: Any) -> bytes:
    return json.dumps({**more, "rows": [{"weights": row} for row in rows]}, separators=(",", ":"), ensure_ascii=False).encode()
