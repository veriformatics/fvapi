#!/usr/bin/env python3
"""The client's re-check with Lean's own tools + all six kernels (contract docs/contracts/U9-client.md D, H2): a small
package over Std, its export in a bundle whose pieces lie in the cache already, statements of a caller about it.

usage: real.py FVAPI [LABEL ...]
"""

from __future__ import annotations

import copy
import json
import os
import shutil
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tests/bundle"))
import bundles  # noqa: E402

DEFINITION = """namespace Mine
def twice (n : Nat) : Nat := n + n
end Mine
"""
PACKAGE = f"""import Std
{DEFINITION}
theorem Lib.doubled (n : Nat) : Mine.twice n = 2 * n := by unfold Mine.twice; omega
theorem Lib.first.{{v, u}} {{A : Type u}} {{B : Type v}} (a : A) (b : B) : (a, b).1 = a := rfl
theorem Lib.swapped (p q : Prop) (h : p ↔ q) : p = q := propext h
"""
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
KERNELS = ["leanchecker", "leanchecker-paranoid", "lean4lean", "nanoda", "con-leche", "con-ron"]


@dataclass
class Made:
    """A bundle: as a directory, as an archive, the export that its manifest names."""

    folder: Path
    own: dict[str, Any]
    files: bundles.Files
    archive: bytes
    export: bytes
    pieces: list[bytes]


def limited(file: Path, **caps: int) -> Path:
    """The shipped profile with other limits."""
    profile = json.loads((ROOT / "verify/profile.json").read_text())
    profile["caps"] |= caps
    del profile["id"]
    profile["id"] = "sha256:" + bundles.sha256(bundles.canonical(profile))
    file.write_text(json.dumps(profile))
    return file


@dataclass
class Told:
    """One run of the program."""

    code: int
    value: dict[str, Any]
    words: str
    took: float


class Bench:
    """The package compiled once, bundles of its theorems, a cache."""

    def __init__(self, work: Path, program: Path) -> None:
        self.work, self.program = work, program.resolve()
        work.mkdir(exist_ok=True)
        self.prefix = Path(self.output(["lean", "--print-prefix"], cwd=ROOT).strip())
        self.targets = json.loads((ROOT / "verify/profile.json").read_text())["comparator"]["targets"]
        (work / "Lib.lean").write_text(PACKAGE)
        self.output([str(self.prefix / "bin/lean"), "-o", "Lib.olean", "Lib.lean"], cwd=work)
        self.cache = work / "cache"
        self.before: list[str] = []  # stands in front of the program
        self.patience = 1800

    def output(self, argv: list[str], **more: Any) -> str:
        done = subprocess.run(argv, capture_output=True, text=True, **more)
        if done.returncode:
            raise RuntimeError(f"{argv[:3]}: {done.returncode} {done.stderr[-800:]}")
        return done.stdout

    def export(self, name: str, axioms: list[str]) -> bytes:
        return self.output([str(self.prefix / "bin/leanexport"), "Lib", "--", name, *axioms, *self.targets],
                           env={**os.environ, "LEAN_PATH": str(self.work)}).encode()

    def digest(self, name: str) -> str:
        return self.output([str(self.program), "digest", str(self.work / "Lib.lean"), name]).strip()

    def bundle(self, name: str, axioms: list[str], claim: str = "") -> Made:
        spec = name.lower()
        own = {"id": f"vf.{spec}", "revision": 1, "title": "A small package", "kind": "theorem", "claim": claim or f"It holds {name}.",
               "subject": {"name": "Lib", "artifact_sha256": bundles.sha256(name.encode())},
               "targets": [{"spec_id": spec, "statement_digest": self.digest(name), "module": "Lib", "declaration": name}],
               "toolchain": "leanprover/lean4:v4.35.0", "licence_spdx": "Apache-2.0",
               "terms": "provisional: internal evaluation only"}
        return self.lay(own, [("Lib.lean", PACKAGE.encode())], self.export(name, axioms), axioms)

    def lay(self, own: dict[str, Any], files: bundles.Files, held: bytes, axioms: list[str]) -> Made:
        """This entry's bundle, its files in a directory."""
        made = bundles.manifest(own, files, [bundles.export(held, axioms)])
        at = self.work / own["id"]
        shutil.rmtree(at, ignore_errors=True)
        at.mkdir()
        files = [("manifest.json", bundles.canonical(made)), *files]
        for path, text in files:
            (at / path).parent.mkdir(parents=True, exist_ok=True)
            (at / path).write_bytes(text)
        pieces = [held[start:start + bundles.PIECE] for start in range(0, len(held), bundles.PIECE)]
        return Made(at, own, files, bundles.archive(files), held, pieces)

    def keep(self, made: Made) -> None:
        for piece in made.pieces:
            name = bundles.sha256(piece)
            (self.cache / "objects" / name[:2]).mkdir(parents=True, exist_ok=True)
            (self.cache / "objects" / name[:2] / name[2:]).write_bytes(piece)

    def statement(self, label: str, text: str) -> Path:
        file = self.work / f"{label}.lean"
        file.write_text(text)
        return file

    def run(self, *args: str | Path, **env: str) -> subprocess.CompletedProcess[str]:
        return subprocess.run([*self.before, self.program, *args], capture_output=True, text=True, timeout=self.patience,
                              env={**os.environ, "FVAPI_CACHE": str(self.cache), **env})

    def speaking(self, label: str, words: str) -> Bench:
        """This bench with a program whose helper is followed by these words on the same stream."""
        folder = self.work / f"speaking-{label}"
        folder.mkdir()
        shutil.copy2(self.program, folder)
        helper = folder / "fvapi-digest"
        helper.write_text(f'#!/bin/bash\n[ "$1" = --challenge ] || exec "{self.program.with_name(helper.name)}" "$@"\n'
                          f'"{self.program.with_name(helper.name)}" "$@" || exit\n{words}\n')
        helper.chmod(0o755)
        one = copy.copy(self)
        one.program = folder / self.program.name
        return one

    def ask(self, *args: str | Path, **env: str) -> Told:
        start = time.monotonic()
        done = self.run("--json", *args, **env)
        took = time.monotonic() - start
        try:
            value = json.loads(done.stdout)
        except ValueError:
            value = {"stdout": done.stdout}
        return Told(done.returncode, value, done.stderr, took)


@dataclass
class Run:
    """A statement about the package + what has to come of it."""

    label: str
    about: str
    text: str
    code: int
    causes: list[str]
    accepted: list[str]
    more: list[str] = field(default_factory=list)
    env: dict[str, str] = field(default_factory=dict)
    own: bool = False
    permitted: list[str] | None = None
    modules: list[str] = field(default_factory=list)
    behind: str = ""  # what the helper's stream goes on with behind its last word


OWN = "import Std\n" + DEFINITION
RUNS = [
    Run("yes", "Lib.doubled", OWN + "theorem wanted (n : Nat) : Mine.twice n = 2 * n := by sorry\n", 0, [], KERNELS,
        permitted=AXIOMS),
    # The package's labels the other way round (one put in behind the other gives another statement), no axiom permitted,
    # the caller's own export.
    Run("labels", "Lib.first",
        "theorem mine.{u, v} {A : Type v} {B : Type u} (x : A) (y : B) : (x, y).1 = x := by sorry\n", 0, [], KERNELS,
        ["--axioms", ""], own=True, permitted=[]),
    # An export that gives the theorem one label twice.
    Run("twice", "Lib.twice",
        "theorem mine.{u, v} {A : Type v} {B : Type u} (x : A) (y : B) : (x, y).1 = x := by sorry\n", 1,
        ["challenge_mismatch"], []),
    # Over the package itself, a subset of the axioms, from the shell of a project on another release.
    Run("elsewhere", "Lib.swapped", "import Lib\ntheorem wanted (p q : Prop) (h : p ↔ q) : p = q := by sorry\n", 0, [],
        KERNELS, ["--axioms", "Quot.sound,propext"], {"LEAN_PATH": "{work}", "LEAN_SYSROOT": "{other}",
                                                      "LAKE_HOME": "{other}", "PATH": "{other}/bin:{path}",
                                                      "FVAPI_PROFILE": "{telling}"},
        permitted=["propext"], modules=["Lib"]),
    Run("other", "Lib.doubled", OWN + "theorem wanted (n : Nat) : Mine.twice n = 3 * n := by sorry\n", 1,
        ["challenge_mismatch"], []),
    # The same words over another definition: the digest is the same, the theorem is another one.
    Run("words", "Lib.doubled",
        OWN.replace("n + n", "2 * n") + "theorem wanted (n : Nat) : Mine.twice n = 2 * n := by sorry\n", 1,
        ["challenge_mismatch"], KERNELS, permitted=AXIOMS),
    # nanoda gets the caller's list + propext: the proof rests on more.
    Run("none", "Lib.doubled", OWN + "theorem wanted (n : Nat) : Mine.twice n = 2 * n := by sorry\n", 1,
        ["forbidden_axiom", "kernel_rejected"], [name for name in KERNELS if name != "nanoda"], ["--axioms", ""],
        permitted=[]),
    # Code in the caller's file that writes behind the helper's last word; one that never ends is not waited for.
    Run("behind", "Lib.doubled", OWN + "theorem wanted (n : Nat) : Mine.twice n = 2 * n := by sorry\n", 1, ["challenge_failed"], [], behind="echo more"),
    Run("endless", "Lib.doubled", OWN + "theorem wanted (n : Nat) : Mine.twice n = 2 * n := by sorry\n", 1, ["challenge_failed"], [], behind="yes"),
]


def twice(bench: Bench, made: Made) -> Made:
    """The same bundle, its export's theorem with its first label in both places."""
    name = made.own["targets"][0]["declaration"]
    lines, names = made.export.decode().splitlines(keepends=True), {0: ""}
    for place, line in enumerate(lines):
        record = json.loads(line)
        if "str" in record and "in" in record:
            before = names.get(record["str"]["pre"], "?")
            names[record["in"]] = f"{before}.{record['str']['str']}".lstrip(".")
        if names.get(record.get("thm", {}).get("name")) == name:
            record["thm"]["levelParams"] = record["thm"]["levelParams"][:1] * 2
            lines[place] = json.dumps(record, separators=(",", ":"), ensure_ascii=False) + "\n"
            return bench.lay({**made.own, "id": "vf.lib.twice"}, made.files[1:], "".join(lines).encode(), [])
    raise RuntimeError(f"no theorem {name} in its export")


def other(work: Path) -> Path:
    """Another release's programs: whoever starts one leaves a word."""
    folder = work / "other"
    (folder / "bin").mkdir(parents=True)
    for name in ["lean", "lake", "leanexport", "leanchecker", "lean4lean", "nanoda_bin", "con-leche", "con-ron"]:
        file = folder / "bin" / name
        file.write_text(f'#!/bin/sh\necho "{name} $*" >> "{folder}/started"\necho "Lean (version 4.31.0)"\nexit 1\n')
        file.chmod(0o755)
    return folder


GIVEN = {"PATH", "LC_ALL", "LEAN_STACK_SIZE_KB", "LEAN_NUM_THREADS", "LEAN_IMPORT_WORKERS"}


def telling(bench: Bench) -> Path:
    """The shipped profile, its comparator behind a script that writes down what surrounds it."""
    script = bench.work / "telling"
    script.write_text(f'#!/bin/sh\nenv >"{bench.work}/surroundings"\nexec "{bench.prefix}/bin/lake" "$@"\n')
    script.chmod(0o755)
    profile = json.loads((ROOT / "verify/profile.json").read_text())
    profile["comparator"] |= {"executable": str(script), "sha256": bundles.sha256(script.read_bytes())}
    del profile["id"]
    profile["id"] = "sha256:" + bundles.sha256(bundles.canonical(profile))
    file = bench.work / "telling.json"
    file.write_text(json.dumps(profile))
    return file


def problems(run: Run, made: Made, told: Told) -> list[str]:
    """What is not as it has to be."""
    value = told.value
    kernels = {one["name"]: one["status"] for one in value.get("kernels", [])}
    passed = run.code == 0
    seen = {
        "exit": (told.code, run.code),
        "verdict": (value.get("verdict"), "pass" if passed else "fail"),
        "causes": (sorted(value.get("causes", ["none told"])), run.causes),
        "accepted": (value.get("accepted_by", []), run.accepted),
        "every kernel": (sorted(kernels), sorted(KERNELS) if run.accepted else []),
    }
    if run.permitted is not None:
        whole = bundles.sha256(made.export)
        seen |= {
            "permitted": (value["axioms"]["permitted"], run.permitted),
            "export": (value["export"], {"sha256": whole, "bytes": len(made.export), "from": "file" if run.own else "bundle"}),
            "modules": (value["statement"]["package_modules"], run.modules),
            "theorem": (value["theorem"], run.about),
            "bundle": (value["manifest"]["bundle_sha256"], bundles.sha256(made.archive)),
            "receipt": ((value.get("receipt") or {}).get("export_sha256"), whole if passed else None),
        }
    return [f"{name}: {got!r}, not {want!r}" for name, (got, want) in seen.items() if got != want]


def main() -> int:
    program, chosen = Path(sys.argv[1]), sys.argv[2:]
    failed = 0
    with tempfile.TemporaryDirectory(prefix="client-real-") as name:
        bench = Bench(Path(name), program)
        proofs = {"Lib.doubled": AXIOMS, "Lib.first": [], "Lib.swapped": ["propext"]}
        made = {about: bench.bundle(about, axioms) for about, axioms in proofs.items()}
        made["Lib.twice"] = twice(bench, made["Lib.first"])
        for one in made.values():
            bench.keep(one)
        folder = other(bench.work)
        places = {"work": str(bench.work), "other": str(folder), "path": os.environ["PATH"], "telling": str(telling(bench))}

        def go(run: Run) -> Told:
            held = made[run.about]
            more = list(run.more)
            if run.own:
                own = bench.work / f"{run.label}.export"
                own.write_bytes(held.export)
                more += ["--export", str(own)]
            env = {key: text.format(**places) for key, text in run.env.items()}
            asked = bench.speaking(run.label, run.behind) if run.behind else bench
            return asked.ask("verify", held.folder, "--challenge", bench.statement(run.label, run.text), *more, **env)

        runs = [run for run in RUNS if not chosen or run.label in chosen]
        with ThreadPoolExecutor(2) as pool:
            for run, told in zip(runs, pool.map(go, runs), strict=True):
                try:
                    found = problems(run, made[run.about], told)
                except (KeyError, TypeError) as why:
                    found = [f"a member is not there: {why}"]
                failed += bool(found)
                print(f"{'FAIL' if found else 'ok'} {run.label} {told.took:.1f} s", *found, sep="\n  ", flush=True)
                if found:
                    print(json.dumps(told.value)[:3000], told.words[-600:], flush=True)
        if (folder / "started").exists():
            failed += 1
            print("FAIL another release's programs were started:", (folder / "started").read_text()[:600])
        if (seen := bench.work / "surroundings").exists():
            strange = {line.partition("=")[0] for line in seen.read_text().splitlines()} - GIVEN - {"PWD", "OLDPWD", "SHLVL", "_"}
            if strange:
                failed += 1
                print("FAIL what surrounds the comparator:", sorted(strange))
        elif any(run.label == "elsewhere" for run in runs):
            failed += 1
            print("FAIL the comparator told nothing of what surrounds it")
    print(f"client real: runs={len(runs)} failed={failed}")
    return 1 if failed or not runs else 0


if __name__ == "__main__":
    sys.exit(main())
