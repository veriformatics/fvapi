#!/usr/bin/env python3
"""The time + memory of one call by its parts (docs/contracts/U9-client.md H3; the programs' limits: docs/contracts/
U2-trust.md L9): the shipped program re-checks the longest entry, its pieces in the cache already, under
tests/verify/measure.py. One line of RECORD a run.

usage: long.py FVAPI PROJECT RECORD [--runs N] [--jobs N ...] [--memory BYTES] [--settle LOAD] [--small]
PROJECT = a checkout of fva with its subject EdgerCpm built. --small = the small entry of real.py instead. --memory = under
a profile whose programs have so much address space: every kernel has to end early, none may call the proof wrong.
--settle: before each run wait until the machine's load is at most this.
"""

from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tests/client"))
import real  # noqa: E402

SUBJECT = "FVATest/Subjects/EdgerCpm"
THEOREM = "Subjects.EdgerCpm.claim_holds"


class Long:
    """One bundle + a statement about it."""

    def __init__(self, work: Path, said: argparse.Namespace) -> None:
        self.bench, self.record = real.Bench(work / "bench", said.program), said.record.resolve()
        self.settle = [] if said.settle is None else ["--settle", str(said.settle)]
        if said.small:
            self.label = "small"
            self.made = self.bench.bundle("Lib.doubled", real.AXIOMS)
            text = real.OWN + "theorem wanted (n : Nat) : Mine.twice n = 2 * n := by sorry\n"
        else:
            self.label = "long"
            asked = subprocess.run(["lake", "env", "printenv", "LEAN_PATH"], cwd=said.project, capture_output=True,
                                   text=True, check=True)
            os.environ["LEAN_PATH"] = asked.stdout.strip()
            text = "import FVATest.Subjects.EdgerCpm.Spec\ntheorem wanted : Subjects.EdgerCpm.claim := by sorry\n"
        self.statement = self.bench.statement("wanted", text)
        if not said.small:
            self.made = self.entry(said.project)
        self.bench.keep(self.made)

    def entry(self, project: Path) -> real.Made:
        held = self.bench.work / "long.export"
        module = f"{SUBJECT.replace('/', '.')}.Proof"
        argv = [str(self.bench.prefix / "bin/leanexport"), module, "--", THEOREM, *real.AXIOMS, *self.bench.targets]
        with held.open("wb") as out:
            subprocess.run(self.under("leanexport", argv), stdout=out, check=True)
        digest = self.bench.output([str(self.bench.program), "digest", str(self.statement), "wanted"]).strip()
        subject = {"name": "edgeR.so", "artifact_sha256": real.bundles.sha256((project / SUBJECT / "edgeR.so").read_bytes())}
        own = {"id": "fva.edger-cpm", "revision": 1, "title": "The longest entry", "kind": "theorem", "claim": "calc_cpm_raw",
               "subject": subject, "targets": [{"spec_id": "fva.edger-cpm", "statement_digest": digest, "module": module,
                                                "declaration": THEOREM}],
               "toolchain": "leanprover/lean4:v4.35.0", "licence_spdx": "Apache-2.0 AND GPL-2.0-or-later",
               "terms": "provisional: internal evaluation only"}
        spec = f"{SUBJECT}/Spec.lean"
        return self.bench.lay(own, [(spec, (project / spec).read_bytes())], held.read_bytes(), real.AXIOMS)

    def under(self, label: str, argv: list[str]) -> list[str]:
        watch = [sys.executable, "-I", str(ROOT / "tests/verify/measure.py"), "--record", str(self.record), "--label", label]
        return [*watch, *self.settle, *argv]

    def check(self, label: str, jobs: int, *more: str) -> tuple[int, dict[str, Any]]:
        argv = [str(self.bench.program), "--json", "verify", str(self.made.folder), "--challenge", str(self.statement), *more]
        done = subprocess.run(self.under(label, argv), stdout=subprocess.PIPE, text=True,
                              env={**os.environ, "FVAPI_CACHE": str(self.bench.cache), "FVAPI_JOBS": str(jobs)})
        return done.returncode, json.loads(done.stdout)


def tight(work: Path, memory: int) -> Path:
    """The shipped profile but for its programs' address space."""
    profile = json.loads((ROOT / "verify/profile.json").read_text())
    profile["caps"]["memory_bytes"] = memory
    del profile["id"]
    profile["id"] = "sha256:" + real.bundles.sha256(real.bundles.canonical(profile))
    file = work / "tight.json"
    file.write_text(json.dumps(profile))
    return file


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("program", type=Path)
    parser.add_argument("project", type=Path)
    parser.add_argument("record", type=Path)
    parser.add_argument("--runs", type=int, default=1)
    parser.add_argument("--jobs", type=int, nargs="+", default=[1])
    parser.add_argument("--memory", type=int)
    parser.add_argument("--settle", type=float)
    parser.add_argument("--small", action="store_true")
    said = parser.parse_args()
    failed = 0
    with tempfile.TemporaryDirectory(prefix="client-long-") as name:
        long = Long(Path(name), said)
        more = ["--profile", str(tight(Path(name), said.memory))] if said.memory else []
        for run in range(said.runs):
            for jobs in said.jobs:
                label = f"{long.label} jobs={jobs} run={run + 1}" + (f" memory={said.memory}" if said.memory else "")
                code, told = long.check(label, jobs, *more)
                ends = {one["name"]: one["status"] for one in told.get("kernels", [])}
                if said.memory:
                    good = code == 1 and set(ends.values()) == {"crash"} and len(ends) == 6 and "kernel_rejected" not in told["causes"]
                else:
                    good = code == 0 and told.get("accepted_by") == real.KERNELS
                failed += not good
                print(f"{'ok' if good else 'FAIL'} {label}: exit {code}, causes {told.get('causes')}, {ends}", flush=True)
                if not good:
                    print(json.dumps(told)[:3000], flush=True)
    print(f"client long: failed={failed}")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
