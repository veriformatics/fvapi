"""U10 black-box case catalogue and shared wire vocabulary."""
from __future__ import annotations

import hashlib
import json
import random
import re
import subprocess
import time
from collections.abc import Callable
from dataclasses import dataclass
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[1]
J = dict[str, Any]
CAP = 65536
MAX_INT = 2**53 - 1
MAX_EXPORT = 1 << 24
KERNEL = "kernel_certificate"
COMPILED = "compiled_evaluation"
FAILED = "failed"
LABEL = {KERNEL: "kernel certificate", COMPILED: "compiled evaluation (trusts the Lean compiler)",
         FAILED: "verification failed"}
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
THEOREM = "FvapiCertificate.answer"


def sha(raw: bytes) -> str:
    return hashlib.sha256(raw).hexdigest()


def canon(obj: Any) -> bytes:
    return json.dumps(obj, sort_keys=True, ensure_ascii=False, separators=(",", ":"),
                      allow_nan=False).replace("\x7f", "\\u007f").encode()


def verify(status: str, digest: str = "") -> J:
    obj: J = {"status": status, "label": LABEL[status]}
    if status == KERNEL:
        obj["certificate"] = {"export_sha256": digest, "path": "/v1/bundles/" + digest}
    return obj


def require(ok: Any, why: str) -> None:
    if not ok:
        raise AssertionError(why)


def same(got: Any, want: Any, why: str) -> None:
    # JSON booleans and integers must not compare equal.
    if (type(got) is not type(want) or got != want or
            isinstance(got, (dict, list)) and canon(got) != canon(want)):
        raise AssertionError(f"{why}: got {repr(got)[:350]}, expected {repr(want)[:350]}")


def until(test: Callable[[], Any], why: str, limit: float = 15.0) -> Any:
    deadline = time.monotonic() + limit
    while time.monotonic() < deadline:
        if result := test():
            return result
        time.sleep(0.01)
    raise AssertionError("timeout: " + why)


def run_ok(args: list[Any], **kwargs: Any) -> bytes:
    proc = subprocess.run(args, capture_output=True, timeout=240, **kwargs)
    require(proc.returncode == 0, f"{args[0]} rc={proc.returncode}: " +
            (proc.stdout[-450:] + proc.stderr[-450:]).decode(errors="replace"))
    return proc.stdout


def path_for(home: Path, sha256: str) -> Path:
    return home / sha256[:2] / sha256[2:]


@dataclass(frozen=True)
class Context:
    home: Path
    fvapi: Path
    helper: Path
    seed: int
    count: int
    name: str

    def rng(self) -> random.Random:
        return random.Random(f"{self.seed}/{self.name}")


@dataclass(frozen=True)
class Case:
    name: str
    clause: str
    catches: str
    fn: Callable[[Context], Any]


CASES: list[Case] = []


def case(name: str, clause: str, catches: str) -> Callable[..., Any]:
    def add(fn: Callable[[Context], Any]) -> Callable[[Context], Any]:
        CASES.append(Case(name, clause, catches, fn))
        return fn
    return add


def table() -> str:
    return "id\tclause\tcatches\n" + "".join(f"{c.name}\t{c.clause}\t{c.catches}\n" for c in CASES)


def check_table() -> None:
    require(len({c.name for c in CASES}) == len(CASES), "duplicate case id")
    require(all(re.fullmatch(r"(?:kit|live|cli|real|plant)\.[A-Za-z0-9.-]+", c.name) for c in CASES), "case id")
    same((ROOT / "TestsU10" / "cases.tsv").read_text(), table(), "cases.tsv vs registered cases")
