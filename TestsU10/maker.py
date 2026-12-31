"""Independent certificate statement in Lean source, with its own little-endian chunker."""
from __future__ import annotations

import json
import os
import subprocess
from functools import lru_cache
from pathlib import Path
from typing import Any

from TestsU9.cases_real import _compile_lean, _export_module, _fixed_targets, _lean_prefix, _run_real_comparator, _write_cmp_cfg
from TestsU10.common import AXIOMS, THEOREM, Context, J, canon, require, same
from TestsU10.kit import package


def parts(data: bytes, width: int = 1024) -> list[tuple[int, int]]:
    return [(len(block), int.from_bytes(block, "little")) for start in range(0, len(data), width)
            for block in [data[start:start+width]]]


def number(n: int) -> str:
    return f"(nat_lit {n})"


def text(s: str) -> str:
    return "[" + ",".join(number(ord(ch)) for ch in s) + "]"


def lean(v: Any) -> str:
    if v is None:
        return ".null"
    if isinstance(v, bool):
        return ".bool " + str(v).lower()
    if isinstance(v, int):
        raw = "Int.ofNat " + number(v) if v >= 0 else "Int.negSucc " + number(-v-1)
        return ".int (" + raw + ")"
    if isinstance(v, str):
        return ".str " + text(v)
    if isinstance(v, list):
        return ".arr [" + ",".join(lean(x) for x in v) + "]"
    return ".obj [" + ",".join(f"({text(k)}, {lean(x)})" for k, x in sorted(v.items())) + "]"


def statement(checker: str, data: bytes, verdict: str, output: Any) -> str:
    items = ",".join(f"⟨{number(n)}, {number(k)}⟩" for n, k in parts(data))
    return ("import Synthetic\nset_option maxHeartbeats 10000000\n" +
            f"theorem {THEOREM} : {checker} (FvapiKit.input [{items}]) = (.{verdict}, {lean(output)}) := by sorry\n")


@lru_cache(maxsize=1)
def build(root: Path) -> Path:
    root.mkdir()
    pkg = package(root)
    for f in ("FvapiKit.lean", "Synthetic.lean"):
        _compile_lean(_lean_prefix(), pkg, f, (pkg/f).read_text())
    return pkg


def package_of(ctx: Context) -> Path:
    return build(ctx.home.parent / "entry")


def make_export(c: Context, checker: str = "Synthetic.echo") -> Path:
    pkg = package_of(c)
    out = pkg / (checker + ".export")
    if not out.is_file():
        _export_module(_lean_prefix(), pkg, "Synthetic", [checker, "Synthetic.claim1", "FvapiKit.input", "FvapiKit.answer"], out)
    return out


def ask(c: Context, run: Path, data: bytes, verdict: str, value: Any, *, checker: str = "Synthetic.echo",
        cert: Path | None = None, export: Path | None = None, axioms: list[str] = AXIOMS,
        failure: str | None = None) -> J:
    run.mkdir()
    (run / "input").write_bytes(data)
    rec = {"axioms": axioms, "certificate": str(cert) if cert else None, "declaration": checker,
           "export": str(export or make_export(c, checker)), "output": value, "targets": _fixed_targets(), "verdict": verdict}
    env = dict(os.environ, FVAPI_LEAN_SYSROOT=str(_lean_prefix()))
    p = subprocess.run([c.helper, "--certificate", run], input=canon(rec)+b"\n", timeout=180, capture_output=True, env=env)
    require(p.stdout.count(b"\n") == 1 and p.stdout.endswith(b"\n"),
            f"C4 rc={p.returncode} no record: {p.stderr[:250]!r} {p.stdout[:250]!r}")
    obj = json.loads(p.stdout)
    same(p.stdout, canon(obj)+b"\n", "C4 canonical third record")
    same(p.returncode, int(failure is not None), f"{checker} C4: {str(obj)[:290]}")
    if failure:
        same(set(obj), {"cause", "detail"}, "C4 failure shape")
        same(obj["cause"], failure, "C4 typed cause")
        return obj
    same(set(obj), {"canary", "package_modules", "permitted_axioms", "theorem"}, "C4 success shape")
    same((obj["package_modules"], obj["theorem"]), ([], THEOREM), "C4 name and no package modules")
    for f, t in [("canary", obj["canary"]), ("challenge", THEOREM)]:
        require((run/f).stat().st_size > 0, f"no {f} export")
        expected = {"challenge_module": "Challenge", "solution_module": "Solution", "theorem_names": [t],
                    "definition_names": [], "permitted_axioms": obj["permitted_axioms"]}
        same((run/(f+".json")).read_bytes(), canon(expected)+b"\n", f + " config")
    return obj


def independent(c: Context, run: Path, data: bytes, verdict: str, output: Any, checker: str,
                cert: Path, permitted: list[str], *, matches: bool = True) -> None:
    source = statement(checker, data, verdict, output)
    pkg = package_of(c)
    prefix = _lean_prefix()
    _compile_lean(prefix, run, "Independent.lean", source, [pkg])
    challenge = _export_module(prefix, run, "Independent", [THEOREM, *permitted], run/"separate", [pkg])
    cfg = _write_cmp_cfg(run / "separate.json", THEOREM, permitted)
    rc, out, err = _run_real_comparator(prefix, run, cfg, challenge, cert)
    if matches:
        same(rc, 0, f"independent S: {err[:350]} {out[:200]}")
    else:
        require(rc != 0 and "statement" in (out+err).lower(), "negative oracle did not see a different statement")


def alter(raw: bytes, declaration: str, kind: str) -> bytes:
    # A single changed declaration in an export of our own synthetic module.
    names = {0: ""}
    lines = raw.splitlines(keepends=True)
    for i, line in enumerate(lines):
        row = json.loads(line)
        if "in" in row and "str" in row:
            v = row["str"]
            names[row["in"]] = (names.get(v["pre"], "?") + "." + v["str"]).strip(".")
        if "def" in row and names.get(row["def"]["name"]) == declaration:
            d = row["def"]
            if kind == "value":
                d["value"] = d["type"]
            else:
                d["safety"] = kind
        elif "inductive" in row:
            recs = [r for r in row["inductive"]["recs"] if names.get(r["name"]) == declaration]
            if not recs:
                continue
            rule = recs[0]["rules"][0]
            rule["rhs"] = recs[0]["type"]
        else:
            continue
        lines[i] = canon(row) + b"\n"
        require(json.loads(line) != row, "vacuous change")
        return b"".join(lines)
    raise AssertionError("fixture lacks " + declaration)
