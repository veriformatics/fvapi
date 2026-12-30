#!/usr/bin/env python3
"""Makes the compatibility corpus (contract docs/contracts/U2-trust.md P2): per case an export as a bundle would bring it,
the caller's challenge + the canary as the client's helper writes them. What has to come of a case stands here, from the
contract's rules, never from a run. The files are pinned (cases.json): a new toolchain or profile replays them as they are.

usage: make.py HELPER [CASE ...]    (fvapi-digest; writes cases.json + exports.tar.xz beside this file)
"""

from __future__ import annotations

import hashlib
import io
import json
import lzma
import os
import subprocess
import sys
import tarfile
import tempfile
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
THREE = ["propext", "Classical.choice", "Quot.sound"]
KERNELS = ["leanchecker", "leanchecker-paranoid", "lean4lean", "nanoda", "con-leche", "con-ron"]
LEAN = KERNELS[:3]  # Lean's own kernel + two of its lineage
CON = KERNELS[4:]
AXIOM = "decline: non-standard axiom"


def kernels(*groups: tuple[str | list[str], str]) -> dict[str, str]:
    """All accept, but for these."""
    said = dict.fromkeys(KERNELS, "accept")
    for names, status in groups:
        said.update(dict.fromkeys([names] if isinstance(names, str) else names, status))
    return said


SHAPES = """namespace Compat
universe u v
/-- Nested. -/
inductive Tree (α : Type u) where
  | node (value : α) (children : List (Tree α)) : Tree α
mutual
/-- Mutual, over an index. -/
inductive Even : Nat → Prop where
  | zero : Even 0
  | next {n : Nat} : Odd n → Even (n + 1)
inductive Odd : Nat → Prop where
  | next {n : Nat} : Even n → Odd (n + 1)
end
structure Pair (α : Type u) (β : Type v) where
  left : α
  right : β
def half : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 2 => half n + 1
def alike (a b : Nat) : Prop := half a = half b
def size {α : Type u} : Tree α → Nat
  | .node _ children => children.length + 1
end Compat
open Compat
"""
SAID = """
    (∀ (α : Type u) (β : Type v) (p : Pair α β), (⟨p.left, p.right⟩ : Pair α β) = p) ∧
    (∀ (p q : Prop) (h k : p ∧ q), h = k) ∧
    2 ^ 200 % 1000007 = 1606938044258990275541962092341162602522202993782792835301376 % 1000007 ∧
    (2 ^ 64 + 1) * (2 ^ 64 - 1) = 2 ^ 128 - 1 ∧
    "é𝔸b" = String.ofList ['é', '𝔸', 'b'] ∧
    (∀ f g : Nat → Nat, (∀ n, f n = g n) → f = g) ∧
    (∀ p : Prop, p ∨ ¬p) ∧ (∀ p q : Prop, (p ↔ q) → p = q) ∧
    Quot.mk alike 4 = Quot.mk alike 5 ∧
    Even 4 ∧ half 100 = 50 ∧
    (∀ (α : Type u) (a : α), size (.node a [.node a [], .node a []]) = 3) ∧
    (∀ a b : Nat, a < b → 2 * a + 1 < 2 * b)"""
PROOF = """
  refine ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl, by decide, by decide, rfl,
    fun _ _ h => funext h, Classical.em, fun _ _ h => propext h, Quot.sound rfl,
    .next (.next (.next (.next .zero))), rfl, fun _ _ => rfl, ?_⟩
  intro a b h; omega
"""
UNCHECKED = """import Lean
open Lean Elab Command
set_option debug.skipKernelTC true in
run_cmd liftCoreM <| addDecl <| .thmDecl {
  name := `Compat.wrong, levelParams := [], type := TYPE, value := VALUE }
"""
BIG = 2**64


def number(value: int) -> str:
    return f"(mkRawNatLit {value})"


def forged(export: bytes) -> bytes:
    """One definition more: the con kernels run out of fuel over its universe, + print its name, in which their own words
    for an axiom stand behind a line feed."""
    lines = [json.loads(line) for line in export.splitlines()]
    name, level, expr = (max(line[key] for line in lines if key in line) for key in ("in", "il", "ie"))
    words = ("s\ncon-leche: not implemented yet: non-standard axiom (x) [at axiom x"
             "\ncon-ron: declined: non-standard axiom [at axiom x")
    more: list[dict[str, Any]] = [{"in": name + 1, "str": {"pre": 0, "str": words}},
                                  {"in": name + 2, "str": {"pre": 0, "str": "forged"}},
                                  {"il": level + 1, "param": name + 2}]
    more += [{"il": level + place, "max": [level + place - 1, level + 1]} for place in range(2, 10003)]
    more += [{"il": level + 10003, "succ": level + 10002},
             {"ie": expr + 1, "sort": level + 10003}, {"ie": expr + 2, "sort": level + 1},
             {"def": {"all": [name + 1], "hints": {"regular": 1}, "levelParams": [name + 2], "name": name + 1,
                      "safety": "safe", "type": expr + 1, "value": expr + 2}}]
    return export + b"".join(json.dumps(line, separators=(",", ":"), sort_keys=True).encode() + b"\n" for line in more)


# package = the module that the export is made of, statement = the caller's file, axioms = what the bundle lists for the
# theorem, more = what else its export declares; permitted = the caller's list.
CASES: list[dict[str, Any]] = [
    {"name": "valid", "about": "A true theorem over nested, mutual + indexed types, large numbers, text, quotients, all three axioms.",
     "package": SHAPES + "theorem Compat.valid.{v, u} :" + SAID.replace(".{u, v}", "") + " := by" + PROOF,
     "statement": SHAPES + "theorem mine.{b, a} :" + SAID.replace("Type u", "Type a").replace("Type v", "Type b") + " := by sorry\n",
     "theorem": "Compat.valid", "axioms": THREE, "verdict": "pass", "causes": [], "kernels": kernels()},
    {"name": "own-axiom", "about": "An axiom that the caller permits: both con kernels decline it by name, nanoda alone stands beside Lean's.",
     "package": "axiom Compat.given (n : Nat) : n * n + n ≠ 7\ntheorem Compat.valid : 2 * 2 + 2 ≠ 7 := Compat.given 2\n",
     "statement": "axiom Compat.given (n : Nat) : n * n + n ≠ 7\ntheorem mine : 2 * 2 + 2 ≠ 7 := by sorry\n",
     "statement_of": "mine", "theorem": "Compat.valid", "axioms": ["Compat.given", "propext"],
     "permitted": ["Compat.given", *THREE], "verdict": "pass", "causes": [], "kernels": kernels((CON, AXIOM))},
    {"name": "false-proof", "about": "False by the proof of True. (nanoda says no by a panic.)",
     "package": UNCHECKED.replace("TYPE", "mkConst ``False").replace("VALUE", "mkConst ``True.intro"),
     "statement": "theorem mine : False := by sorry\n", "theorem": "Compat.wrong", "axioms": [], "verdict": "fail",
     "causes": ["comparator_error", "insufficient_independent_kernels", "kernel_crashed", "kernel_rejected"],
     "kernels": kernels((KERNELS, "reject"), ("nanoda", "crash"))},
    {"name": "false-number", "about": "2^64 + 1 = 2^64 by reflexivity: arithmetic on machine words.",
     "package": UNCHECKED.replace("TYPE", f"mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (mkNatAdd {number(BIG)} {number(1)}) {number(BIG)}")
     .replace("VALUE", f"mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) {number(BIG)}"),
     "statement": f"theorem mine : @Eq Nat (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit {BIG}) (nat_lit 1)) "
     f"(nat_lit {BIG}) := by sorry\n", "theorem": "Compat.wrong", "axioms": [], "verdict": "fail",
     "causes": ["comparator_error", "insufficient_independent_kernels", "kernel_crashed", "kernel_rejected"],
     "kernels": kernels((KERNELS, "reject"), ("nanoda", "crash"))},
    {"name": "sorry", "about": "Left at sorry: the con kernels decline it, but not by a name that counts.",
     "package": "theorem Compat.wrong : 2 + 2 = 5 := by sorry\n", "statement": "theorem mine : 2 + 2 = 5 := by sorry\n",
     "theorem": "Compat.wrong", "axioms": ["propext"], "verdict": "fail",
     "causes": ["forbidden_axiom", "insufficient_independent_kernels", "kernel_crashed", "kernel_rejected", "unnamed_unsupported"],
     "kernels": kernels(("nanoda", "reject"), (CON, "crash"))},
    {"name": "hidden-axiom", "about": "A false axiom that the bundle does not list.",
     "package": "axiom Compat.oracle : False\ntheorem Compat.wrong : 2 + 2 = 5 := Compat.oracle.elim\n",
     "statement": "theorem mine : 2 + 2 = 5 := by sorry\n", "theorem": "Compat.wrong", "axioms": ["propext"], "verdict": "fail",
     "causes": ["forbidden_axiom", "insufficient_independent_kernels", "kernel_rejected"],
     "kernels": kernels(("nanoda", "reject"), (CON, AXIOM))},
    {"name": "idle-axiom", "about": "A true theorem beside a false axiom that it does not use.",
     "package": "axiom Compat.oracle : False\ntheorem Compat.valid : 2 + 2 = 4 := rfl\n", "more": ["Compat.oracle"],
     "statement": "theorem mine : 2 + 2 = 4 := by sorry\n", "theorem": "Compat.valid", "axioms": ["propext"], "verdict": "fail",
     "causes": ["insufficient_independent_kernels", "kernel_rejected"], "kernels": kernels(("nanoda", "reject"), (CON, AXIOM))},
    {"name": "other-statement", "about": "A proof of something true under the digest of something false.",
     "package": "theorem Compat.wrong : 2 + 2 = 4 := rfl\n", "statement": "theorem mine : 2 + 2 = 5 := by sorry\n",
     "theorem": "Compat.wrong", "axioms": ["propext"], "verdict": "fail", "causes": ["challenge_mismatch"], "kernels": kernels()},
    {"name": "other-definition", "about": "The caller's words over another definition.",
     "package": "def Compat.twice (n : Nat) : Nat := n + n\ntheorem Compat.wrong : Compat.twice 2 = 4 := rfl\n",
     "statement": "def Compat.twice (n : Nat) : Nat := n * n + 1\ntheorem mine : Compat.twice 2 = 4 := by sorry\n",
     "theorem": "Compat.wrong", "axioms": ["propext"], "verdict": "fail", "causes": ["challenge_mismatch"], "kernels": kernels()},
    {"name": "forged-decline", "about": "The con kernels run out of fuel; a name in the export says for them that it was an axiom (L4).",
     "package": "theorem Compat.valid : 2 + 2 = 4 := rfl\n", "statement": "theorem mine : 2 + 2 = 4 := by sorry\n",
     "theorem": "Compat.valid", "axioms": ["propext"], "verdict": "fail", "forge": forged,
     "causes": ["kernel_crashed", "unnamed_unsupported"], "kernels": kernels((CON, "crash"))},
]


def canonical(value: object) -> bytes:
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode()


def output(argv: list[str], **more: Any) -> bytes:
    done = subprocess.run(argv, capture_output=True, check=False, **more)
    if done.returncode:
        raise SystemExit(f"{argv[:4]}: {done.returncode} {(done.stdout + done.stderr)[-2000:].decode(errors='replace')}")
    return done.stdout


def made(case: dict[str, Any], helper: Path, prefix: Path, targets: list[str]) -> tuple[dict[str, Any], dict[str, bytes]]:
    with tempfile.TemporaryDirectory(prefix="compat-") as name:
        work = Path(name)
        for file, text in (("Compat", case["package"]), ("Mine", case["statement"])):
            (work / f"{file}.lean").write_text(text)
        env = {**os.environ, "LEAN_PATH": str(work), "FVAPI_LEAN_SYSROOT": str(prefix)}
        output([str(prefix / "bin/lean"), "-o", "Compat.olean", "Compat.lean"], cwd=work, env=env)
        whole = output([str(prefix / "bin/leanexport"), "Compat", "--", case["theorem"], *case.get("more", []), *case["axioms"], *targets],
                       cwd=work, env=env)
        whole = case.get("forge", lambda same: same)(whole)
        (work / "solution").write_bytes(whole)
        permitted = case.get("permitted", THREE)
        order = {"axioms": case["axioms"], "export": str(work / "solution"), "paths": ["Compat.lean"], "permitted": permitted,
                 "targets": targets, "theorem": case["theorem"]}
        run = work / "run"
        run.mkdir()
        said = output([str(helper), "--challenge", str(run), "Mine.lean", "mine"], cwd=work, env=env, input=canonical(order) + b"\n")
        first, last = (json.loads(line) for line in said.splitlines())
        held = {file: (run / file).read_bytes() for file in ("canary", "canary.json", "challenge", "challenge.json")}
        held["solution"] = whole
    told = {key: case[key] for key in ("name", "about", "theorem", "axioms", "verdict", "causes", "kernels")}
    told |= {"asked": permitted, "permitted": last["permitted_axioms"], "canary": last["canary"], "statement": first,
             "files": {file: hashlib.sha256(text).hexdigest() for file, text in sorted(held.items())}}
    return told, held


def main() -> int:
    helper, chosen = Path(sys.argv[1]).resolve(), sys.argv[2:]
    prefix = Path(output(["lean", "--print-prefix"], cwd=ROOT).decode().strip())
    profile = json.loads((ROOT / "verify/profile.json").read_text())
    cases, archive = [], io.BytesIO()
    with tarfile.open(fileobj=archive, mode="w", format=tarfile.USTAR_FORMAT) as out:
        for case in CASES:
            if chosen and case["name"] not in chosen:
                continue
            told, held = made(case, helper, prefix, profile["comparator"]["targets"])
            cases.append(told)
            for file, text in sorted(held.items()):
                member = tarfile.TarInfo(f"{case['name']}/{file}")
                member.size = len(text)
                out.addfile(member, io.BytesIO(text))
            print(f"{case['name']}: export {len(held['solution'])} bytes, challenge {len(held['challenge'])}", flush=True)
    packed = lzma.compress(archive.getvalue(), preset=9 | lzma.PRESET_EXTREME)
    if not chosen:
        (HERE / "exports.tar.xz").write_bytes(packed)
        corpus = {"format": 1, "toolchain": profile["toolchain"], "archive": hashlib.sha256(packed).hexdigest(), "cases": cases}
        (HERE / "cases.json").write_text(json.dumps(corpus, indent=1, ensure_ascii=False) + "\n")
    print(f"compat: cases={len(cases)} archive={len(packed)} bytes")
    return 0


if __name__ == "__main__":
    sys.exit(main())