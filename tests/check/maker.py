#!/usr/bin/env python3
"""The maker of certificates (contract docs/contracts/U10-check.md C1, C2, I): what it states = what Lean itself reads out of the
statement's text; an export whose checker is another one than it says gets none.

usage: maker.py FVAPI [CASE ...]
"""

from __future__ import annotations

import os
import sys
import tempfile
from collections.abc import Callable
from pathlib import Path
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parent))
import entries  # noqa: E402 - it knows where the others lie

import real  # noqa: E402

THEOREM = "FvapiCertificate.answer"
ROWS = {"rows": 0}


def number(n: int) -> str:
    return f"(Int.ofNat (nat_lit {n}))" if n >= 0 else f"(Int.negSucc (nat_lit {-n - 1}))"


def text(value: str) -> str:
    return "[" + ", ".join(f"nat_lit {ord(one)}" for one in value) + "]"


def said(value: Any) -> str:
    """An output in Lean's own words."""
    if value is None:
        return "FvapiKit.Value.null"
    if isinstance(value, bool):
        return f"(FvapiKit.Value.bool {str(value).lower()})"
    if isinstance(value, int):
        return f"(FvapiKit.Value.int {number(value)})"
    if isinstance(value, str):
        return f"(FvapiKit.Value.str {text(value)})"
    if isinstance(value, list):
        return f"(FvapiKit.Value.arr [{', '.join(map(said, value))}])"
    return f"(FvapiKit.Value.obj [{', '.join(f'({text(key)}, {said(value[key])})' for key in sorted(value))}])"


def stated(data: bytes, checker: str, verdict: str, output: Any) -> str:
    """C2's statement in Lean's own words."""
    chunks = [data[at:at + 1024] for at in range(0, len(data), 1024)]
    listed = ", ".join(f"⟨nat_lit {len(one)}, nat_lit {int.from_bytes(one, 'little')}⟩" for one in chunks)
    return f"{checker} (FvapiKit.input [{listed}]) = (FvapiKit.Verdict.{verdict}, {said(output)})"


class Bench:
    def __init__(self, work: Path) -> None:
        self.work, self.shop, self.count = work, entries.Shop(work), 0
        self.good = self.shop.balance.export("Balance.sound", "Balance.checker")

    def make(self, export: bytes, data: bytes = b'{"rows":[]}', checker: str = "Balance.checker", verdict: str = "accept",
             output: Any = ROWS, **more: Any) -> tuple[Path, dict[str, Any]]:
        self.count += 1
        file = self.work / f"{self.count}.export"
        file.write_bytes(export)
        folder = self.work / f"run-{self.count}"
        code, word = entries.certificate(folder, data, file, checker, verdict, output, **more)
        return folder, {**word, "exit": code}

    def refused(self, cause: str, export: bytes, **more: Any) -> list[str]:
        folder, word = self.make(export, **more)
        left = sorted(one.name for one in folder.iterdir()) if word.get("cause") != cause else []
        return [] if (word.get("cause"), word["exit"]) == (cause, 1) else [f"{word}, not {cause}; {left}"]


def statements(bench: Bench) -> list[str]:
    """S = the same statement elaborated by Lean from text, whatever bytes, verdict + output it speaks of."""
    runs: list[tuple[bytes, str, Any]] = [
        (b"", "reject", None), (b"\0", "accept", True), (b"\xff" * 1024, "reject", False), (bytes(range(256)) * 4 + b"\0", "accept", 0),
        (b"\1" + b"\0" * 2048, "reject", [-1, 7, -9007199254740991, 9007199254740991, []]),
        (b"{}", "accept", {"": "", "a\0\U0010ffff": [{"b": None}, "\x7f"], "é": {}})]
    source = "import Balance\nset_option maxRecDepth 100000\n" + "\n".join(
        f"theorem S{place} : {stated(data, 'Balance.checker', verdict, output)} := sorry" for place, (data, verdict, output) in enumerate(runs))
    (bench.shop.balance.at / "Stated.lean").write_text(source + "\n")
    library = bench.shop.balance.at / ".lake/build/lib/lean"
    entries.output([bench.shop.balance.prefix / "bin/lean", "-o", library / "Stated.olean", "Stated.lean"], cwd=bench.shop.balance.at,
                   env=bench.shop.balance.env)
    own = entries.Export(entries.output([bench.shop.balance.prefix / "bin/leanexport", "Stated", "--", *[f"S{n}" for n in range(len(runs))]],
                                        env=bench.shop.balance.env).encode())
    wrong = []
    for place, (data, verdict, output) in enumerate(runs):
        folder, word = bench.make(bench.good, data, verdict=verdict, output=output)
        if word["exit"]:
            wrong.append(f"S{place}: {word}")
            continue
        for name in ("challenge", "export"):
            if entries.Export((folder / name).read_bytes()).type(THEOREM) != own.type(f"S{place}"):
                wrong.append(f"S{place}: {name} states something else")
    # The digest tells statements apart.
    if len({own.type(f"S{n}") for n in range(len(runs))}) != len(runs):
        wrong.append("two statements have one digest")
    return wrong


def edited(bench: Bench, change: Callable[[dict[str, dict[str, Any]]], None]) -> bytes:
    export = entries.Export(bench.good)
    change(export.at)
    return export.text()


def swap(at: dict[str, dict[str, Any]], name: str, other: str) -> None:
    at[name]["value"] = at[other]["value"]


def another(bench: Bench) -> list[str]:
    """The export's checker is another one than its name says, down to the last constant that it needs."""
    def rule(at: dict[str, dict[str, Any]]) -> None:
        rules = at["FvapiKit.Value.rec"]["rules"]
        rules[0]["rhs"], rules[1]["rhs"] = rules[1]["rhs"], rules[0]["rhs"]

    changes: list[Callable[[dict[str, dict[str, Any]]], None]] = [
        lambda at: swap(at, "FvapiKit.check", "FvapiKit.told"), lambda at: swap(at, "FvapiKit.step", "FvapiKit.finish"),
        lambda at: swap(at, "String.ofList", "FvapiKit.told"), lambda at: swap(at, "Nat.sub", "Nat.add"), rule,
        lambda at: at["Balance.judge"].update(safety="unsafe"), lambda at: at["Balance.judge"].update(safety="partial")]
    return [line for change in changes for line in bench.refused("challenge_failed", edited(bench, change))]


def harmless(bench: Bench) -> list[str]:
    """What the export says of words that the checker does not need never enters the statement."""
    folder, word = bench.make(bench.good)
    other, again = bench.make(edited(bench, lambda at: swap(at, "FvapiKit.input", "FvapiKit.told")))
    same = word == again and all((folder / name).read_bytes() == (other / name).read_bytes() for name in ("challenge", "challenge.json", "export"))
    return [] if same and word["exit"] == 0 else [f"{word}, {again}"]


def unfit(bench: Bench) -> list[str]:
    """No checker of the kind that the kit has, or a target that is none: nothing is left out in silence."""
    odd = {name: bench.shop.odd.export(f"Odd.{name}") for name in ("another", "general", "named", "heavy")}
    return [*bench.refused("challenge_failed", bench.good, checker="Balance.nobody"),
            *bench.refused("challenge_failed", bench.good, checker="Balance.sound"),
            *bench.refused("challenge_failed", odd["another"], checker="Odd.another"),
            *bench.refused("challenge_failed", odd["general"], checker="Odd.general"),
            *bench.refused("name_taken", odd["named"], checker="Odd.named"),
            *bench.refused("challenge_failed", odd["heavy"], checker="Odd.heavy"),
            *bench.refused("unprintable_name", bench.good, checker=""),
            *(line for other in ("", "no name", "Nobody")
              for line in bench.refused("challenge_failed", bench.good, targets=[*entries.TARGETS, other]))]


def axioms(bench: Bench) -> list[str]:
    """Only those that Init itself has are permitted, whatever the caller's list says."""
    wrong = []
    for name, own in [("assumed", "Odd.leap"), ("trusting", "Odd.vouched._native.native_decide.ax_1_1"), ("wide", "Quot.unsound")]:
        folder, word = bench.make(bench.shop.odd.export(f"Odd.{name}"), b"1", f"Odd.{name}", output=1, axioms=[*real.AXIOMS, own])
        there = entries.Export((folder / "export").read_bytes()).at if word["exit"] == 0 else {}
        if not set(word.get("permitted_axioms", [own])) <= set(real.AXIOMS):
            wrong.append(f"{name}: {word}")
        if name != "wide" and not any(one.startswith("Odd.") and "value" not in record and "ctors" not in record and "rules" not in record
                                      for one, record in there.items()):
            wrong.append(f"{name}: its axiom is not in the certificate")
    return wrong


def sorry(bench: Bench) -> list[str]:
    """A certificate that rests on nothing: his own list lets `sorryAx` in no more than ours."""
    folder, _ = bench.make(bench.good)
    text = (folder / "export").read_bytes()
    export = entries.Export(text)
    name, term = max(export.names) + 1, next(line["ie"] for line in export.lines if "sort" in line)
    for line in ({"in": name, "str": {"pre": 0, "str": "sorryAx"}}, {"axiom": {"isUnsafe": False, "levelParams": [], "name": name, "type": term}}):
        text += entries.canonical(line) + b"\n"
    file = bench.work / "sorry.export"
    file.write_bytes(text)
    _, word = bench.make(bench.good, given=file, axioms=[*real.AXIOMS, "sorryAx"])
    return [] if word["exit"] == 0 and set(word["permitted_axioms"]) <= set(real.AXIOMS) else [f"{word}"]


def again(bench: Bench) -> list[str]:
    """The caller's side states the same behind a certificate that is there."""
    folder, word = bench.make(bench.good)
    other, later = bench.make(bench.good, given=folder / "export")
    same = all((folder / name).read_bytes() == (other / name).read_bytes() for name in ("challenge", "challenge.json", "canary", "canary.json"))
    return [] if same and later == word and not (other / "export").exists() else [f"{word}, {later}, {same}"]


CASES = [statements, another, harmless, unfit, axioms, sorry, again]


def main() -> int:
    chosen, failed = sys.argv[2:], 0
    with tempfile.TemporaryDirectory(prefix="check-maker-", dir=os.environ.get("CHECK_WORK")) as name:
        bench = Bench(Path(name))
        runs = [case for case in CASES if not chosen or case.__name__ in chosen]
        for case in runs:
            wrong = case(bench)
            failed += bool(wrong)
            print(f"{'FAIL' if wrong else 'ok'} {case.__name__}", *wrong, sep="\n  ", flush=True)
    print(f"check maker: cases={len(runs)} made={bench.count} failed={failed}")
    return 1 if failed or not runs else 0


if __name__ == "__main__":
    sys.exit(main())
