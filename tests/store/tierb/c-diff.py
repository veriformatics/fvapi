#!/usr/bin/env python3
"""The compiled C of two builds, function by function: which shipped functions changed. A record measured on one build stands for
another when nothing it measures changed (docs/contracts/U4A-close.md § 6).
  c-diff.py OLD NEW [--may PART ...]   two C files, or two directories of them (.lake/build/ir of two workspaces)
  c-diff.py --self-test
A function is unchanged when one renaming of its own names (locals, labels) turns the old text into the new one, whatever the order
of its declarations and, within a row of them, of moves (a join point's arguments), of reference increments or of decrements: the
compiler orders these by a counter that any edit above them shifts. Lines outside functions compare as a set, prototypes left out.
Prints each changed function or constant; rc 0 = the name of each contains a PART | 1 | 2 usage."""

from __future__ import annotations

import argparse
import hashlib
import re
import sys
from collections import Counter
from collections.abc import Iterator
from pathlib import Path

LOCAL = re.compile(r"\b(?:v_\w+|x_\d+|block_\d+)\b")
TYPE = r"(?:lean_object\*|u?int(?:8|16|32|64)_t|size_t|double|float)"
DECLARED = re.compile(rf"({TYPE}) (v_\w+|x_\d+);")
DECLARATIONS = re.compile(rf"\s*(?:{TYPE} (?:v_\w+|x_\d+);\s*)+$")
MOVE = re.compile(r"\s*(v_\w+|x_\d+) = (v_\w+|x_\d+|\d+);\s*$")
COUNT = re.compile(r"\s*lean_(inc|dec)(?:_ref)?(?:_n)?\([^()]*\);\s*$")
OPENING = re.compile(r"[A-Za-z_][\w* ]*?(\w+)\([^;=]*\)\s*\{?\s*$")
PROTOTYPE = re.compile(r"[A-Za-z_][\w* ]*\([^{=]*\);$")
STRING = re.compile(r'"(?:\\.|[^"\\])*"')
TOP = ""


def functions(text: str) -> dict[str, str]:
    """Name -> text; TOP -> the lines outside every function."""
    out: dict[str, str] = {}
    top: list[str] = []
    name, held, depth = TOP, list[str](), 0
    for line in text.splitlines():
        braces = STRING.sub("", line)
        step = braces.count("{") - braces.count("}")
        if not name:
            opening = OPENING.match(line)
            if not opening:
                top.append(line)
                continue
            name, held, depth = opening[1], [], 0
        held.append(line)
        depth += step
        if depth == 0 and "}" in braces:
            out[name], name = "\n".join(held), TOP
    if name:
        raise SystemExit(f"c-diff: {name} does not end")
    return out | {TOP: "\n".join(top)}


def runs(lines: list[str]) -> Iterator[list[str]]:
    """Rows of moves, of increments, of decrements; every other line alone. A move ends the row when it reads or writes what the
    row writes, or writes what it reads."""
    run: list[str] = []
    before, targets, read = "", set[str](), set[str]()
    for line in lines:
        move, count = MOVE.match(line), COUNT.match(line)
        kind = "move" if move else count[1] if count else ""
        if run and (kind != before or not kind or move and (move[1] in targets | read or move[2] in targets)):
            yield run
            run, targets, read = [], set(), set()
        run.append(line)
        before = kind
        if move:
            targets.add(move[1])
            read.add(move[2])
    if run:
        yield run


def digest(*parts: object) -> str:
    return hashlib.blake2b(repr(parts).encode(), digest_size=12).hexdigest()


def canonical(text: str) -> list[list[str]]:
    """The text under names given by use: a name's color = its type + where it stands, refined by the colors beside it."""
    lines = text.splitlines()
    color = {name: kind for line in lines if DECLARATIONS.match(line) for kind, name in DECLARED.findall(line)}
    slots = list(runs([line for line in lines if not DECLARATIONS.match(line)]))
    uses: dict[str, list[tuple[int, str, int, list[str]]]] = {}
    for slot, run in enumerate(slots):
        for line in run:
            names = LOCAL.findall(line)
            shape = LOCAL.sub("?", line)
            for place, name in enumerate(names):
                uses.setdefault(name, []).append((slot, shape, place, names))
    color = {name: color.get(name, "") for name in uses}
    classes = 0
    while len(set(color.values())) > classes:
        classes = len(set(color.values()))
        color = {name: digest(color[name], sorted((slot, shape, place, [color[other] for other in names])
                                                  for slot, shape, place, names in found)) for name, found in uses.items()}
    order = {name: f"v{index}" for index, name in enumerate(sorted(color, key=lambda name: color[name]))}
    return [sorted(LOCAL.sub(lambda found: order[found[0]], line) for line in run) for run in slots]


def changed(old: str, new: str) -> list[str]:
    """Names of the functions + constants that differ between two C texts."""
    before, after = functions(old), functions(new)
    names = [name for name in sorted(before.keys() | after.keys()) if name != TOP and before.get(name) != after.get(name)
             and not (name in before and name in after and canonical(before[name]) == canonical(after[name]))]
    lines = [Counter(line for line in side[TOP].splitlines() if not PROTOTYPE.match(line)) for side in (before, after)]
    return names + sorted({line[:200] for line in ((lines[0] - lines[1]) + (lines[1] - lines[0]))})


def sources(root: Path) -> dict[str, Path]:
    return {path.relative_to(root).as_posix(): path for path in root.rglob("*.c")} if root.is_dir() else {TOP: root}


PLANT = """lean_object* l_f(lean_object* v_a_1_, uint8_t v_b_2_){
_start:
{
lean_object* v_x_3_; lean_object* v_y_4_; lean_object* v_z_5_; uint8_t v_w_6_;
v_x_3_ = lean_ctor_get(v_a_1_, 0);
v_y_4_ = l_g(v_x_3_, "}");
lean_inc(v_x_3_);
lean_inc_ref(v_y_4_);
lean_dec(v_a_1_);
if (v_b_2_ == 0)
{
v_z_5_ = v_x_3_;
v_w_6_ = v_b_2_;
goto v_jp_7_;
}
return v_y_4_;
v_jp_7_:
{
return l_h(v_z_5_, v_w_6_, v_y_4_);
}
}
}
static const char l_k[] = "k";"""


def self_test() -> int:
    move = ("v_z_5_ = v_x_3_;\nv_w_6_ = v_b_2_;", "v_w_6_ = v_b_2_;\nv_z_5_ = v_x_3_;")
    counts = ("lean_inc(v_x_3_);\nlean_inc_ref(v_y_4_);", "lean_inc_ref(v_y_4_);\nlean_inc(v_x_3_);")
    chain = PLANT.replace("goto v_jp_7_;", "v_y_4_ = v_z_5_;\ngoto v_jp_7_;")
    rows = [("the text itself", PLANT, []),
            ("other numbers", re.sub(r"_(\d)_", lambda found: f"_{int(found[1]) + 90}_", PLANT), []),
            ("declarations in another order", PLANT.replace("lean_object* v_x_3_; lean_object* v_y_4_;",
                                                           "lean_object* v_y_4_; lean_object* v_x_3_;"), []),
            ("moves in another order", PLANT.replace(*move), []),
            ("increments in another order", PLANT.replace(*counts), []),
            ("a decrement before an increment", PLANT.replace("lean_inc_ref(v_y_4_);\nlean_dec(v_a_1_);",
                                                              "lean_dec(v_a_1_);\nlean_inc_ref(v_y_4_);"), ["l_f"]),
            ("an increment less", PLANT.replace("lean_inc(v_x_3_);\n", ""), ["l_f"]),
            ("a prototype more", PLANT + "\nlean_object* l_g(lean_object*, lean_object*);", []),
            ("another operand", PLANT.replace("l_h(v_z_5_, v_w_6_, v_y_4_)", "l_h(v_z_5_, v_w_6_, v_z_5_)"), ["l_f"]),
            ("operands exchanged", PLANT.replace("l_h(v_z_5_, v_w_6_, v_y_4_)", "l_h(v_y_4_, v_w_6_, v_z_5_)"), ["l_f"]),
            ("another field", PLANT.replace("v_a_1_, 0)", "v_a_1_, 1)"), ["l_f"]),
            ("another type", PLANT.replace("lean_object* v_z_5_;", "uint8_t v_z_5_;"), ["l_f"]),
            ("a move from the wrong source", PLANT.replace("v_z_5_ = v_x_3_;", "v_z_5_ = v_y_4_;"), ["l_f"]),
            ("lines in another order", PLANT.replace("v_y_4_ = l_g(v_x_3_, \"}\");\n", "").replace(
                "v_x_3_ = lean", "v_y_4_ = l_g(v_x_3_, \"}\");\nv_x_3_ = lean"), ["l_f"]),
            ("another constant", PLANT.replace('"k"', '"q"'), ['static const char l_k[] = "k";', 'static const char l_k[] = "q";']),
            ("a function more", PLANT + "\nvoid l_m(){\n}", ["l_m"])]
    grade = [(name, changed(PLANT, text), want) for name, text, want in rows]
    grade.append(("a move before the one it reads", changed(chain, chain.replace(
        "v_z_5_ = v_x_3_;\nv_w_6_ = v_b_2_;\nv_y_4_ = v_z_5_;", "v_y_4_ = v_z_5_;\nv_z_5_ = v_x_3_;\nv_w_6_ = v_b_2_;")), ["l_f"]))
    bad = [f"{name}: {said} for {want}" for name, said, want in grade if said != want]
    print("\n".join([*bad, f"c-diff self-test: cases={len(grade)} failed={len(bad)}"]))
    return 1 if bad else 0


def main(argv: list[str]) -> int:
    if argv == ["--self-test"]:
        return self_test()
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("old", type=Path)
    parser.add_argument("new", type=Path)
    parser.add_argument("--may", nargs="+", default=[], metavar="PART")
    args = parser.parse_args(argv)
    before, after = sources(args.old), sources(args.new)
    if not before or not after:
        parser.error("no C file on one side")
    said, same = list[tuple[str, str]](), 0
    for name in sorted(before.keys() | after.keys()):
        if name not in before or name not in after:
            said.append((name, "a file of one side alone"))
            continue
        old, new = before[name].read_text(), after[name].read_text()
        same += old == new
        said += [(name, part) for part in (changed(old, new) if old != new else [])]
    beyond = [part for _, part in said if not any(may in part for may in args.may)]
    for name, part in said:
        print(f"changed {name}: {part}")
    print(f"c-diff: files={len(before.keys() | after.keys())} identical={same} changed={len(said)} beyond={len(beyond)}")
    return 1 if beyond else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
