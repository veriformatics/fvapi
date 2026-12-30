"""Stage `code` (contract docs/contracts/U5-lookup.md G9): `fvapi fingerprint` + the nearest entry, against
cf1.py = a second implementation from docs/code-cf1.md.

    check.py FVAPI NEAR [--seed N] [--count N]     NEAR = exe fvapi-code-near
    check.py --vectors                             docs/code-cf1/vectors.json, written anew
"""

from __future__ import annotations

import argparse
import concurrent.futures
import hashlib
import json
import os
import pathlib
import random
import subprocess
import sys
import tempfile
from collections.abc import Callable, Iterator
from typing import Any

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import cf1  # noqa: E402 -- isolated mode: this directory is not on the path
import wasm  # noqa: E402
from cf1 import DATA, ELEMENT, FUNCTION, GLOBAL, MEMORY, TABLE, TAG, TYPE  # noqa: E402
from wasm import END, Arg, Code, Function, Import, Module, Ref  # noqa: E402

VECTORS = pathlib.Path(__file__).resolve().parents[2] / "docs/code-cf1/vectors.json"
EXITS = {"malformed": 2, "too_large": 2, "unsupported": 6}
WORDS = ("function", "type", "table", "memory", "global", "tag", "data segment", "element segment")


# What docs/code-cf1.md + G2 say of a file

def numbers(m: cf1.Module) -> dict[str, object]:
    def exported(name: str) -> int | None:
        return next((index for own, kind, index in m.exports if kind == 0 and own == name), None)

    sizes = " ".join(map(str, m.segments))
    own = {"imports": m.imports, "segments": sizes if 0 < len(sizes) <= 1024 else None, "data_bytes": sum(m.segments),
           "start": m.start, "call_ctors": exported("__wasm_call_ctors"),
           "apply_data_relocs": exported("__wasm_apply_data_relocs"), "initialize": exported("_initialize")}
    return {name: value for name, value in own.items() if value is not None}


def row(m: cf1.Module, index: int, listing: bool = False) -> dict[str, object]:
    names = [name for name, kind, own in m.exports if kind == 0 and own == index and 1 <= len(name.encode()) <= 256]
    found: dict[str, object] = {"name": min(names)} if names else {}
    found["index"] = index
    try:
        things, text = cf1.listing(m, index)
    except cf1.Refused as cause:
        return found | {"refused": str(cause)}
    if listing:
        found["listing"] = text.hex()
    return found | {"fingerprint": cf1.fingerprint(text), "things": cf1.spelled(things)}


def exported(m: cf1.Module) -> list[int]:
    return sorted({index for _, kind, index in m.exports if kind == 0 and index in own(m)})


def own(m: cf1.Module) -> range:
    return range(m.imports, len(m.things[FUNCTION]))


def told(held: bytes, asked: list[int] | None = None) -> tuple[dict[str, object], int]:
    """The JSON of `fvapi --json fingerprint` without its details, its exit."""
    try:
        m = cf1.Module(held)
    except cf1.Refused as cause:
        return {"cause": str(cause), "error": str(cause)}, EXITS[str(cause)]
    rows = [row(m, index) for index in (exported(m) if asked is None else sorted(set(asked)))]
    exits = {EXITS[str(one["refused"])] for one in rows if "refused" in one}
    code = numbers(m) | {"functions": rows}
    return {"artifact_sha256": hashlib.sha256(held).hexdigest(), "code": code}, 0 if asked is None else min(exits, default=0)


# Cases

def function(code: Code, type_: int = 0, held: bytes = b"\0") -> Function:
    return Function(type_, held, [*code, *END])


def cases() -> Iterator[tuple[str, bytes]]:
    """Name, file: a case for each clause of docs/code-cf1.md."""
    unit, one = b"\x60\0\0", b"\x60\1\x7f\1\x7f"

    def call(index: int) -> Code:
        return [b"\x10", Ref(FUNCTION, index)]

    simple = Module(types=[one], functions=[function([b"\x20\0\x41\x2a\x6a"])], exports=[(b"f", FUNCTION, 0)])
    yield "no function", wasm.file(Module())
    yield "one function", wasm.file(simple)
    yield "another constant", wasm.file(Module(types=[one], functions=[function([b"\x20\0\x41\x2b\x6a"])]))
    yield "a constant in more bytes", wasm.file(Module(types=[one], functions=[function([b"\x20\0\x41\xaa\0\x6a"])]))
    yield "locals split", wasm.file(Module(types=[one], functions=[function([], 0, b"\2\1\x7f\1\x7f"), function([], 0, b"\1\2\x7f")]))
    yield "calls: itself, each other, one twice", wasm.file(Module(types=[unit], functions=[
        function(call(0)), function(call(2)), function(call(1)), function(call(0) + call(0) + call(1))]))
    yield "two functions alike are two", wasm.file(Module(types=[unit], functions=[
        function([]), function([]), function(call(0) + call(1)), function(call(0) + call(0))]))
    yield "two types alike are two", wasm.file(Module(types=[unit, unit], functions=[
        function([]), function(call(0), 1), function(call(0), 0)]))
    yield "indices in more bytes than they need", wasm.file(Module(types=[unit], functions=[
        function([]), function([b"\x10", Ref(FUNCTION, 0, more=4)])]))
    sources = [Import(b"env", b"a", FUNCTION, 0), Import(b"env", b"a", FUNCTION, 0), Import(b"en", b"va", FUNCTION, 0),
               Import(b"m", b"t", TABLE, b"\x70\1\1\5"), Import(b"m", b"m", MEMORY, b"\3\1\2"),
               Import("é".encode(), b"", GLOBAL, b"\x7f\0"), Import(b"m", b"x", TAG, 0)]
    yield "imports of each kind, one brought twice", wasm.file(Module(types=[unit], imports=sources, functions=[
        function(call(0) + call(1) + call(2)), function(call(1) + call(0)),
        function([b"\x23", Ref(GLOBAL, 0), b"\x25", Ref(TABLE, 0), b"\x3f", Ref(MEMORY, 0), b"\x08", Ref(TAG, 0)])]))
    yield "own things of each kind", wasm.file(Module(
        types=[unit, one], functions=[function([
            b"\x23", Ref(GLOBAL, 1), b"\x25", Ref(TABLE, 1), b"\x3f", Ref(MEMORY, 1), b"\x08", Ref(TAG, 1),
            b"\xfc\x08", Ref(DATA, 1), Ref(MEMORY, 0), b"\xfc\x0c", Ref(ELEMENT, 1), Ref(TABLE, 0)])],
        tables=[(b"\x70\0\1", []), (b"\x6f\5\1\2", [b"\xd0\x6f", *END])], memories=[b"\0\1", b"\7\1\2"], tags=[0, 1],
        globals=[(b"\x7f\0", [b"\x41\0", *END]), (b"\x7e\1", [b"\x42\0", *END])],
        elements=[[], [0]], data=[(1, [], b"a"), (0, [b"\x41\0", *END], b"bc"), (2, [b"\x41\0", *END], b"")]))
    yield "a call through a table names type and table alone", wasm.file(Module(
        types=[unit, one], functions=[function([b"\x41\0\x11", Ref(TYPE, 1), Ref(TABLE, 0)]), function([], 1)],
        tables=[(b"\x70\0\1", [])], elements=[[1]]))
    loads: list[Code] = [[b"\x28", Arg(2, 0, False, b"\4")], [b"\x28", Arg(2, 0, True, b"\4")], [b"\x28", Arg(2, 1, True, b"\4")],
                         [b"\x28", Arg(1, 0, False, b"\4")], [b"\x28", Arg(2, 0, False, b"\x84\0")]]
    yield "memory 0 left out, memory 0 named, memory 1", wasm.file(Module(types=[unit], functions=[function(own) for own in loads], memories=[b"\0\1"] * 2))
    yield "a load without a memory", wasm.file(Module(types=[unit], functions=[function(loads[0])]))
    yield "block types", wasm.file(Module(types=[unit, one] + [unit] * 63, functions=[
        function([b"\2\x40\x0b\3\x7f\x0b"]), function([b"\2", Ref(TYPE, 1, True), b"\x0b"]), function([b"\4", Ref(TYPE, 64, True), b"\5\x0b"]),
        function([b"\xd0\x70\xd0", Ref(TYPE, 1, True)])]))
    yield "exceptions", wasm.file(Module(types=[unit], tags=[0, 0], functions=[
        function([b"\x1f\x40\4\0", Ref(TAG, 1), b"\0\1", Ref(TAG, 0), b"\1\2\2\3\0\x0b"]),
        function([b"\6\x40\7", Ref(TAG, 0), b"\x09\0\x19\x0b"])]))
    yield "a table of branches, a choice with types", wasm.file(Module(types=[unit], functions=[function([b"\x0e\2\0\1\2\x1c\1\x7f"])]))
    yield "vectors, threads", wasm.file(Module(types=[unit], memories=[b"\3\1\1"], functions=[
        function([b"\xfd\x0c" + bytes(range(16)), b"\xfd\x54", Arg(0, 0, False, b"\0"), b"\7"]),
        function([b"\xfe\3\0\xfe\x10", Arg(2, 0, False, b"\0")]), function([b"\xfd\x9a\1"])]))
    yield "flags of a memory argument that are left out", wasm.file(Module(types=[unit], memories=[b"\3\1\1"], functions=[
        function([b"\xfe\x10\x12\1\0"]), function([b"\x28\x22\0\0"]), function([b"\x28\x80\1\0"]), function([b"\x28\x0f\0\x1a"])]))
    yield "a group left out", wasm.file(Module(types=[unit], functions=[function([b"\xfb\0\0"]), function(call(0)), function([])]))
    yield "a group left out in a global's first value", wasm.file(Module(types=[unit], functions=[function([])], globals=[(b"\x6c\0", [b"\x41\0\xfb\x1c", *END])]))
    yield "a local's type in two bytes", wasm.file(Module(types=[unit], functions=[function([], 0, b"\1\1\x63\x70"), function([]), function(call(0))]))
    yield "a data + an element segment that are not there", wasm.file(Module(types=[unit], functions=[function([b"\xfc\x09", Ref(DATA, 0)]), function([b"\xfc\x0d", Ref(ELEMENT, 3)])]))
    yield "a number's bits past its width, a byte behind a fence", wasm.file(Module(types=[unit], functions=[
        function([b"\x41\x80\x80\x80\x80\x08\x1a"]), function([b"\xfe\3\1"])]))
    yield "an import's name that is no text", wasm.file(Module(types=[unit], imports=[Import(b"\xff", b"\xc0\x80", FUNCTION, 0)], functions=[function(call(0))]))
    yield "code that ends in a number", wasm.file(Module(types=[unit], functions=[Function(0, b"\0", [b"\x41\x0b"]), function(call(0))]))
    yield "a function that is not there", wasm.file(Module(types=[unit], functions=[function(call(9)), function([], 9)]))
    many = [function([])] * 260
    yield "256 things, 257", wasm.file(Module(types=[unit], functions=[
        function([part for i in range(2, 256) for part in call(i)]), function([part for i in range(2, 257) for part in call(i)]), *many]))
    yield "names", wasm.file(Module(types=[unit], functions=[function([]), function([]), function([])], exports=[
        (b"z", FUNCTION, 0), ("é".encode(), FUNCTION, 0), (b"b", FUNCTION, 1), (b"a", FUNCTION, 1), (b"", FUNCTION, 2),
        (b"n" * 257, FUNCTION, 2), (b"_initialize", FUNCTION, 2)], start=1))
    yield "segments as text up to 1,024 characters", wasm.file(Module(data=[(1, [], b"")] * 512 + [(1, [], b"0123456789")]))
    yield "segments as longer text", wasm.file(Module(data=[(1, [], b"")] * 513))
    held = wasm.file(simple)
    yield "nothing", b""
    yield "another version", held[:4] + b"\2" + held[5:]
    yield "cut off", held[:-1]
    yield "a section twice", held + held[8:]
    yield "sections in another order", held[:8] + b"\3\2\1\0" + b"\1\4\1\x60\0\0" + b"\x0a\4\1\2\0\x0b"
    yield "a byte behind a section's contents", held[:8] + b"\1\5\1\x60\0\0\0"
    yield "a section of an unknown number", held + b"\x0e\0"
    yield "custom sections anywhere, of any contents", held[:8] + b"\0\3abc" + held[8:] + b"\0\0"
    yield "a function without code", held[:8] + b"\1\4\1\x60\0\0" + b"\3\2\1\0"
    yield "a type of another form", held[:8] + b"\1\3\1\x5f\0"
    yield "a type in two bytes", held[:8] + b"\1\6\1\x60\1\x63\0\0"
    yield "limits with another flag", held[:8] + b"\5\3\1\x08\0"
    yield "no magic number", b"\0asn" + held[4:]
    yield "imports in the compact form", held[:8] + b"\2\x08\1\1m\0\x7e\2\0\0"
    yield "an export of another kind", held[:8] + b"\7\4\1\0\5\0"
    yield "a data segment of another form", held[:8] + b"\x0b\4\1\3\0\0"
    yield "a tag of another form", held[:8] + b"\x0d\3\1\1\0"
    yield "a global with another flag", held[:8] + b"\6\6\1\x7f\2\x41\0\x0b"
    yield "a table's longer form with another byte", held[:8] + b"\4\x09\1\x40\1\x70\0\0\xd0\x70\x0b"
    yield "a catch of another kind", wasm.file(Module(types=[unit], tags=[0], functions=[function([b"\x1f\x40\1\4\0\x0b"]), function([]), function(call(0))]))
    yield "an export's name that is no text", wasm.file(Module(types=[unit], functions=[function([])], exports=[(b"\xff", FUNCTION, 0)]))


def vectors() -> str:
    found = []
    for name, held in cases():
        case: dict[str, object] = {"name": name, "file": held.hex()}
        try:
            m = cf1.Module(held)
        except cf1.Refused as cause:
            found.append(case | {"refused": str(cause)})
            continue
        found.append(case | {"module": numbers(m), "functions": [row(m, index, True) for index in own(m) if index < 8]})
    return "[\n" + ",\n".join(json.dumps(one, ensure_ascii=False) for one in found) + "\n]\n"


# The programs

class Programs:
    def __init__(self, fvapi: str, near: str, work: str) -> None:
        self.fvapi, self.near, self.work, self.failed, self.ran = os.path.abspath(fvapi), os.path.abspath(near), pathlib.Path(work), 0, 0

    def fail(self, name: str, *why: object) -> None:
        self.failed += 1
        if self.failed <= 20:
            print(f"code: FAIL {name}:", *(str(one)[:400] for one in why))

    def says(self, path: pathlib.Path, *asked: str, json_: bool = True) -> tuple[object, int]:
        ran = subprocess.run([self.fvapi, *(["--json"] if json_ else []), "fingerprint", str(path), *asked], capture_output=True, check=False)
        if not json_:
            return ran.stdout.decode(), ran.returncode
        try:
            return json.loads(ran.stdout), ran.returncode
        except ValueError:
            return repr(ran.stdout[:200] + ran.stderr[:200]), ran.returncode

    def compare(self, name: str, held: bytes, asked: list[int] | None = None, cause: bool = True) -> None:
        self.ran += 1
        path = self.work / (hashlib.sha256(name.encode()).hexdigest()[:20] + ".wasm")
        path.write_bytes(held)
        found, exit_ = self.says(path, *(f"#{index}" for index in asked or []))
        path.unlink()
        want, wanted = told(held, asked)
        found = plain(found, cause)
        if found != plain(want, cause) or cause and exit_ != wanted:
            self.fail(name, "exit", exit_, "want", wanted, first(found, plain(want, cause)), held.hex())


def plain(said: object, cause: bool) -> object:
    """Without the details, each of which is there; the causes of a refusal as one, unless they count."""
    if isinstance(said, list):
        return [plain(one, cause) for one in said]
    if not isinstance(said, dict):
        return said
    if "detail" in said and not said["detail"]:
        return "no detail"
    if not cause and "cause" in said:
        return "refused"
    return {key: "yes" if key == "refused" and not cause else plain(one, cause) for key, one in said.items() if key != "detail"}


def first(found: object, want: object) -> str:
    """Where two answers part."""
    if isinstance(found, dict) and isinstance(want, dict):
        for key in sorted(found.keys() | want.keys()):
            if found.get(key) != want.get(key):
                return f".{key}" + first(found.get(key), want.get(key))
    if isinstance(found, list) and isinstance(want, list):
        for at, (a, b) in enumerate(zip(found, want, strict=False)):
            if a != b:
                return f"[{at}]" + first(a, b)
        return f" {len(found)} rows, want {len(want)}"
    return f" {found!r}, want {want!r}"


def spoiled(r: random.Random, held: bytes) -> bytes:
    """One to three bytes other, gone or more."""
    text = bytearray(held)
    for _ in range(r.randint(1, 3)):
        at = r.randrange(8, len(text)) if len(text) > 8 else 0
        match r.randrange(4):
            case 0:
                del text[at : at + 1]
            case 1:
                text.insert(at, r.randrange(256))
            case _:
                text[at : at + 1] = bytes([r.choice((r.randrange(256), 0, 1, 0x7F, 0x80, 0xFF))])
    return bytes(text)


def generated(programs: Programs, seed: int) -> None:
    r = random.Random(seed)
    m = wasm.module(r)
    held = wasm.file(m)
    every = [m.brought(FUNCTION) + i for i in range(len(m.functions))]
    programs.compare(f"generated {seed}", held, every)
    programs.compare(f"generated {seed}, its exports", held)
    other, to = wasm.renumbered(r, m)
    text = wasm.file(other)
    programs.compare(f"renumbered {seed}", text, [other.brought(FUNCTION) + i for i in range(len(other.functions))])
    a, b = cf1.Module(held), cf1.Module(text)
    for index in every:  # the second implementation's own law: only the numbers changed
        before, after = row(a, index), row(b, to[FUNCTION][index])
        if before.get("fingerprint") != after.get("fingerprint") or before.get("refused") != after.get("refused"):
            programs.fail(f"renumbered {seed}", index, "another listing")
    for i in range(4):
        bad = spoiled(r, held)
        try:
            count = len(cf1.Module(bad).things[FUNCTION])
        except cf1.Refused:
            count = 0
        low = cf1.Module(bad).imports if count else 0
        programs.compare(f"spoiled {seed} {i}", bad, list(range(low, count)) or None, cause=False)


# The nearest entry (G4, G5)

def known(m: cf1.Module, index: int) -> tuple[list[tuple[int, int]], bytes] | None:
    try:
        return cf1.listing(m, index)
    except cf1.Refused:
        return None


def nearest(ours: cf1.Module, entries: list[tuple[str, cf1.Module, list[int]]]) -> list[dict[str, object]]:
    def lined(m: cf1.Module, things: list[tuple[int, int]]) -> list[tuple[int, bool]]:
        return [(kind, kind == FUNCTION and index >= m.imports) for kind, index in things]

    names = ("imports", "segments", "data_bytes", "start", "call_ctors", "apply_data_relocs", "initialize")
    words = ("imported functions", "data segments", "data bytes", "start function", "export __wasm_call_ctors",
             "export __wasm_apply_data_relocs", "export _initialize")
    mine = [(index, own) for index in exported(ours) if (own := known(ours, index))]
    found: list[tuple[int, int, str, dict[str, object]]] = []
    for id_, m, functions in entries:
        a, b = numbers(m), numbers(ours)
        modules = [[word, *(None if one.get(name) is None else str(one[name]) for one in (a, b))]
                   for name, word in zip(names, words, strict=True) if a.get(name) != b.get(name)]
        pairs, listings, apart = [], {}, len(modules)
        for proven in functions:
            theirs = known(m, proven)
            assert theirs is not None
            things, text = theirs
            fits = [(index, own) for index, (own, same) in mine if same == text and lined(ours, own) == lined(m, things)]
            if not fits:
                continue
            listings[text] = len(text)
            apart += min(sum(x != y for x, y in zip(things, own, strict=True)) for _, own in fits)
            for index, own in fits:
                differences = []
                for k, ((kind, x), (_, y)) in enumerate(zip(things, own, strict=True)):
                    rows = [(f"{WORDS[kind]} {k} index", x, y)]
                    if kind == FUNCTION and x >= m.imports:
                        rows.append((f"function {k} defined index", x - m.imports, y - ours.imports))
                    differences += [[what, str(p), str(q)] for what, p, q in rows if p != q]
                pairs.append({"proven": proven, "own": index, "differences": differences + modules})
        if pairs:
            common = sum(listings.values())
            found.append((-common, apart, id_, {"id": id_, "common": common, "apart": apart, "pairs": pairs}))
    return [one for *_, one in sorted(found, key=lambda one: one[:3])]


def near(programs: Programs, seed: int) -> None:
    r = random.Random(f"near {seed}")
    programs.ran += 1
    base = wasm.module(r)
    base.exports += [(f"f{i}".encode(), FUNCTION, base.brought(FUNCTION) + i) for i in range(len(base.functions)) if r.random() < 0.8]
    files = {"own": base}
    for i in range(r.randint(1, 5)):
        files[f"e.{i}"] = wasm.renumbered(r, base, r.random() < 0.7)[0] if r.random() < 0.8 else wasm.module(r)
    arguments, entries = [], []
    paths = {}
    for name, m in files.items():
        paths[name] = programs.work / f"near-{seed}-{name}.wasm"
        paths[name].write_bytes(wasm.file(m))
        read = cf1.Module(wasm.file(m))
        held = [index for index in own(read) if known(read, index)]
        picked = sorted(r.sample(held, r.randint(1, len(held)))) if held else []
        if picked and (name != "own" or r.random() < 0.3):
            entries.append((name, read, picked))
            arguments.append(f"{name}={paths[name]}#" + "#".join(map(str, picked)))
    ran = subprocess.run([programs.near, str(paths["own"]), *arguments], capture_output=True, check=False)
    want = nearest(cf1.Module(wasm.file(base)), entries)
    try:
        found = json.loads(ran.stdout)
    except ValueError:
        found = repr(ran.stdout[:200] + ran.stderr[:200])
    if found != want:
        programs.fail(f"near {seed}", first(found, want))
    for path in paths.values():
        path.unlink()


# The command

def command(programs: Programs) -> None:
    unit = b"\x60\0\0"
    m = Module(types=[unit], imports=[Import(b"m", b"i", FUNCTION, 0)], functions=[function([]), function([b"\xfb\0"]), function([b"\x10", Ref(FUNCTION, 77)])],
               exports=[(b"seven", FUNCTION, 1), (b"#3", FUNCTION, 1), (b"left", FUNCTION, 2), (b"bad", FUNCTION, 3), (b"in", FUNCTION, 0), (b"m", MEMORY, 0),
                        (b"-x", FUNCTION, 1), ("tab\there".encode(), FUNCTION, 1), (b"#x", FUNCTION, 1), (b"#1_0", FUNCTION, 2)], memories=[b"\0\0"])
    path = programs.work / "command.wasm"
    path.write_bytes(wasm.file(m))
    held = cf1.Module(path.read_bytes())
    digest = hashlib.sha256(path.read_bytes()).hexdigest()
    alone = str(row(held, 1)["fingerprint"])
    (programs.work / "text").write_text("no module")

    def report(*rows: int) -> dict[str, Any]:
        return {"artifact_sha256": digest, "code": numbers(held) | {"functions": [row(held, index) for index in rows]}}

    def refused(cause: str, error: str | None = None) -> dict[str, Any]:
        return {"cause": cause, "error": error or cause}

    table: list[tuple[str, tuple[str, ...], dict[str, Any], int]] = [
        ("all", (str(path),), report(1, 2, 3), 0),
        ("one by its name", (str(path), "seven"), report(1), 0),
        ("one by its index, twice, by a name too", (str(path), "#1", "#1", "seven"), report(1), 0),
        ("an index before a name that looks like one", (str(path), "#3"), report(3), 2),
        ("a name of an option's form", (str(path), "-x"), report(1), 0),
        ("one that is left out", (str(path), "left"), report(2), 6),
        ("two causes", (str(path), "left", "bad"), report(2, 3), 2),
        ("ascending", (str(path), "left", "seven"), report(1, 2), 6),
        ("an imported one", (str(path), "in"), refused("missing_function", "malformed"), 2),
        ("no function's name", (str(path), "m"), refused("missing_function", "malformed"), 2),
        ("no such name", (str(path), "seven", "none"), refused("missing_function", "malformed"), 2),
        ("an index past the end", (str(path), "#4"), refused("missing_function", "malformed"), 2),
        ("no number", (str(path), "#"), refused("missing_function", "malformed"), 2),
        ("a name behind its #", (str(path), "#x"), report(1), 0),
        ("digits with a mark between", (str(path), "#1_0"), report(2), 6),
        ("no file", (), refused("usage"), 2),
        ("an option", ("--all", str(path)), refused("usage"), 2),
        ("a file that is not there", (str(programs.work / "none"),), refused("unreadable_file", "malformed"), 2),
        ("a directory", (str(programs.work),), refused("unreadable_file", "malformed"), 2),
        ("no module", (str(programs.work / "text"),), refused("malformed"), 2)]
    for name, arguments, want, exit_ in table:
        programs.ran += 1
        ran = subprocess.run([programs.fvapi, "--json", "fingerprint", *arguments], capture_output=True, check=False)
        found = plain(json.loads(ran.stdout), True) if ran.stdout.endswith(b"}\n") else repr(ran.stdout)
        if (found, ran.returncode, ran.stderr) != (want, exit_, b""):
            programs.fail(f"command, {name}", "exit", ran.returncode, "want", exit_, first(found, want), ran.stderr)
        ran = subprocess.run([programs.fvapi, "fingerprint", *arguments], capture_output=True, check=False)
        if "cause" in want:
            good = ran.stdout == b"" and ran.stderr.decode().startswith(f"fvapi: fingerprint: {want['cause']}: ")
        else:
            lines = [(f"{one['fingerprint']}  " if "fingerprint" in one else f"- {one['refused']}  ") + str(one["name"]) for one in want["code"]["functions"]]
            good = ran.stdout.decode() == "".join(line + "\n" for line in lines) and ran.stderr == b""
        if not good or ran.returncode != exit_:
            programs.fail(f"command as text, {name}", ran.returncode, ran.stdout, ran.stderr)
    if not alone.startswith("cf1:"):
        programs.fail("command", alone)


def limits(programs: Programs) -> None:
    """A listing of 2,097,152 bytes, one of two more; a deep chain of calls; a long function."""
    unit = b"\x60\0\0"
    room = (cf1.MOST_BYTES - len(cf1.listing(cf1.Module(wasm.file(Module(types=[unit], functions=[function([])]))), 0)[1])) // 2
    for more in (0, 1):
        held = wasm.file(Module(types=[unit], functions=[function([b"\1" * (room + more)])]))
        size = len(cf1.listing(cf1.Module(held), 0)[1]) if more == 0 else 0
        if more == 0 and size != cf1.MOST_BYTES:
            programs.fail("limits", size)
        programs.compare(f"a listing of the most bytes + {2 * more}", held, [0])
    chain = [function([b"\x10", Ref(FUNCTION, i + 1)]) for i in range(253)] + [function([])] * 3
    programs.compare("a chain of calls", wasm.file(Module(types=[unit], functions=chain)), [0, 1])


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("programs", nargs="*")
    parser.add_argument("--vectors", action="store_true")
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--count", type=int, default=250)
    arguments = parser.parse_args()
    if arguments.vectors:
        VECTORS.parent.mkdir(exist_ok=True)
        VECTORS.write_text(vectors(), encoding="utf-8")
        return 0
    with tempfile.TemporaryDirectory() as work:
        fvapi, near_ = arguments.programs
        programs = Programs(fvapi, near_, work)
        if VECTORS.read_text(encoding="utf-8") != vectors():
            programs.fail("vectors", "docs/code-cf1/vectors.json is not what cf1.py says of its files")
        work_: list[tuple[Callable[..., None], tuple]] = [(command, ()), (limits, ())]
        for case in json.loads(VECTORS.read_text(encoding="utf-8")):
            held = bytes.fromhex(case["file"])
            work_ += [(programs.compare, (case["name"], held))]
            if case.get("functions"):
                work_ += [(programs.compare, (case["name"] + ", each", held, [one["index"] for one in case["functions"]]))]
        every = wasm.file(wasm.every_opcode())
        work_ += [(programs.compare, ("every opcode", every, list(own(cf1.Module(every)))))]
        for seed in range(arguments.seed, arguments.seed + arguments.count):
            work_ += [(generated, (seed,)), (near, (seed,))]
        with concurrent.futures.ThreadPoolExecutor(len(os.sched_getaffinity(0))) as pool:
            for done in [pool.submit(what, *given) if what == programs.compare else pool.submit(what, programs, *given) for what, given in work_]:
                done.result()
        print(f"code: ran={programs.ran} failed={programs.failed}")
        return 1 if programs.failed or programs.ran < 100 else 0


if __name__ == "__main__":
    sys.exit(main())
