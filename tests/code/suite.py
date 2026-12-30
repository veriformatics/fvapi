"""Real encodings through `fvapi fingerprint` + cf1.py (contract docs/contracts/U5-lookup.md G9), a campaign: its inputs are fetched.

    suite.py FVAPI NEAR WASM_TOOLS DIR...     DIR = a checkout of github.com/WebAssembly/testsuite, or modules (*.wasm, *.so)

WASM_TOOLS turns the suite's scripts into files + says which of them are modules. Both implementations answer alike, function by function.
A module is read or refused as `unsupported`, never as `malformed`; what the suite calls malformed + the reader takes is printed with the
suite's own words, to be held against "Not asked" in docs/code-cf1.md.
"""

from __future__ import annotations

import collections
import concurrent.futures
import json
import os
import pathlib
import subprocess
import sys
import tempfile
from collections.abc import Iterator
from typing import NamedTuple

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import cf1  # noqa: E402 -- isolated mode: this directory is not on the path
import check  # noqa: E402


class Held(NamedTuple):
    name: str
    path: pathlib.Path
    told: str  # module | malformed | invalid, as the suite says; "file" = nobody says
    words: str


def scripts(tools: str, root: pathlib.Path, work: pathlib.Path) -> Iterator[Held]:
    """The files of each script; a script that the converter does not take is told, not dropped."""
    for number, script in enumerate(sorted(root.rglob("*.wast"))):
        name = str(script.relative_to(root))
        into = work / str(number)
        into.mkdir()
        ran = subprocess.run([tools, "json-from-wast", "--wasm-dir", str(into), "-o", str(into / "script.json"), str(script)], capture_output=True, check=False)
        if ran.returncode:
            print(f"suite: {name} is not converted: {ran.stderr.decode()[:160]!r}")
            continue
        for command in json.loads((into / "script.json").read_text(encoding="utf-8"))["commands"]:
            told = {"assert_malformed": "malformed", "assert_invalid": "invalid", "assert_malformed_custom": "malformed",
                    "assert_invalid_custom": "invalid"}.get(command["type"], "module")
            if str(command.get("filename", "")).endswith(".wasm"):
                yield Held(f"{name}:{command['line']}", into / command["filename"], told, str(command.get("text", "")))


def read(programs: check.Programs, one: Held) -> tuple[Held, str, list[str]]:
    """Both implementations on every function of its own → what the file came to, what each function did."""
    held = one.path.read_bytes()
    try:
        module = cf1.Module(held)
    except cf1.Refused as cause:
        programs.compare(one.name, held)
        return one, str(cause), []
    every = list(check.own(module))
    # An empty list of functions asks for the exports: the file alone.
    for at in range(0, max(len(every), 1), 400):
        programs.compare(one.name, held, every[at : at + 400] or None)
    return one, "read", [str(check.row(module, index).get("refused", "code")) for index in every]


def main(argv: list[str]) -> int:
    if len(argv) < 4:
        print(__doc__)
        return 2
    fvapi, near, tools, *roots = argv
    with tempfile.TemporaryDirectory() as base:
        work = pathlib.Path(base)
        programs, files = check.Programs(fvapi, near, base), list[Held]()
        for number, root in enumerate(map(pathlib.Path, roots)):
            (work / str(number)).mkdir()
            files += scripts(tools, root, work / str(number))
            files += [Held(str(path.relative_to(root)), path, "file", "") for kind in ("*.wasm", "*.so") for path in sorted(root.rglob(kind))]
        with concurrent.futures.ThreadPoolExecutor(len(os.sched_getaffinity(0))) as pool:
            said = list(pool.map(lambda one: read(programs, one), files))
        count = collections.Counter((one.told, file) for one, file, _ in said)
        functions = collections.Counter((one.told, code) for one, _, codes in said for code in codes)
        print("suite: files", " ".join(f"{told}/{file}={n}" for (told, file), n in sorted(count.items())))
        print("suite: functions", " ".join(f"{told}/{code}={n}" for (told, code), n in sorted(functions.items())))
        taken = collections.defaultdict[str, list[str]](list)
        for one, file, codes in said:
            if one.told == "module" and "malformed" in (file, *codes):
                programs.fail(one.name, "a module is called malformed", one.path.read_bytes()[:200].hex())
            if one.told == "malformed" and file == "read" and set(codes) <= {"code"}:
                taken[one.words].append(one.name)
        for words, names in sorted(taken.items()):
            print(f"suite: malformed + read: {words!r} {len(names)} {' '.join(names[:3])}")
        for told in ("module", "file"):
            for one, file, _ in [one for one in said if one[0].told == told and one[1] != "read"][:400]:
                print(f"suite: {told} {one.name} {file}")
        print(f"suite: ran={programs.ran} failed={programs.failed}")
        return 1 if programs.failed or not said else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
