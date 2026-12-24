#!/usr/bin/env python3
"""A fixture toolchain for the replay suites: links to the installed one + a few regular files.

A replay hashes every regular file below `lean --print-prefix` once (3.0 GB: 31.6 of the 43 s of CPU
one fixture replay takes on vflab). The runtime rule covers regular files alone, so the linked prefix
keeps every path + byte a replay uses and leaves its runtime check real: a nested, an empty + a
case-, dash- and slash-ordered name each move the digest of a wrong walk or sort.
Usage: prefix.py DIR, a new directory. Prints the shell assignments a suite runs under."""

import hashlib
import json
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
FILES = {"fixture": "no toolchain file\n", "Upper": "sorts before lower case\n", "n-dash": "before n/slash\n",
         "n/slash": "after n-dash\n", "n/deeper/empty": ""}


def prepare(directory: Path) -> dict[str, str]:
    lean = shutil.which("lean")
    if lean is None:
        raise FileNotFoundError("lean")
    installed = Path(subprocess.run([lean, "--print-prefix"], cwd=ROOT, capture_output=True, text=True,
                                    check=True).stdout.strip())
    prefix, shim = directory / "prefix", directory / "bin"
    prefix.mkdir(parents=True)
    shim.mkdir()
    for entry in installed.iterdir():
        (prefix / entry.name).symlink_to(entry)
    for name, text in FILES.items():
        (prefix / name).parent.mkdir(parents=True, exist_ok=True)
        (prefix / name).write_text(text)
    # Only --print-prefix changes: the version + every Lean run stay the installed toolchain's.
    wrapper = shim / "lean"
    wrapper.write_text(f"#!/bin/sh\nif [ \"$*\" = --print-prefix ]; then echo {shlex.quote(str(prefix))}\n"
                       f"else exec {shlex.quote(str(installed / 'bin/lean'))} \"$@\"\nfi\n")
    wrapper.chmod(0o755)
    # The rule: sha256 over the checksum lines of `find . -type f | LC_ALL=C sort`.
    lines = "".join(f"{hashlib.sha256(FILES[name].encode()).hexdigest()}  ./{name}\n"
                    for name in sorted(FILES, key=os.fsencode))
    profile = json.loads((ROOT / "verify/profile.json").read_text())
    profile["runtime"].update(sha256=hashlib.sha256(lines.encode()).hexdigest(), files=len(FILES))
    path = directory / "profile.json"
    path.write_text(json.dumps(profile))
    canonical = subprocess.run(["jq", "-S", "-c", "del(.id)", str(path)], capture_output=True, check=True).stdout
    profile["id"] = "sha256:" + hashlib.sha256(canonical[:-1]).hexdigest()
    path.write_text(json.dumps(profile, indent=2) + "\n")
    return {"PATH": f"{shim}:{os.environ['PATH']}", "U2_BASE_PROFILE": str(path)}


if __name__ == "__main__":
    for name, value in prepare(Path(sys.argv[1]).resolve()).items():
        print(f"export {name}={shlex.quote(value)}")
