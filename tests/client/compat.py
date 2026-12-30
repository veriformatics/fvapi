#!/usr/bin/env python3
"""The compatibility corpus through the client (contract docs/contracts/U2-trust.md P2): the shipped program judges each
pinned export of verify/compat/ against the pinned challenge, with the comparator + all six kernels as its own profile
has them. A stand-in for the helper hands over the challenge that the helper once wrote (verify/compat/make.py).

usage: compat.py FVAPI [CASE ...]
"""

from __future__ import annotations

import hashlib
import io
import json
import os
import shutil
import subprocess
import sys
import tarfile
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[2]
CORPUS = ROOT / "verify/compat"
sys.path.insert(0, str(ROOT / "tests/bundle"))
import bundles  # noqa: E402

HELPER = '''#!{python} -I
import json, shutil, sys
from pathlib import Path
case, run = Path({case!r}), Path(sys.argv[2])
told = json.loads((case / "case.json").read_text())
say = lambda value: print(json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=False), flush=True)
say(told["statement"])
(case / "order").write_text(sys.stdin.readline())
for name in ("challenge", "challenge.json", "canary", "canary.json"):
    shutil.copyfile(case / name, run / name)
say({{"canary": told["canary"], "package_modules": [], "permitted_axioms": told["permitted"], "theorem": told["theorem"]}})
'''


def replay(program: Path, prefix: str, case: dict[str, Any], held: dict[str, bytes], work: Path) -> list[str]:
    """What came of the case otherwise than it has to."""
    changed = [name for name, sha256 in case["files"].items() if hashlib.sha256(held[name]).hexdigest() != sha256]
    if changed or set(held) != set(case["files"]):
        return [f"not the pinned files: {changed or sorted(held)}"]
    for name, text in held.items():
        (work / name).write_bytes(text)
    (work / "case.json").write_text(json.dumps(case))
    tools = work / "bin"
    tools.mkdir()
    try:
        os.link(program, tools / "fvapi")  # it looks for its helper beside itself
    except OSError:
        shutil.copy2(program, tools / "fvapi")
    helper = tools / "fvapi-digest"
    helper.write_text(HELPER.format(python=sys.executable, case=str(work)))
    helper.chmod(0o755)

    export, digest = held["solution"], case["statement"]["statement_digest"]
    own = {"id": "vf.compat", "revision": 1, "title": case["name"], "kind": "theorem", "claim": case["about"],
           "subject": {"name": "Compat"}, "toolchain": "leanprover/lean4:v4.35.0", "licence_spdx": "Apache-2.0",
           "targets": [{"spec_id": "vf.compat", "statement_digest": digest, "module": "Compat", "declaration": case["theorem"]}],
           "terms": "provisional: internal evaluation only"}
    files = [("Compat.lean", b"-- verify/compat/make.py\n")]
    folder, cache = work / "bundle", work / "cache"
    folder.mkdir()
    (folder / "manifest.json").write_bytes(bundles.canonical(bundles.manifest(own, files, [bundles.export(export, case["axioms"])])))
    for path, text in files:
        (folder / path).write_bytes(text)
    for start in range(0, len(export), bundles.PIECE):
        piece = export[start:start + bundles.PIECE]
        name = bundles.sha256(piece)
        (cache / "objects" / name[:2]).mkdir(parents=True, exist_ok=True)
        (cache / "objects" / name[:2] / name[2:]).write_bytes(piece)
    done = subprocess.run([tools / "fvapi", "--json", "verify", folder, "--challenge", "Mine.lean", "--axioms", ",".join(case["asked"])],
                          cwd=work, capture_output=True, text=True, check=False,
                          env={**os.environ, "FVAPI_CACHE": str(cache), "FVAPI_LEAN_SYSROOT": prefix})
    try:
        told = json.loads(done.stdout)
        order = json.loads((work / "order").read_text())
    except (OSError, ValueError) as why:
        return [f"no answer: {why}: {done.returncode} {done.stdout[-600:]} {done.stderr[-600:]}"]
    said = {one["name"]: one["status"] + (f": {one['feature']}" if "feature" in one else "") for one in told.get("kernels", [])}
    seen = {
        "exit": (done.returncode, 0 if case["verdict"] == "pass" else 1),
        "verdict": (told.get("verdict"), case["verdict"]),
        "causes": (sorted(told.get("causes", [])), sorted(case["causes"])),
        "kernels": (said, case["kernels"]),
        "order": ([order[key] for key in ("axioms", "permitted", "theorem")],
                  [sorted(case["axioms"], key=str.encode), case["asked"], case["theorem"]]),
    }
    wrong = [f"{name}: {got}, not {want}" for name, (got, want) in seen.items() if got != want]
    return wrong + [f"diagnostics: {told.get('diagnostics')}"] if wrong else []


def main() -> int:
    program, chosen = Path(sys.argv[1]).resolve(), sys.argv[2:]
    corpus = json.loads((CORPUS / "cases.json").read_text())
    packed = (CORPUS / "exports.tar.xz").read_bytes()
    if hashlib.sha256(packed).hexdigest() != corpus["archive"]:
        print("FAIL verify/compat/exports.tar.xz is not the pinned file")
        return 1
    held: dict[str, dict[str, bytes]] = {}
    with tarfile.open(fileobj=io.BytesIO(packed), mode="r:xz") as archive:
        for member in archive:
            text = archive.extractfile(member)
            assert text is not None
            case, name = member.name.split("/")
            held.setdefault(case, {})[name] = text.read()
    prefix = subprocess.run(["lean", "--print-prefix"], cwd=ROOT, capture_output=True, text=True, check=True).stdout.strip()
    cases = [case for case in corpus["cases"] if not chosen or case["name"] in chosen]

    def one(case: dict[str, Any]) -> tuple[list[str], float]:
        start = time.monotonic()
        with tempfile.TemporaryDirectory(prefix="compat-", dir=ROOT / ".lake") as name:
            return replay(program, prefix, case, held.get(case["name"], {}), Path(name)), time.monotonic() - start

    failed = 0
    with ThreadPoolExecutor(2) as pool:
        for case, (wrong, took) in zip(cases, pool.map(one, cases), strict=True):
            failed += bool(wrong)
            print(f"{'FAIL' if wrong else 'ok'} {case['name']} {took:.1f} s", *wrong, sep="\n  ", flush=True)
    verdicts = {case["verdict"] for case in corpus["cases"]}
    if verdicts != {"pass", "fail"}:
        failed += 1
        print("FAIL the corpus needs a valid claim + false ones")
    print(f"compat: cases={len(cases)} failed={failed}")
    return 1 if failed or not cases else 0


if __name__ == "__main__":
    sys.exit(main())
