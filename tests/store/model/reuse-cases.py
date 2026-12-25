"""A file that already lies where a batch's object goes (U4-tables S05, S06, S08, S10; model backend).

usage: python3 -I tests/store/model/reuse-cases.py DRIVER BLIND

The file is reused only when it holds the object's bytes, read to the size its stat gave; else the batch stops before its
root is current. An end reported before that size (V14 zero) is no end: early-end = the file holds the bytes + more, the
first read stops where they do, the next answers 0."""

from __future__ import annotations

import importlib
import importlib.util
import sys
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("active_work", HERE / "active-work.py")
assert spec is not None and spec.loader is not None
work = importlib.util.module_from_spec(spec)
sys.modules["active_work"] = work
spec.loader.exec_module(work)

BODY = b"reused body"
CASES: dict[str, tuple[bytes, list[dict[str, Any]], str]] = {
    "equal": (BODY, [], "created"),
    "pieces": (BODY, [{"short": 1}, {"short": 7}, {"eintr": 3}], "created"),
    "shorter": (BODY[:-1], [], "!stopped"),
    "longer": (BODY + b"!", [], "!stopped"),
    "other": (BODY[:-1] + b"?", [], "!stopped"),
    "empty": (b"", [], "!stopped"),
    "early-end": (BODY + b"more", [{"short": len(BODY)}, {"zero": True}], "!stopped"),
    "early-short": (BODY, [{"short": 4}, {"zero": True}], "!stopped"),
}


def played(ctx: Any, driver: Path, held: bytes, script: list[dict[str, Any]]) -> str:
    s = work.Scene(ctx, driver, False, False, {}, "model")
    try:
        image = importlib.import_module("TestsU4.image").genesis_image()
        image.files[image.path(ctx.oracle.blob(BODY))] = held
        s.imported(image)
        command = s.w.request(statement="s", raw_body=BODY)
        s.session.send({"op": "faults", "script": [
            {"call": "read", "role": "reused_orphan", "occurrence": i, "result": result} for i, result in enumerate(script, 1)]}).ok()
        return work.outcome(s.frame({"op": "batch", "commands": [command]})[0])
    finally:
        s.close()


def main(argv: list[str]) -> int:
    if len(argv) != 2:
        print(__doc__, file=sys.stderr)
        return 2
    ctx, failed = work.m4.hp.Ctx(argv[1]), 0
    for name, (held, script, want) in CASES.items():
        got = played(ctx, Path(argv[0]).resolve(), held, script)
        failed += got != want
        print(f"{'PASS' if got == want else 'FAIL'} {name}: {got}{'' if got == want else ', wanted ' + want}", flush=True)
    print(f"reuse-cases: cases={len(CASES)} failed={failed}")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
