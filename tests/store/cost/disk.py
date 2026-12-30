#!/usr/bin/env python3
"""K-disk (contract docs/contracts/U4B-cost.md § 1): two native drivers play the same seeded histories: the same replies, then the same
files (path, type, length, sha256).
usage: disk.py REFERENCE CANDIDATE BLIND [--seeds N]
Each history: every kind of command in random batches + queues, reopenings between them, checkpoints every 40 operations. Limits stay out
of reach: what E-A40 asks for a command is the one thing the two may differ in."""

from __future__ import annotations

import argparse
import hashlib
import importlib
import json
import os
import sys
from pathlib import Path
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "model"))
work = importlib.import_module("active-work")


def manifest(root: Path) -> dict[str, list[Any]]:
    """Every name below the store's directory."""
    found: dict[str, list[Any]] = {}
    for path in sorted(root.rglob("*")):
        kind = "link" if path.is_symlink() else "directory" if path.is_dir() else "file"
        data = path.read_bytes() if kind == "file" else b""
        found[str(path.relative_to(root))] = [kind, len(data), hashlib.sha256(data).hexdigest()]
    return found


def play(ctx: Any, exe: Path, seed: int) -> tuple[list[str], dict[str, list[Any]]]:
    s = work.Scene(ctx, exe, False, False, {"tail_operations": 40}, "native", seed)
    send, replies = s.session.send, list[str]()

    def heard(send: Any) -> Any:
        def sent(*args: Any, **kw: Any) -> Any:
            reply = send(*args, **kw)
            replies.append(hashlib.sha256(work.canon(reply.header)).hexdigest())
            return reply
        return sent
    s.session.send = heard(send)
    restart = s.restart

    def again() -> None:
        restart()
        s.session.send = heard(s.session.send)
    s.restart = again
    try:
        work.base(s)
        for _ in range(4):
            s.rounds(work.terms.ALL, 12)
            s.refill()
        s.frame({"op": "close"})
        return replies, manifest(s.place)
    finally:
        s.close()


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(usage=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("blind", type=Path)
    parser.add_argument("--seeds", type=int, default=6)
    args = parser.parse_args(argv)
    os.environ["FVAPI_STORE_QUIET"] = "1"
    ctx, failed = work.m4.hp.Ctx(str(args.blind)), 0
    for seed in range(1, args.seeds + 1):
        (said, one), (told, two) = (play(ctx, exe.resolve(), seed) for exe in (args.reference, args.candidate))
        differ = [name for name in sorted(one.keys() | two.keys()) if one.get(name) != two.get(name)]
        replies = [i for i, (a, b) in enumerate(zip(said, told, strict=False)) if a != b] + ([-1] if len(said) != len(told) else [])
        bad = bool(differ or replies or not one)
        failed += bad
        print(json.dumps({"seed": seed, "replies": len(told), "names": len(two), "bytes": sum(entry[1] for entry in two.values()),
                          "tree": hashlib.sha256(work.canon(two)).hexdigest()[:16], **({"FAIL": {"files": differ[:5], "replies": replies[:5]}} if bad else {})}), flush=True)
    print(f"disk: seeds={args.seeds} failed={failed}")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
