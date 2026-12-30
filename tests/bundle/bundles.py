"""Bundles for tests (contract docs/contracts/U8-bundles.md parts A + B): contents, entries, manifests + archives made
without the program under test."""

from __future__ import annotations

import hashlib
import io
import json
import random
import tarfile
from typing import Any

PIECE = 4194304
Files = list[tuple[str, bytes]]
LETTERS = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789_"


def sha256(held: bytes) -> str:
    return hashlib.sha256(held).hexdigest()


def canonical(value: object) -> bytes:
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode()


def archive(files: Files) -> bytes:
    """Python's own ustar; it pads to 10,240, a bundle ends behind two empty blocks."""
    out = io.BytesIO()
    with tarfile.open(fileobj=out, mode="w", format=tarfile.USTAR_FORMAT) as made:
        for path, held in files:
            member = tarfile.TarInfo(path)
            member.size = len(held)
            made.addfile(member, io.BytesIO(held))
    end = sum(512 + -(-len(held) // 512) * 512 for _, held in files) + 1024
    made_ = out.getvalue()
    assert not any(made_[end - 1024:])
    return made_[:end]


def segment(rng: random.Random, most: int = 12) -> str:
    """Letters alone at both ends: no device's name has a `_` in it."""
    middle = "".join(rng.choice(LETTERS + ".-") for _ in range(rng.randrange(most)))
    return rng.choice(LETTERS) + "_" + middle + rng.choice(LETTERS)


def content(rng: random.Random, most: int = 12) -> Files:
    """Files beside a manifest: few names, so that ways are shared; no two of them differ in case alone."""
    names: dict[str, str] = {}

    def one() -> str:
        name = segment(rng)
        return names.setdefault(name.lower(), name)

    pool = [one() for _ in range(6)]
    folders, held = {""}, dict[str, bytes]()
    for _ in range(rng.randrange(most + 1)):
        way = [rng.choice(pool) + "~" for _ in range(rng.randrange(4))]
        path = "/".join([part.replace("~", ".d") for part in way] + [rng.choice(pool) + rng.choice([".lean", "", ".md"])])
        if len(path) <= 100:
            held[path] = rng.randbytes(rng.choice([0, 1, 511, 512, 513, rng.randrange(3000)]))
    folders = {path.rsplit("/", 1)[0] for path in held if "/" in path}
    return sorted(((path, text) for path, text in held.items() if path not in folders), key=lambda file: file[0].encode())


def text(rng: random.Random, most: int) -> str:
    return "".join(rng.choice("abc XYZ,.\"\\é≤𝔸\n\t\x01/") for _ in range(rng.randrange(1, most)))


def lean_name(rng: random.Random) -> str:
    return ".".join(rng.choice(["Fva", "claim", "x_1", "Édouard", "sum'"]) for _ in range(rng.randrange(1, 4)))


def entry(rng: random.Random, targets: int | None = None) -> dict[str, Any]:
    """An entry's own members as the wire has them."""
    ways = {(f"t.{rng.randrange(9)}", "sd1:" + rng.randbytes(32).hex(), lean_name(rng), lean_name(rng))
            for _ in range(targets or rng.randrange(1, 4))}
    own: dict[str, Any] = {
        "id": f"vf.case-{rng.randrange(1000)}", "revision": rng.randrange(1, 9), "title": text(rng, 40), "kind": "theorem",
        "claim": text(rng, 200), "subject": {"name": text(rng, 20)},
        "targets": [dict(zip(("spec_id", "statement_digest", "module", "declaration"), way, strict=True))
                    for way in sorted(ways, key=lambda way: [part.encode() for part in way])],
        "toolchain": "leanprover/lean4:v4.35.0", "licence_spdx": "Apache-2.0", "terms": text(rng, 90)}
    if rng.random() < 0.5:
        own["subject"]["artifact_sha256"] = rng.randbytes(32).hex()
    if rng.random() < 0.3:
        own["checker"] = {"spec_id": "vf.sorts", "declaration": lean_name(rng), "coverage": rng.choice(["full", "partial"])}
    return own


def export(held: bytes, axioms: list[str]) -> dict[str, Any]:
    pieces = [held[at:at + PIECE] for at in range(0, len(held), PIECE)]
    return {"axioms": sorted(axioms, key=str.encode), "bytes": len(held), "pieces": [sha256(one) for one in pieces],
            "sha256": sha256(held)}


def manifest(own: dict[str, Any], files: Files, exports: list[dict[str, Any]], places: list[int] | None = None,
             foreign: list[dict[str, str]] | None = None) -> dict[str, Any]:
    if places is None:
        places = [min(place, len(exports) - 1) for place in range(len(own["targets"]))]
    made: dict[str, Any] = {
        "format": "fvapi.bundle.v1", "entry": own, "profile": "sha256:" + "5" * 64, "exports": exports,
        "files": [{"path": path, "bytes": len(held), "sha256": sha256(held)} for path, held in files],
        "proofs": [{"axioms": exports[place]["axioms"], "export": place} for place in places]}
    if foreign:
        made["third_party"] = foreign
    return made


def bundle(made: dict[str, Any], files: Files) -> bytes:
    return archive([("manifest.json", canonical(made)), *files])


def some(rng: random.Random) -> tuple[dict[str, Any], Files, list[bytes]]:
    """A manifest, its files, its exports' texts."""
    own, files = entry(rng), content(rng)
    count = rng.randrange(1, len(own["targets"]) + 1)
    texts = [str(place).encode() + rng.randbytes(rng.choice([1, 999, 40000])) for place in range(count)]
    if rng.random() < 0.05:
        texts[0] = rng.randbytes(rng.choice([PIECE, PIECE + 1, 2 * PIECE + 77]))
    exports = [export(held, rng.sample(["propext", "Classical.choice", "Quot.sound"], rng.randrange(4))) for held in texts]
    foreign = [{"path": path, "licence_spdx": "GPL-2.0-or-later", "source": text(rng, 30)}
               for path, _ in files if rng.random() < 0.2]
    return manifest(own, files, exports, None, foreign), files, texts
