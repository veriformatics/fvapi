"""A synthetic entry and the exact bytes delivered by the two bundle routes."""
from __future__ import annotations

from dataclasses import dataclass
from typing import Any

from TestsU4.oracle import TERMS, target
from TestsU8.reference import write_archive
from TestsU10.common import COMPILED, J, canon, sha, verify

PIECE = 1 << 22
SPEC = "shape"
ENTRY = "echo"


def chunks(data: bytes) -> list[bytes]:
    return [data[i:i+PIECE] for i in range(0, len(data), PIECE)]


def manifest(export: bytes, entry: str = ENTRY, revision: int = 1, checker: str | None = "Synthetic.echo",
             coverage: str = "full") -> J:
    row: J = {"id": entry, "revision": revision, "title": entry, "kind": "checker" if checker else "theorem",
              "claim": "synthetic claim", "subject": {"name": entry, "artifact_sha256": sha(("artifact:" + entry).encode())},
              "targets": [target(SPEC, 1)], "toolchain": "lean-4.35.0", "licence_spdx": "Apache-2.0", "terms": TERMS}
    if checker:
        row["checker"] = {"spec_id": SPEC, "declaration": checker, "coverage": coverage}
    return {"format": "fvapi.bundle.v1", "entry": row, "files": [], "profile": "sha256:" + "1"*64,
            "proofs": [{"axioms": [], "export": 0}], "exports": [{"axioms": ["propext"], "bytes": len(export),
            "pieces": [sha(x) for x in chunks(export)], "sha256": sha(export)}]}


@dataclass(frozen=True)
class Bundle:
    doc: J
    archive: bytes
    ref: J
    export: bytes

    @classmethod
    def make(cls, doc: J, export: bytes) -> Bundle:
        text = canon(doc)
        archive = write_archive([("manifest.json", text)])
        digest = sha(archive)
        ref = {"sha256": digest, "packed_bytes": len(archive), "unpacked_bytes": len(text), "path": "/v1/bundles/" + digest}
        return cls(doc, archive, ref, export)

    def reply(self, data: bytes, output: Any, verdict: str = "accept", status: str = COMPILED, digest: str = "") -> J:
        entry = self.doc["entry"]
        return {"bundle": dict(self.ref), "entry": entry["id"], "revision": entry["revision"],
                "output": output, "verdict": verdict, "coverage": entry["checker"]["coverage"],
                "verification": verify(status, digest), "input_sha256": sha(data)}
