"""Probe subprocess client and synthetic fixture builders for TestsU8."""
from __future__ import annotations

import copy
import os
import subprocess
from collections.abc import Callable
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from TestsU8 import reference as ref

J = dict[str, Any]
ENV = dict(os.environ, LEAN_NUM_THREADS="2")


def check(cond: Any, msg: str) -> None:
    if not cond:
        raise AssertionError(msg)


def same(got: Any, want: Any, msg: str) -> None:
    if got != want or type(got) is not type(want):
        raise AssertionError(f"{msg}: got {got!r}, want {want!r}")


@dataclass(frozen=True)
class Env:
    probe: Path
    fvapi: Path
    home: Path
    probe_factory: Callable[[Path, Path], Any] | None = None

    def open_probe(self) -> Any:
        if self.probe_factory is not None:
            return self.probe_factory(self.probe, self.home)
        return Probe(self.probe, self.home)


@dataclass(frozen=True)
class Case:
    name: str
    clause: str
    why: str
    fn: Callable[[Env], None]
    server: bool = False


class Probe:
    """Persistent line-oriented client for fvapi-bundle-probe."""

    def __init__(self, exe: Path, home: Path):
        self.exe = exe
        self.home = home
        self._seq = 0
        self._proc: subprocess.Popen[bytes] | None = None

    def __enter__(self) -> Probe:
        return self

    def __exit__(self, *exc: Any) -> None:
        self.close()

    def _ensure(self) -> subprocess.Popen[bytes]:
        if self._proc is None or self._proc.poll() is not None:
            self._proc = subprocess.Popen(
                [str(self.exe)],
                stdin=subprocess.PIPE,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                env=ENV,
            )
        return self._proc

    def close(self) -> None:
        if self._proc is not None:
            try:
                if self._proc.stdin:
                    self._proc.stdin.close()
                self._proc.wait(timeout=5)
            except Exception:
                self._proc.kill()
                self._proc.wait(timeout=5)
            finally:
                if self._proc.stdout:
                    self._proc.stdout.close()
                if self._proc.stderr:
                    self._proc.stderr.close()
                self._proc = None

    def call(self, args: list[str]) -> Any:
        proc = self._ensure()
        assert proc.stdin is not None and proc.stdout is not None
        line = ref.canonical_json(args) + b"\n"
        proc.stdin.write(line)
        proc.stdin.flush()
        raw = proc.stdout.readline()
        if not raw:
            err = proc.stderr.read().decode("utf-8", "replace") if proc.stderr else ""
            rc = proc.wait(timeout=5)
            self._proc = None
            raise AssertionError(f"probe EOF (rc={rc}) on {args[0]!r}: {err[:300]}")
        check(raw.endswith(b"\n"), f"probe reply missing LF: {raw[:120]!r}")
        body = raw[:-1]
        try:
            return ref.decode_canonical(body)
        except ref.JsonError as exc:
            raise AssertionError(f"probe reply not canonical J4 ({exc.code}): {body[:200]!r}") from exc

    def write(self, data: bytes, prefix: str = "f") -> Path:
        self._seq += 1
        p = self.home / f"{prefix}-{self._seq}"
        p.write_bytes(data)
        return p

    def archive(self, data: bytes) -> J:
        p = self.write(data, "arch")
        try:
            res = self.call(["archive", str(p)])
            check(isinstance(res, dict), f"archive reply not object: {res!r}")
            return res
        finally:
            p.unlink(missing_ok=True)

    def pack(self, pairs: list[tuple[str, bytes]]) -> tuple[J, bytes]:
        self._seq += 1
        out = self.home / f"out-{self._seq}.tar"
        tmps: list[Path] = []
        cmd = ["pack", str(out)]
        try:
            for path, data in pairs:
                f = self.write(data, "in")
                tmps.append(f)
                cmd.extend([path, str(f)])
            res = self.call(cmd)
            check(isinstance(res, dict), f"pack reply not object: {res!r}")
            packed = out.read_bytes() if out.exists() else b""
            return res, packed
        finally:
            out.unlink(missing_ok=True)
            for f in tmps:
                f.unlink(missing_ok=True)

    def manifest(self, data: bytes) -> J:
        p = self.write(data, "man")
        try:
            res = self.call(["manifest", str(p)])
            check(isinstance(res, dict), f"manifest reply not object: {res!r}")
            return res
        finally:
            p.unlink(missing_ok=True)

    def bundle(self, data: bytes) -> J:
        p = self.write(data, "bun")
        try:
            res = self.call(["bundle", str(p)])
            check(isinstance(res, dict), f"bundle reply not object: {res!r}")
            return res
        finally:
            p.unlink(missing_ok=True)

    def piece(self, manifest_bytes: bytes, sha: str) -> int | None:
        p = self.write(manifest_bytes, "manp")
        try:
            res = self.call(["piece", str(p), sha])
            check(res is None or type(res) is int, f"piece reply type: {res!r}")
            return res
        finally:
            p.unlink(missing_ok=True)

    def obj(self, kind: str, size: int, sha: str, data: bytes) -> bool:
        p = self.write(data, "obj")
        try:
            res = self.call(["object", kind, str(size), sha, str(p)])
            check(type(res) is bool, f"object reply not bool: {res!r}")
            return res
        finally:
            p.unlink(missing_ok=True)

    def export(self, manifest_bytes: bytes, place: int, pieces: list[bytes]) -> bool:
        mf = self.write(manifest_bytes, "mane")
        pfs = [self.write(b, "pc") for b in pieces]
        try:
            res = self.call(["export", str(mf), str(place), *[str(x) for x in pfs]])
            check(type(res) is bool, f"export reply not bool: {res!r}")
            return res
        finally:
            mf.unlink(missing_ok=True)
            for x in pfs:
                x.unlink(missing_ok=True)

    def hit(self, archive_bytes: bytes, answer_bytes: bytes) -> bool:
        af = self.write(archive_bytes, "ha")
        rf = self.write(answer_bytes, "hr")
        try:
            res = self.call(["hit", str(af), str(rf)])
            check(type(res) is bool, f"hit reply not bool: {res!r}")
            return res
        finally:
            af.unlink(missing_ok=True)
            rf.unlink(missing_ok=True)

    def entry(self, archive_bytes: bytes, rev_bytes: bytes) -> bool:
        af = self.write(archive_bytes, "ea")
        rf = self.write(rev_bytes, "er")
        try:
            res = self.call(["entry", str(af), str(rf)])
            check(type(res) is bool, f"entry reply not bool: {res!r}")
            return res
        finally:
            af.unlink(missing_ok=True)
            rf.unlink(missing_ok=True)

    def unpack_file(self, archive_path: Path, dest: Path) -> J:
        res = self.call(["unpack", str(archive_path), str(dest)])
        check(isinstance(res, dict), f"unpack reply not object: {res!r}")
        return res


def assert_refused(res: J, msg: str) -> None:
    check("cause" in res and isinstance(res["cause"], str) and set(res) == {"cause"},
          f"{msg}: expected refusal {{cause:...}}, got {res!r}")


def assert_archive_ok(res: J, content: list[tuple[str, bytes]], msg: str) -> None:
    want = [[p, len(b), ref.sha256_hex(b)] for p, b in content]
    same(res, {"files": want}, msg)


# ---------------------------------------------------------------------------
# Header mutation helpers (A2/A3)
# ---------------------------------------------------------------------------

def recompute_checksum(hdr: bytearray) -> bytes:
    assert len(hdr) == 512
    hdr[148:156] = b"        "
    chk = sum(hdr)
    hdr[148:156] = f"{chk:06o}".encode("ascii") + b"\x00 "
    return bytes(hdr)


def signed_checksum(hdr: bytearray) -> bytes:
    assert len(hdr) == 512
    hdr[148:156] = b"        "
    chk = sum(b if b < 128 else b - 256 for b in hdr)
    hdr[148:156] = f"{chk & 0o777777:06o}".encode("ascii") + b"\x00 "
    return bytes(hdr)


# ---------------------------------------------------------------------------
# Valid manifest & bundle builders (B1, B2, D1-D3)
# ---------------------------------------------------------------------------

def h(seed: str) -> str:
    return ref.sha256_hex(seed.encode("utf-8"))


def make_target(
    spec_id: str = "spec.one",
    digest_seed: str = "stmt-1",
    module: str = "Demo.Proof",
    declaration: str = "Demo.Proof.main",
    tag: str = "sd1",
) -> J:
    return {
        "declaration": declaration,
        "module": module,
        "spec_id": spec_id,
        "statement_digest": f"{tag}:{h(digest_seed)}",
    }


def make_code() -> J:
    return {
        "apply_data_relocs": 4,
        "call_ctors": 3,
        "data_bytes": 128,
        "functions": [
            {"fingerprint": f"cf1:{h('fn0')}", "name": "calc", "things": "f0 t0 m0"},
            {"fingerprint": f"cf1:{h('fn1')}", "things": "f1 t0"},
        ],
        "imports": 2,
        "initialize": 5,
        "segments": "64 64",
        "start": 1,
    }


def make_checker(spec_id: str = "spec.one", coverage: str = "full") -> J:
    return {
        "coverage": coverage,
        "declaration": "Demo.check",
        "spec_id": spec_id,
    }


def make_manifest(
    *,
    entry_id: str = "demo.entry",
    revision: int = 1,
    extra_files: list[tuple[str, bytes]] | None = None,
    pieces_bytes: list[bytes] | None = None,
    full: bool = False,
) -> J:
    extra = extra_files or []
    files = [{"bytes": len(b), "path": p, "sha256": ref.sha256_hex(b)} for p, b in extra]
    if pieces_bytes is None:
        exp_data = b"export-0"
        exports = [{
            "axioms": ["propext"] if full else [],
            "bytes": len(exp_data),
            "pieces": [ref.sha256_hex(exp_data)],
            "sha256": ref.sha256_hex(exp_data),
        }]
    else:
        whole = b"".join(pieces_bytes)
        exports = [{
            "axioms": ["propext"] if full else [],
            "bytes": len(whole),
            "pieces": [ref.sha256_hex(p) for p in pieces_bytes],
            "sha256": ref.sha256_hex(whole),
        }]
    t0 = make_target()
    entry: J = {
        "claim": "Proves the demo theorem.",
        "id": entry_id,
        "kind": "checker" if full else "theorem",
        "licence_spdx": "Apache-2.0 WITH LLVM-exception",
        "revision": revision,
        "subject": {"name": "demo-subject"},
        "targets": [t0],
        "terms": "provisional: internal evaluation only",
        "title": "Demo Entry",
        "toolchain": "lean-4.35.0",
    }
    proofs: list[J] = [{"axioms": ["propext"] if full else [], "export": 0}]
    m: J = {
        "entry": entry,
        "exports": exports,
        "files": files,
        "format": "fvapi.bundle.v1",
        "profile": f"sha256:{h('profile-1')}",
        "proofs": proofs,
    }
    if full:
        entry["subject"]["artifact_sha256"] = h("artifact-1")
        entry["checker"] = make_checker()
        entry["code"] = make_code()
        if extra:
            m["third_party"] = [
                {
                    "licence_spdx": "GPL-2.0-or-later",
                    "path": extra[0][0],
                    "source": "https://example.org/src.tar.gz",
                }
            ]
    return m


def make_bundle(
    extra_files: list[tuple[str, bytes]] | None = None,
    *,
    entry_id: str = "demo.entry",
    revision: int = 1,
    pieces_bytes: list[bytes] | None = None,
    full: bool = False,
    mutate_manifest: Callable[[J], None] | None = None,
) -> tuple[bytes, J, list[tuple[str, bytes]]]:
    extra = sorted(extra_files or [], key=lambda kv: kv[0].encode("ascii"))
    manifest = make_manifest(
        entry_id=entry_id,
        revision=revision,
        extra_files=extra,
        pieces_bytes=pieces_bytes,
        full=full,
    )
    if mutate_manifest is not None:
        mutate_manifest(manifest)
    m_bytes = ref.canonical_json(manifest)
    content = [("manifest.json", m_bytes), *extra]
    archive = ref.write_archive(content)
    return archive, manifest, content


def make_bundle_ref(archive: bytes, content: list[tuple[str, bytes]]) -> J:
    digest = ref.sha256_hex(archive)
    return {
        "packed_bytes": len(archive),
        "path": "/v1/bundles/" + digest,
        "sha256": digest,
        "unpacked_bytes": sum(len(b) for _, b in content),
    }


def make_hit_answer(archive: bytes, manifest: J, content: list[tuple[str, bytes]]) -> J:
    e = manifest["entry"]
    return {
        "bundle": make_bundle_ref(archive, content),
        "entry": e["id"],
        "other_matches": {"count": 0, "items": []},
        "outcome": "hit",
        "revision": e["revision"],
    }


def make_entry_revision(archive: bytes, manifest: J, content: list[tuple[str, bytes]], admitted_ms: int = 123456) -> J:
    e = copy.deepcopy(manifest["entry"])
    e["admitted_ms"] = admitted_ms
    e["bundle"] = make_bundle_ref(archive, content)
    e["has_checker"] = "checker" in e
    return e
