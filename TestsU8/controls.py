"""Sensitivity controls (--controls): 20 wrong references, each caught by our suite."""
from __future__ import annotations

import copy
import os
import tempfile
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from TestsU8 import cases_a, cases_b, cases_d, generated, reference as ref
from TestsU8.probe import Env, J, same

# Wrong reference name -> (named case to catch it, optional generated case to also test)
CONTROLS: list[tuple[str, str, str]] = [
    ("a1-path-101", "a1.path-lengths", ""),
    ("a1-files-4097", "a1.files-4096-4097-archive", ""),
    ("a1-trailing-dot", "a1.slashes-segments", ""),
    ("a1-leading-dash", "a1.slashes-segments", ""),
    ("a1-device", "a1.windows-devices", ""),
    ("a1-no-case-fold", "a1.case-and-prefix", ""),
    ("a1-allow-prefix", "a1.case-and-prefix", ""),
    ("a1-locale-order", "a1.order-byte-vs-locale", ""),
    ("a1-manifest-anywhere", "a1.manifest-position", ""),
    ("a2-ignore-padding", "a2.framing-padding-ends", "gen.spoil-000"),
    ("a2-octal-spaces", "a2.octal-forgiven", ""),
    ("a2-one-zero-block", "a2.framing-padding-ends", "gen.spoil-000"),
    ("a2-pad-10240", "a2.framing-padding-ends", ""),
    ("a2-dev-ascii-zeros", "a2.types-and-fields", ""),
    ("b1-piece-round-down", "b1.piece-counts-lookup", ""),
    ("b1-noncanonical", "b1.noncanonical-ws-order", "gen.spoil-000"),
    ("b1-unused-export", "b1.ordering-rules", ""),
    ("b2-unpacked-no-manifest", "b2.bundle-checks", "gen.pack-000"),
    ("d1-allow-zero-size", "d1.object-bounds", ""),
    ("d1-export-concat-only", "d1.export-pieces-strict", ""),
    ("d2-unpack-4097", "d2.unpack-over-a1-bounds", ""),
    ("d3-ignore-terms", "d3.entry", ""),
    ("d3-ignore-code", "d3.entry-twelve-members", ""),
    ("d3-ignore-bundle-sha-hit", "d3.bundle-other-archive", ""),
    ("d3-ignore-bundle-sha-entry", "d3.bundle-other-archive", ""),
    ("d3-skip-wire-check", "d3.wire-invalid", ""),
]


def _seg_ok(seg: str, wrong: str) -> bool:
    if not seg or ref._SEG_RE.fullmatch(seg) is None:
        return False
    if seg[0] == "." or (seg[0] == "-" and wrong != "a1-leading-dash"):
        return False
    if seg[-1] == "." and wrong != "a1-trailing-dot":
        return False
    if wrong != "a1-device" and seg.split(".", 1)[0].lower() in ref.DEVICES:
        return False
    return True


def _path_ok(path: str, wrong: str) -> bool:
    try:
        raw = path.encode("ascii")
    except UnicodeEncodeError:
        return False
    cap = 101 if wrong == "a1-path-101" else ref.MAX_PATH
    if not (1 <= len(raw) <= cap):
        return False
    return all(_seg_ok(s, wrong) for s in path.split("/"))


@dataclass
class _ExactNode:
    is_file: bool
    children: dict[str, _ExactNode]


def _paths_compat(paths: list[str], wrong: str) -> bool:
    if wrong == "a1-no-case-fold":
        # Exact case only, no folding
        root: dict[str, _ExactNode] = {}
        for p in paths:
            cur = root
            segs = p.split("/")
            for i, seg in enumerate(segs):
                last = i == len(segs) - 1
                node = cur.get(seg)
                if node is None:
                    node = _ExactNode(last, {})
                    cur[seg] = node
                elif node.is_file or last:
                    return False
                cur = node.children
        return True
    if wrong == "a1-allow-prefix":
        # Disallow duplicate / case-folded identical full paths, but forget prefix check
        seen: set[str] = set()
        for p in paths:
            k = p.lower()
            if k in seen:
                return False
            seen.add(k)
        return True
    return ref.paths_compatible(paths)


def _proper(content: list[tuple[str, bytes]], wrong: str) -> bool:
    max_f = 4097 if wrong in ("a1-files-4097", "d2-unpack-4097") else ref.MAX_FILES
    if not (1 <= len(content) <= max_f):
        return False
    if wrong != "a1-manifest-anywhere" and content[0][0] != "manifest.json":
        return False
    paths = [p for p, _ in content]
    if not all(_path_ok(p, wrong) for p in paths):
        return False
    others = paths if wrong == "a1-manifest-anywhere" else paths[1:]
    if wrong == "a1-locale-order":
        keys = [(p.lower().encode("ascii"), p.encode("ascii")) for p in others]
    else:
        keys = [(p.encode("ascii"),) for p in others]
    for i in range(len(keys) - 1):
        if not (keys[i] < keys[i + 1]):
            return False
    if not _paths_compat(paths, wrong):
        return False
    if ref.archive_size(content) > ref.MAX_ARCHIVE:
        return False
    return True


def _read_archive_mut(raw: bytes, wrong: str) -> list[tuple[str, bytes]] | None:
    if wrong == "":
        return ref.read_archive(raw)
    total = len(raw)
    min_end = 512 if wrong == "a2-one-zero-block" else 1024
    if total < 512 + min_end or total > ref.MAX_ARCHIVE or total % 512 != 0:
        return None
    pos = 0
    content: list[tuple[str, bytes]] = []
    max_f = 4097 if wrong in ("a1-files-4097", "d2-unpack-4097") else ref.MAX_FILES
    while pos + min_end < total:
        hdr = raw[pos:pos + 512]
        if wrong == "a2-pad-10240" and hdr == b"\x00" * 512:
            # Accept trailing all-zero blocks up to 10,240 multiple
            if raw[pos:] == b"\x00" * (total - pos) and total - pos >= 1024 and total % 10240 == 0:
                break
            return None
        if len(content) >= max_f:
            return None
        name_field = hdr[0:100]
        nul = name_field.find(0)
        name_bytes = name_field if nul < 0 else name_field[:nul]
        try:
            name = name_bytes.decode("ascii")
        except UnicodeDecodeError:
            return None
        size_field = hdr[124:136]
        if wrong == "a2-octal-spaces":
            stripped = size_field.rstrip(b"\x00 ").lstrip(b" ")
            if not stripped or any(b < 0x30 or b > 0x37 for b in stripped):
                return None
            size = int(stripped.decode("ascii"), 8)
        else:
            if size_field[11] != 0 or any(b < 0x30 or b > 0x37 for b in size_field[:11]):
                return None
            size = int(size_field[:11].decode("ascii"), 8)
        pad_total = ref.padded_size(size)
        if pos + 512 + pad_total + min_end > total:
            return None
        # Header byte verification (strict unless relaxed by the specific plant)
        want_hdr = bytearray(ref.header_bytes(name.encode("ascii"), size))
        got_hdr = bytearray(hdr)
        if wrong == "a2-dev-ascii-zeros":
            if got_hdr[329:337] == b"0000000\x00":
                got_hdr[329:337] = b"\x00" * 8
            if got_hdr[337:345] == b"0000000\x00":
                got_hdr[337:345] = b"\x00" * 8
            # Verify checksum against actual hdr first, then compare normalized hdr
            chk_raw = bytearray(hdr)
            chk_raw[148:156] = b"        "
            if hdr[148:156] != f"{sum(chk_raw):06o}".encode() + b"\x00 ":
                return None
            got_hdr[148:156] = want_hdr[148:156]
        elif wrong == "a2-octal-spaces":
            # Re-verify checksum, forgive leading spaces in mode/uid/gid/size/mtime
            chk_raw = bytearray(hdr)
            chk_raw[148:156] = b"        "
            if hdr[148:156] != f"{sum(chk_raw):06o}".encode() + b"\x00 ":
                return None
            for s, e, val in [(100, 108, 0o644), (108, 116, 0), (116, 124, 0), (124, 136, size), (136, 148, 0)]:
                f = got_hdr[s:e]
                if f[-1] != 0:
                    return None
                st = f[:-1].lstrip(b" ")
                if not st or any(b < 0x30 or b > 0x37 for b in st) or int(st.decode(), 8) != val:
                    return None
                got_hdr[s:e] = want_hdr[s:e]
            got_hdr[148:156] = want_hdr[148:156]
        if got_hdr != want_hdr:
            return None
        data = raw[pos + 512:pos + 512 + size]
        if wrong != "a2-ignore-padding":
            if raw[pos + 512 + size:pos + 512 + pad_total] != b"\x00" * (pad_total - size):
                return None
        content.append((name, data))
        pos += 512 + pad_total

    rem = raw[pos:]
    if wrong == "a2-one-zero-block":
        if rem not in (b"\x00" * 512, b"\x00" * 1024):
            return None
    elif wrong == "a2-pad-10240":
        if not (rem == b"\x00" * len(rem) and (len(rem) == 1024 or (len(rem) >= 1024 and total % 10240 == 0))):
            return None
    else:
        if rem != b"\x00" * 1024:
            return None
    if not _proper(content, wrong):
        return None
    return content


def _read_manifest_mut(raw: bytes, wrong: str) -> J | None:
    if wrong == "":
        return ref.read_manifest(raw)
    if wrong == "b1-noncanonical":
        if len(raw) > ref.MAX_MANIFEST:
            return None
        try:
            m = ref.decode_json(raw)
        except ref.JsonError:
            return None
        if not isinstance(m, dict):
            return None
        return ref.read_manifest(ref.canonical_json(m))
    if wrong == "b1-piece-round-down":
        if len(raw) > ref.MAX_MANIFEST:
            return None
        try:
            m = ref.decode_canonical(raw)
        except ref.JsonError:
            return None
        if not isinstance(m, dict) or not isinstance(m.get("exports"), list):
            return None
        cp = copy.deepcopy(m)
        # Validate by temporarily adjusting bytes to match round-down count if round-down matches len(pieces)
        for x in cp["exports"]:
            if not isinstance(x, dict) or not ref.is_pos(x.get("bytes")) or not isinstance(x.get("pieces"), list):
                return None
            want_n = max(1, x["bytes"] // ref.PIECE_SIZE)
            if len(x["pieces"]) != want_n:
                return None
            x["bytes"] = want_n * ref.PIECE_SIZE
        return m if ref.read_manifest(ref.canonical_json(cp)) is not None else None
    if wrong == "b1-unused-export":
        if len(raw) > ref.MAX_MANIFEST:
            return None
        try:
            m = ref.decode_canonical(raw)
        except ref.JsonError:
            return None
        if not isinstance(m, dict) or not isinstance(m.get("exports"), list) or not isinstance(m.get("proofs"), list):
            return None
        used = {p.get("export") for p in m["proofs"] if isinstance(p, dict)}
        if all(i in used for i in range(len(m["exports"]))):
            return ref.read_manifest(raw)
        # Strip unused trailing exports and check rest
        cp = copy.deepcopy(m)
        max_k = max((k for k in used if type(k) is int), default=-1)
        if 0 <= max_k < len(cp["exports"]) - 1:
            cp["exports"] = cp["exports"][:max_k + 1]
            return m if ref.read_manifest(ref.canonical_json(cp)) is not None else None
        return None
    return ref.read_manifest(raw)


class ReferenceProbe:
    """In-process Probe double backed by reference.py (or one planted mutation)."""

    def __init__(self, _exe: Path, home: Path, wrong: str = ""):
        self.home = home
        self.wrong = wrong

    def __enter__(self) -> ReferenceProbe:
        return self

    def __exit__(self, *exc: Any) -> None:
        return None

    def archive(self, data: bytes) -> J:
        got = _read_archive_mut(data, self.wrong)
        if got is None:
            return {"cause": "header"}
        return {"files": [[p, len(b), ref.sha256_hex(b)] for p, b in got]}

    def pack(self, pairs: list[tuple[str, bytes]]) -> tuple[J, bytes]:
        if not _proper(pairs, self.wrong):
            return {"cause": "path"}, b""
        if any(len(p.encode("ascii")) > 100 for p, _ in pairs):
            # Truncate at 100 bytes if a1-path-101 plant accepted 101
            raw = ref.pack_raw([(p[:100], b) for p, b in pairs])
            return {"bytes": len(raw)}, raw
        raw = ref.pack_raw(pairs)
        return {"bytes": len(raw)}, raw

    def manifest(self, data: bytes) -> J:
        m = _read_manifest_mut(data, self.wrong)
        if m is None:
            return {"cause": "manifest"}
        return {"pieces": ref.export_pieces(m)}

    def bundle(self, data: bytes) -> J:
        content = _read_archive_mut(data, self.wrong)
        if content is None:
            return {"cause": "header"}
        m = _read_manifest_mut(content[0][1], self.wrong)
        if m is None:
            return {"cause": "manifest"}
        others = content[1:]
        listed = m["files"]
        if len(others) != len(listed):
            return {"cause": "files"}
        files_out = []
        unpacked = 0 if self.wrong == "b2-unpacked-no-manifest" else len(content[0][1])
        for (path, b), rec in zip(others, listed, strict=True):
            dig = ref.sha256_hex(b)
            if rec["path"] != path or rec["bytes"] != len(b) or rec["sha256"] != dig:
                return {"cause": "files"}
            files_out.append([path, len(b), dig])
            unpacked += len(b)
        return {"files": files_out, "pieces": ref.export_pieces(m), "unpacked_bytes": unpacked}

    def piece(self, manifest_bytes: bytes, sha: str) -> int | None:
        m = _read_manifest_mut(manifest_bytes, self.wrong)
        if m is None:
            return None
        return ref.lookup_piece_size(m, sha)

    def obj(self, kind: str, size: int, sha: str, data: bytes) -> bool:
        if self.wrong == "d1-allow-zero-size" and size == 0 and kind in ("archive", "piece"):
            return ref.is_sha256(sha) and len(data) == 0 and ref.sha256_hex(data) == sha
        return ref.check_object(kind, size, sha, data)

    def export(self, manifest_bytes: bytes, place: int, pieces: list[bytes]) -> bool:
        m = _read_manifest_mut(manifest_bytes, self.wrong)
        if m is None:
            return False
        if self.wrong == "d1-export-concat-only":
            if not (0 <= place < len(m["exports"])):
                return False
            exp = m["exports"][place]
            whole = b"".join(pieces)
            return len(whole) == exp["bytes"] and ref.sha256_hex(whole) == exp["sha256"]
        return ref.check_export(m, place, pieces)

    def hit(self, archive_bytes: bytes, answer_bytes: bytes) -> bool:
        if self.wrong == "d3-ignore-bundle-sha-hit":
            bun = ref.read_bundle(archive_bytes)
            if bun is None:
                return False
            try:
                resp = ref.decode_json(answer_bytes)
            except ref.JsonError:
                return False
            if isinstance(resp, dict) and isinstance(resp.get("bundle"), dict):
                cp = copy.deepcopy(resp)
                dig = ref.sha256_hex(archive_bytes)
                cp["bundle"]["sha256"] = dig
                cp["bundle"]["path"] = "/v1/bundles/" + dig
                return ref.check_hit(archive_bytes, ref.canonical_json(cp))
        if self.wrong == "d3-skip-wire-check":
            bun = ref.read_bundle(archive_bytes)
            if bun is None:
                return False
            try:
                resp = ref.decode_json(answer_bytes)
            except ref.JsonError:
                return False
            if isinstance(resp, dict) and isinstance(resp.get("bundle"), dict):
                e = bun.manifest["entry"]
                b = resp["bundle"]
                return (
                    resp.get("entry") == e["id"]
                    and resp.get("revision") == e["revision"]
                    and b.get("sha256") == ref.sha256_hex(archive_bytes)
                    and b.get("packed_bytes") == bun.packed_bytes
                    and b.get("unpacked_bytes") == bun.unpacked_bytes
                )
        return ref.check_hit(archive_bytes, answer_bytes)

    def entry(self, archive_bytes: bytes, rev_bytes: bytes) -> bool:
        if self.wrong == "d3-ignore-terms":
            bun = ref.read_bundle(archive_bytes)
            if bun is None:
                return False
            try:
                resp = ref.decode_json(rev_bytes)
            except ref.JsonError:
                return False
            if isinstance(resp, dict):
                cp = copy.deepcopy(resp)
                cp["terms"] = bun.manifest["entry"]["terms"]
                return ref.check_entry(archive_bytes, ref.canonical_json(cp))
        if self.wrong == "d3-ignore-code":
            bun = ref.read_bundle(archive_bytes)
            if bun is None:
                return False
            try:
                resp = ref.decode_json(rev_bytes)
            except ref.JsonError:
                return False
            if isinstance(resp, dict):
                cp = copy.deepcopy(resp)
                if "code" in bun.manifest["entry"]:
                    cp["code"] = bun.manifest["entry"]["code"]
                else:
                    cp.pop("code", None)
                return ref.check_entry(archive_bytes, ref.canonical_json(cp))
        if self.wrong == "d3-ignore-bundle-sha-entry":
            bun = ref.read_bundle(archive_bytes)
            if bun is None:
                return False
            try:
                resp = ref.decode_json(rev_bytes)
            except ref.JsonError:
                return False
            if isinstance(resp, dict) and isinstance(resp.get("bundle"), dict):
                cp = copy.deepcopy(resp)
                dig = ref.sha256_hex(archive_bytes)
                cp["bundle"]["sha256"] = dig
                cp["bundle"]["path"] = "/v1/bundles/" + dig
                return ref.check_entry(archive_bytes, ref.canonical_json(cp))
        if self.wrong == "d3-skip-wire-check":
            bun = ref.read_bundle(archive_bytes)
            if bun is None:
                return False
            try:
                resp = ref.decode_json(rev_bytes)
            except ref.JsonError:
                return False
            if isinstance(resp, dict) and isinstance(resp.get("bundle"), dict):
                cp = copy.deepcopy(resp)
                cp["has_checker"] = "checker" in cp
                cp["admitted_ms"] = 0
                cp.pop("required_features", None)
                if isinstance(cp["bundle"].get("sha256"), str):
                    cp["bundle"]["path"] = "/v1/bundles/" + cp["bundle"]["sha256"]
                return ref.check_entry(archive_bytes, ref.canonical_json(cp))
        return ref.check_entry(archive_bytes, rev_bytes)

    def unpack_file(self, archive_path: Path, dest: Path) -> J:
        content = _read_archive_mut(archive_path.read_bytes(), self.wrong)
        if content is None:
            return {"cause": "header"}
        if dest.exists() or dest.is_symlink() or not dest.parent.is_dir() or not os.access(dest.parent, os.W_OK):
            return {"why": "refused"}
        if self.wrong == "d2-unpack-4097":
            dest.mkdir(mode=0o700)
            for path, data in content:
                fp = dest / path
                fp.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
                fd = os.open(fp, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600)
                try:
                    os.write(fd, data)
                finally:
                    os.close(fd)
            return {"done": True}
        plan = ref.plan_result(content)
        dest.mkdir(mode=0o700)
        for d in plan.dirs:
            (dest / d).mkdir(mode=0o700)
        for path, data in plan.files.items():
            fp = dest / path
            fd = os.open(fp, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600)
            try:
                os.write(fd, data)
            finally:
                os.close(fd)
        return {"done": True}


def _run_case_with(case_map: dict[str, Any], name: str, wrong: str) -> None:
    case = case_map[name]
    with tempfile.TemporaryDirectory(prefix="u8-ctrl-") as td:
        env = Env(
            probe=Path("unused"),
            fvapi=Path("unused"),
            home=Path(td),
            probe_factory=lambda exe, home: ReferenceProbe(exe, home, wrong),
        )
        case.fn(env)


def verify(seed: int = 8081) -> int:
    case_map = {c.name: c for c in (*cases_a.cases(), *cases_b.cases(), *cases_d.cases(), *generated.cases(seed, 1))}
    # Positive check: every tested case passes on the true reference
    tested = sorted({c for _, n, g in CONTROLS for c in (n, g) if c})
    for cname in tested:
        _run_case_with(case_map, cname, "")
    # Negative check: every wrong reference is caught
    for wrong, named_case, gen_case in CONTROLS:
        caught_by: list[str] = []
        for cname in (named_case, gen_case):
            if not cname:
                continue
            try:
                _run_case_with(case_map, cname, wrong)
            except AssertionError:
                caught_by.append(cname)
        if not caught_by:
            raise AssertionError(f"undetected wrong reference: {wrong}")
        print(f"control caught {wrong}: {', '.join(caught_by)}", flush=True)
    same(len(CONTROLS), 26, "control count")
    return len(CONTROLS)
