"""Loopback HTTP/HTTPS/IPv6 test service + U8 bundle/manifest/export builder (stdlib only)."""
from __future__ import annotations

import hashlib
import http.server
import socket
import ssl
import subprocess
import tempfile
import threading
import time
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Callable
from urllib.parse import urlsplit

J = dict[str, Any]

PIECE_SIZE = 4_194_304
MAX_ARCHIVE = 16_777_216
MAX_MANIFEST = 4_194_304

_J4_ESCAPES = {
    0x08: "\\b",
    0x09: "\\t",
    0x0A: "\\n",
    0x0C: "\\f",
    0x0D: "\\r",
    0x22: '\\"',
    0x5C: "\\\\",
}


def sha256_hex(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _escape_j4(s: str) -> bytes:
    if s.isascii() and s.isprintable() and '"' not in s and "\\" not in s:
        return b'"' + s.encode("ascii") + b'"'
    out = ['"']
    for ch in s:
        code = ord(ch)
        esc = _J4_ESCAPES.get(code)
        if esc is not None:
            out.append(esc)
        elif code < 0x20 or code == 0x7F:
            out.append(f"\\u{code:04x}")
        else:
            out.append(ch)
    out.append('"')
    return "".join(out).encode("utf-8")


def canonical_json(value: Any) -> bytes:
    """U3 J4 canonical print."""
    if value is None:
        return b"null"
    if type(value) is bool:
        return b"true" if value else b"false"
    if type(value) is int:
        return str(value).encode("ascii")
    if isinstance(value, str):
        return _escape_j4(value)
    if isinstance(value, list):
        return b"[" + b",".join(canonical_json(x) for x in value) + b"]"
    if isinstance(value, dict):
        keys = sorted(value.keys(), key=lambda k: k.encode("utf-8"))
        return b"{" + b",".join(_escape_j4(k) + b":" + canonical_json(value[k]) for k in keys) + b"}"
    raise TypeError(f"unsupported JSON value: {type(value).__name__}")


# ---------------------------------------------------------------------------
# U8 A1/A2/B1/B2 deterministic archive + manifest + export builder
# ---------------------------------------------------------------------------

def ustar_header(name: bytes, size: int) -> bytes:
    """Exact U8 A2 512-byte ustar header."""
    if len(name) > 100 or size < 0 or size >= (1 << 33):
        raise ValueError("ustar header argument out of range")
    prefix = (
        name.ljust(100, b"\x00")
        + b"0000644\x00"
        + b"0000000\x00"
        + b"0000000\x00"
        + f"{size:011o}".encode("ascii") + b"\x00"
        + b"00000000000\x00"
    )
    suffix = b"0" + b"\x00" * 100 + b"ustar\x0000" + b"\x00" * 247
    blank = prefix + b"        " + suffix
    chk = sum(blank)
    return prefix + f"{chk:06o}".encode("ascii") + b"\x00 " + suffix


def pack_ustar(content: list[tuple[str, bytes]]) -> bytes:
    parts: list[bytes] = []
    for path, data in content:
        parts.append(ustar_header(path.encode("utf-8"), len(data)))
        parts.append(data)
        rem = len(data) % 512
        if rem:
            parts.append(b"\x00" * (512 - rem))
    parts.append(b"\x00" * 1024)
    return b"".join(parts)


def split_export(data: bytes) -> tuple[str, int, list[tuple[str, bytes]]]:
    """Cut export bytes into U8 4,194,304-byte pieces."""
    if not data:
        raise ValueError("export bytes must be nonempty")
    pieces: list[tuple[str, bytes]] = []
    for off in range(0, len(data), PIECE_SIZE):
        chunk = data[off:off + PIECE_SIZE]
        pieces.append((sha256_hex(chunk), chunk))
    return sha256_hex(data), len(data), pieces


def _target_sort_key(t: J) -> tuple[bytes, bytes, bytes, bytes]:
    return (
        t["spec_id"].encode("utf-8"),
        t["statement_digest"].encode("utf-8"),
        t["module"].encode("utf-8"),
        t["declaration"].encode("utf-8"),
    )


@dataclass
class BundleFixture:
    manifest: J
    manifest_bytes: bytes
    files: list[tuple[str, bytes]]
    archive_bytes: bytes
    archive_sha256: str
    packed_bytes: int
    unpacked_bytes: int
    exports: list[bytes]
    pieces: dict[str, bytes]

    def bundle_ref(self) -> J:
        return {
            "packed_bytes": self.packed_bytes,
            "path": f"/v1/bundles/{self.archive_sha256}",
            "sha256": self.archive_sha256,
            "unpacked_bytes": self.unpacked_bytes,
        }

    def hit_body(self, other_matches: J | None = None, extra: J | None = None) -> J:
        entry = self.manifest["entry"]
        out: J = {
            "bundle": self.bundle_ref(),
            "entry": entry["id"],
            "other_matches": other_matches if other_matches is not None else {"count": 0, "items": []},
            "outcome": "hit",
            "revision": entry["revision"],
        }
        if extra:
            out.update(extra)
        return out

    def entry_body(self, admitted_ms: int = 1700000000000, extra: J | None = None) -> J:
        entry = dict(self.manifest["entry"])
        entry["has_checker"] = "checker" in entry
        entry["bundle"] = self.bundle_ref()
        entry["admitted_ms"] = admitted_ms
        if extra:
            entry.update(extra)
        return entry

    def materialize_dir(self, dst: Path) -> Path:
        """Write manifest.json and all bundle files into dst."""
        dst.mkdir(parents=True, exist_ok=True)
        (dst / "manifest.json").write_bytes(self.manifest_bytes)
        for rel, data in self.files:
            p = dst / rel
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_bytes(data)
        return dst


def make_bundle(
    *,
    entry_id: str = "demo.entry",
    revision: int = 1,
    title: str = "Demo theorem",
    kind: str = "theorem",
    claim: str = "Demo claim text",
    subject_name: str = "demo",
    subject_sha256: str | None = None,
    targets: list[J] | None = None,
    toolchain: str = "leanprover/lean4:v4.35.0",
    licence_spdx: str = "Apache-2.0",
    terms: str = "provisional: internal evaluation only",
    profile_id: str = "sha256:" + "1" * 64,
    extra_files: list[tuple[str, bytes]] | None = None,
    exports_spec: list[tuple[bytes, list[str]]] | None = None,
    proofs_spec: list[tuple[list[str], int]] | None = None,
    checker: J | None = None,
    code: J | None = None,
    third_party: list[J] | None = None,
    statement_digest: str = "sd1:" + "a" * 64,
    target_decl: str = "Demo.thm",
    target_module: str = "Demo",
    target_spec: str = "demo.spec",
    export_bytes: bytes = b'{"meta":{"format":{"version":"3.1.0"}}}\n{"thm":{"name":"Demo.thm"}}\n',
    export_axioms: list[str] | None = None,
    proof_axioms: list[str] | None = None,
) -> BundleFixture:
    """Build a valid U8 bundle fixture from contract fields."""
    if targets is None:
        targets = [{
            "declaration": target_decl,
            "module": target_module,
            "spec_id": target_spec,
            "statement_digest": statement_digest,
        }]
    if exports_spec is None:
        ax = sorted(
            export_axioms if export_axioms is not None else ["Classical.choice", "Quot.sound", "propext"],
            key=lambda s: s.encode("utf-8"),
        )
        exports_spec = [(export_bytes, ax)]
    if proofs_spec is None:
        pax = sorted(
            proof_axioms if proof_axioms is not None else ["propext"],
            key=lambda s: s.encode("utf-8"),
        )
        proofs_spec = [(pax, 0) for _ in targets]

    # Sort targets + matching proofs in strict UTF-8 tuple order (U8 B1)
    paired = sorted(zip(targets, proofs_spec, strict=True), key=lambda tp: _target_sort_key(tp[0]))
    sorted_targets = [t for t, _ in paired]
    sorted_proofs_raw = [p for _, p in paired]

    # Re-index exports in first-use order
    remap: dict[int, int] = {}
    ordered_exports_spec: list[tuple[bytes, list[str]]] = []
    proofs_json: list[J] = []
    for pax, old_k in sorted_proofs_raw:
        if old_k not in remap:
            remap[old_k] = len(ordered_exports_spec)
            ordered_exports_spec.append(exports_spec[old_k])
        proofs_json.append({
            "axioms": sorted(pax, key=lambda s: s.encode("utf-8")),
            "export": remap[old_k],
        })

    exports_json: list[J] = []
    export_datas: list[bytes] = []
    pieces_map: dict[str, bytes] = {}
    for data, ax in ordered_exports_spec:
        ex_sha, ex_len, pcs = split_export(data)
        export_datas.append(data)
        for psha, pbytes in pcs:
            pieces_map[psha] = pbytes
        exports_json.append({
            "axioms": sorted(ax, key=lambda s: s.encode("utf-8")),
            "bytes": ex_len,
            "pieces": [psha for psha, _ in pcs],
            "sha256": ex_sha,
        })

    files_in = list(extra_files) if extra_files is not None else [
        ("Demo.lean", b"theorem Demo.thm : True := True.intro\n"),
    ]
    files_sorted = sorted(files_in, key=lambda pf: pf[0].encode("ascii"))
    files_json = [
        {"bytes": len(data), "path": path, "sha256": sha256_hex(data)}
        for path, data in files_sorted
    ]

    subject: J = {"name": subject_name}
    if subject_sha256 is not None:
        subject["artifact_sha256"] = subject_sha256

    entry_json: J = {
        "claim": claim,
        "id": entry_id,
        "kind": kind,
        "licence_spdx": licence_spdx,
        "revision": revision,
        "subject": subject,
        "targets": sorted_targets,
        "terms": terms,
        "title": title,
        "toolchain": toolchain,
    }
    if checker is not None:
        entry_json["checker"] = checker
    if code is not None:
        entry_json["code"] = code

    manifest: J = {
        "entry": entry_json,
        "exports": exports_json,
        "files": files_json,
        "format": "fvapi.bundle.v1",
        "profile": profile_id,
        "proofs": proofs_json,
    }
    if third_party is not None:
        manifest["third_party"] = third_party

    manifest_bytes = canonical_json(manifest)
    content = [("manifest.json", manifest_bytes), *files_sorted]
    archive_bytes = pack_ustar(content)
    unpacked = sum(len(d) for _, d in content)
    return BundleFixture(
        manifest=manifest,
        manifest_bytes=manifest_bytes,
        files=files_sorted,
        archive_bytes=archive_bytes,
        archive_sha256=sha256_hex(archive_bytes),
        packed_bytes=len(archive_bytes),
        unpacked_bytes=unpacked,
        exports=export_datas,
        pieces=pieces_map,
    )


def miss_body(
    keys: list[tuple[str, str, list[J]]],
    row_id: str = "row-001",
    row_state: str = "queued",
    detail: str = "no matching entry",
) -> J:
    km: list[J] = []
    for kname, kval, matched in keys:
        km.append({
            "key": kname,
            "matched": matched,
            "matched_count": len(matched),
            "value": kval,
        })
    return {
        "detail": detail,
        "error": "miss",
        "keys": km,
        "row": {"id": row_id, "state": row_state},
    }


# ---------------------------------------------------------------------------
# OpenSSL CA + server certificates (made once per run)
# ---------------------------------------------------------------------------

@dataclass
class CertBundle:
    root: Path
    ca_cert: Path
    srv_127_cert: Path
    srv_127_key: Path
    srv_v6_cert: Path
    srv_v6_key: Path
    srv_wrong_cert: Path
    srv_wrong_key: Path
    unknown_ca_cert: Path
    srv_unknown_cert: Path
    srv_unknown_key: Path


def _openssl(args: list[str], cwd: Path) -> None:
    res = subprocess.run(
        ["openssl", *args],
        cwd=str(cwd),
        capture_output=True,
        text=True,
        check=False,
    )
    if res.returncode != 0:
        raise RuntimeError(f"openssl {' '.join(args)} failed: {res.stderr}")


def _make_ca_and_leaf(
    root: Path,
    ca_prefix: str,
    cn: str,
    leaves: list[tuple[str, str, str]],
) -> tuple[Path, list[tuple[Path, Path]]]:
    ca_key = root / f"{ca_prefix}_key.pem"
    ca_cert = root / f"{ca_prefix}.pem"
    ca_cfg = root / f"{ca_prefix}.cnf"
    ca_cfg.write_text(
        "[req]\ndistinguished_name=dn\nx509_extensions=v3_ca\nprompt=no\n"
        f"[dn]\nCN={cn}\n"
        "[v3_ca]\nbasicConstraints=critical,CA:TRUE\n"
        "keyUsage=critical,keyCertSign,cRLSign\nsubjectKeyIdentifier=hash\n",
        encoding="utf-8",
    )
    _openssl(
        ["req", "-x509", "-newkey", "rsa:2048", "-nodes", "-days", "2",
         "-keyout", str(ca_key), "-out", str(ca_cert), "-config", str(ca_cfg)],
        root,
    )
    out: list[tuple[Path, Path]] = []
    for name, leaf_cn, san in leaves:
        l_key = root / f"{name}_key.pem"
        l_csr = root / f"{name}.csr"
        l_cert = root / f"{name}.pem"
        l_ext = root / f"{name}.ext"
        l_ext.write_text(
            "basicConstraints=CA:FALSE\n"
            "keyUsage=digitalSignature,keyEncipherment\n"
            "extendedKeyUsage=serverAuth\n"
            f"subjectAltName={san}\n",
            encoding="utf-8",
        )
        _openssl(
            ["req", "-newkey", "rsa:2048", "-nodes",
             "-keyout", str(l_key), "-out", str(l_csr), "-subj", f"/CN={leaf_cn}"],
            root,
        )
        _openssl(
            ["x509", "-req", "-in", str(l_csr), "-CA", str(ca_cert), "-CAkey", str(ca_key),
             "-CAcreateserial", "-out", str(l_cert), "-days", "2", "-extfile", str(l_ext)],
            root,
        )
        out.append((l_cert, l_key))
    return ca_cert, out


def make_certs(root: Path | None = None) -> CertBundle:
    if root is None:
        root = Path(tempfile.mkdtemp(prefix="u9-certs-"))
    root.mkdir(parents=True, exist_ok=True)
    ca_cert, leaves = _make_ca_and_leaf(
        root,
        "ca",
        "fvapi-test-ca",
        [
            ("srv127", "127.0.0.1", "IP:127.0.0.1,DNS:localhost"),
            ("srvv6", "::1", "IP:::1,IP:127.0.0.1,DNS:localhost"),
            ("srvwrong", "wrong.invalid", "DNS:wrong.invalid"),
        ],
    )
    unk_ca, unk_leaves = _make_ca_and_leaf(
        root,
        "unk_ca",
        "fvapi-unknown-ca",
        [("srvunk", "127.0.0.1", "IP:127.0.0.1,DNS:localhost")],
    )
    return CertBundle(
        root=root,
        ca_cert=ca_cert,
        srv_127_cert=leaves[0][0],
        srv_127_key=leaves[0][1],
        srv_v6_cert=leaves[1][0],
        srv_v6_key=leaves[1][1],
        srv_wrong_cert=leaves[2][0],
        srv_wrong_key=leaves[2][1],
        unknown_ca_cert=unk_ca,
        srv_unknown_cert=unk_leaves[0][0],
        srv_unknown_key=unk_leaves[0][1],
    )


# ---------------------------------------------------------------------------
# Scriptable loopback HTTP / HTTPS server
# ---------------------------------------------------------------------------

@dataclass
class RecordedRequest:
    method: str
    raw_target: str
    path: str
    query: str
    headers: dict[str, list[str]]
    body: bytes
    index: int
    timestamp: float

    def header(self, name: str) -> str | None:
        vals = self.headers.get(name.lower())
        return vals[0] if vals else None


@dataclass
class Resp:
    status: int = 200
    body: bytes = b"{}"
    content_type: str = "application/json"
    headers: dict[str, str] = field(default_factory=dict)
    delay: float = 0.0


@dataclass
class JsonResp:
    status: int
    value: Any
    headers: dict[str, str] = field(default_factory=dict)
    delay: float = 0.0


@dataclass
class RedirectResp:
    status: int
    location: str
    body: bytes = b"redirect"


@dataclass
class ChunkedResp:
    status: int
    chunks: list[bytes]
    content_type: str = "application/json"
    headers: dict[str, str] = field(default_factory=dict)
    chunk_delay: float = 0.0
    terminate: bool = True


@dataclass
class CutShortResp:
    status: int
    declared_len: int
    sent_bytes: bytes
    content_type: str = "application/octet-stream"


@dataclass
class RawResp:
    data: bytes
    delay: float = 0.0


@dataclass
class SilentDropResp:
    delay: float = 0.0


@dataclass
class SlowResp:
    status: int
    body: bytes
    content_type: str = "application/json"
    first_delay: float = 0.0
    chunk_size: int = 1
    chunk_delay: float = 0.5


Action = Resp | JsonResp | RedirectResp | ChunkedResp | CutShortResp | RawResp | SilentDropResp | SlowResp
Handler = Callable[[RecordedRequest, int], Action]


class Sequence:
    """Return successive actions per invocation; last action repeats."""

    def __init__(self, actions: list[Action]):
        assert actions
        self.actions = actions

    def __call__(self, _req: RecordedRequest, idx: int) -> Action:
        return self.actions[min(idx, len(self.actions) - 1)]


class _IPv6ThreadingHTTPServer(http.server.ThreadingHTTPServer):
    address_family = socket.AF_INET6
    allow_reuse_address = True
    daemon_threads = True

    def handle_error(self, request: Any, client_address: Any) -> None:
        return None


class _IPv4ThreadingHTTPServer(http.server.ThreadingHTTPServer):
    address_family = socket.AF_INET
    allow_reuse_address = True
    daemon_threads = True

    def handle_error(self, request: Any, client_address: Any) -> None:
        return None


class MockService:
    """Scriptable HTTP/HTTPS loopback server recording all requests."""

    def __init__(
        self,
        *,
        host: str = "127.0.0.1",
        tls_cert: Path | None = None,
        tls_key: Path | None = None,
        tls_max_version: ssl.TLSVersion | None = None,
        expected_key: str | None = None,
        bundles: list[BundleFixture] | None = None,
        lookup_handler: Handler | None = None,
        route_handlers: dict[tuple[str, str], Handler] | None = None,
        any_handler: Handler | None = None,
    ):
        self.host = host
        self.tls_cert = tls_cert
        self.tls_key = tls_key
        self.tls_max_version = tls_max_version
        self.expected_key = expected_key
        self.bundles_by_sha: dict[str, BundleFixture] = {}
        self.entries_by_id: dict[str, dict[int, BundleFixture]] = {}
        self.lookup_handler = lookup_handler
        self.route_handlers: dict[tuple[str, str], Handler] = dict(route_handlers or {})
        self.any_handler = any_handler
        self._lock = threading.Lock()
        self.requests: list[RecordedRequest] = []
        self._per_key_count: dict[tuple[str, str], int] = {}
        self._httpd: http.server.ThreadingHTTPServer | None = None
        self._thread: threading.Thread | None = None
        self.port: int = 0
        for b in bundles or []:
            self.add_bundle(b)

    def add_bundle(self, b: BundleFixture) -> None:
        self.bundles_by_sha[b.archive_sha256] = b
        eid = b.manifest["entry"]["id"]
        rev = b.manifest["entry"]["revision"]
        self.entries_by_id.setdefault(eid, {})[rev] = b

    @property
    def scheme(self) -> str:
        return "https" if self.tls_cert is not None else "http"

    @property
    def url(self) -> str:
        host_part = f"[{self.host}]" if ":" in self.host else self.host
        return f"{self.scheme}://{host_part}:{self.port}"

    def snapshot_requests(self) -> list[RecordedRequest]:
        with self._lock:
            return list(self.requests)

    def count_path(self, path: str, method: str | None = None) -> int:
        with self._lock:
            return sum(
                1 for r in self.requests
                if r.path == path and (method is None or r.method == method)
            )

    def clear_requests(self) -> None:
        with self._lock:
            self.requests.clear()
            self._per_key_count.clear()

    def _default_dispatch(self, req: RecordedRequest) -> Action:
        if self.expected_key is not None:
            auth = req.header("authorization")
            if auth != f"Bearer {self.expected_key}":
                return JsonResp(401, {"detail": "unauthorized", "error": "unauthorized"})

        # GET /v1/bundles/{sha}
        parts = req.path.split("/")
        if req.method == "GET" and len(parts) == 4 and parts[1] == "v1" and parts[2] == "bundles":
            bsha = parts[3]
            b = self.bundles_by_sha.get(bsha)
            if b is None:
                return JsonResp(404, {"detail": "unknown bundle", "error": "unknown_bundle"})
            return Resp(200, b.archive_bytes, content_type="application/octet-stream")

        # GET /v1/bundles/{sha}/pieces/{psha}
        if (
            req.method == "GET"
            and len(parts) == 6
            and parts[1] == "v1"
            and parts[2] == "bundles"
            and parts[4] == "pieces"
        ):
            bsha, psha = parts[3], parts[5]
            b = self.bundles_by_sha.get(bsha)
            if b is None or psha not in b.pieces:
                return JsonResp(404, {"detail": "unknown piece", "error": "unknown_bundle"})
            return Resp(200, b.pieces[psha], content_type="application/octet-stream")

        # GET /v1/entries/{id}[?revision=N]
        if req.method == "GET" and len(parts) == 4 and parts[1] == "v1" and parts[2] == "entries":
            eid = parts[3]
            revs = self.entries_by_id.get(eid)
            if not revs:
                return JsonResp(404, {"detail": "unknown entry", "error": "unknown_entry"})
            if req.query:
                qparts = dict(kv.split("=", 1) for kv in req.query.split("&") if "=" in kv)
                if "revision" in qparts and qparts["revision"].isdigit():
                    b = revs.get(int(qparts["revision"]))
                    if b is None:
                        return JsonResp(404, {"detail": "unknown revision", "error": "unknown_entry"})
                    return JsonResp(200, b.entry_body())
                return JsonResp(400, {"detail": "bad query", "error": "malformed"})
            newest = revs[max(revs.keys())]
            return JsonResp(200, newest.entry_body())

        # POST /v1/lookup
        if req.method == "POST" and req.path == "/v1/lookup":
            if self.lookup_handler is not None:
                with self._lock:
                    idx = self._per_key_count.get(("POST", "/v1/lookup"), 0) - 1
                return self.lookup_handler(req, max(0, idx))
            if self.bundles_by_sha:
                first = next(iter(self.bundles_by_sha.values()))
                return JsonResp(200, first.hit_body())
            return JsonResp(404, miss_body([("spec_id", "none", [])]))

        return JsonResp(404, {"detail": "unknown route", "error": "unknown_route"})

    def _resolve(self, req: RecordedRequest, route_idx: int) -> Action:
        if self.any_handler is not None:
            return self.any_handler(req, req.index)
        handler = self.route_handlers.get((req.method, req.path))
        if handler is not None:
            return handler(req, route_idx)
        return self._default_dispatch(req)

    def start(self) -> MockService:
        service = self

        class _Handler(http.server.BaseHTTPRequestHandler):
            protocol_version = "HTTP/1.1"

            def log_message(self, format: str, *args: Any) -> None:
                return None

            def _handle_any(self) -> None:
                clen_raw = self.headers.get("Content-Length")
                body = b""
                if clen_raw is not None and clen_raw.isdigit():
                    rem = int(clen_raw)
                    chunks: list[bytes] = []
                    while rem > 0:
                        data = self.rfile.read(min(rem, 65536))
                        if not data:
                            break
                        chunks.append(data)
                        rem -= len(data)
                    body = b"".join(chunks)

                split = urlsplit(self.path)
                hdrs: dict[str, list[str]] = {}
                for k, v in self.headers.items():
                    hdrs.setdefault(k.lower(), []).append(v)

                with service._lock:
                    idx = len(service.requests)
                    key = (self.command, split.path)
                    ridx = service._per_key_count.get(key, 0)
                    service._per_key_count[key] = ridx + 1
                    rec = RecordedRequest(
                        method=self.command,
                        raw_target=self.path,
                        path=split.path,
                        query=split.query,
                        headers=hdrs,
                        body=body,
                        index=idx,
                        timestamp=time.monotonic(),
                    )
                    service.requests.append(rec)

                action = service._resolve(rec, ridx)
                self._send_action(action)

            def _send_action(self, action: Action) -> None:
                try:
                    if isinstance(action, SilentDropResp):
                        if action.delay > 0:
                            time.sleep(action.delay)
                        self.close_connection = True
                        return
                    if isinstance(action, RawResp):
                        if action.delay > 0:
                            time.sleep(action.delay)
                        self.wfile.write(action.data)
                        self.wfile.flush()
                        self.close_connection = True
                        return
                    if isinstance(action, RedirectResp):
                        self.send_response(action.status)
                        self.send_header("Location", action.location)
                        self.send_header("Content-Length", str(len(action.body)))
                        self.send_header("Connection", "close")
                        self.end_headers()
                        self.wfile.write(action.body)
                        self.wfile.flush()
                        self.close_connection = True
                        return
                    if isinstance(action, CutShortResp):
                        self.send_response(action.status)
                        self.send_header("Content-Type", action.content_type)
                        self.send_header("Content-Length", str(action.declared_len))
                        self.send_header("Connection", "close")
                        self.end_headers()
                        self.wfile.write(action.sent_bytes)
                        self.wfile.flush()
                        self.close_connection = True
                        return
                    if isinstance(action, ChunkedResp):
                        self.send_response(action.status)
                        self.send_header("Content-Type", action.content_type)
                        self.send_header("Transfer-Encoding", "chunked")
                        for k, v in action.headers.items():
                            self.send_header(k, v)
                        self.send_header("Connection", "close")
                        self.end_headers()
                        for ch in action.chunks:
                            if action.chunk_delay > 0:
                                time.sleep(action.chunk_delay)
                            if ch:
                                self.wfile.write(f"{len(ch):x}\r\n".encode("ascii") + ch + b"\r\n")
                                self.wfile.flush()
                        if action.terminate:
                            self.wfile.write(b"0\r\n\r\n")
                            self.wfile.flush()
                        self.close_connection = True
                        return
                    if isinstance(action, SlowResp):
                        if action.first_delay > 0:
                            time.sleep(action.first_delay)
                        self.send_response(action.status)
                        self.send_header("Content-Type", action.content_type)
                        self.send_header("Content-Length", str(len(action.body)))
                        self.send_header("Connection", "close")
                        self.end_headers()
                        for off in range(0, len(action.body), action.chunk_size):
                            self.wfile.write(action.body[off:off + action.chunk_size])
                            self.wfile.flush()
                            if action.chunk_delay > 0:
                                time.sleep(action.chunk_delay)
                        self.close_connection = True
                        return
                    if isinstance(action, JsonResp):
                        if action.delay > 0:
                            time.sleep(action.delay)
                        payload = canonical_json(action.value)
                        self.send_response(action.status)
                        self.send_header("Content-Type", "application/json")
                        self.send_header("Content-Length", str(len(payload)))
                        for k, v in action.headers.items():
                            self.send_header(k, v)
                        self.send_header("Connection", "close")
                        self.end_headers()
                        self.wfile.write(payload)
                        self.wfile.flush()
                        self.close_connection = True
                        return
                    if isinstance(action, Resp):
                        if action.delay > 0:
                            time.sleep(action.delay)
                        self.send_response(action.status)
                        self.send_header("Content-Type", action.content_type)
                        self.send_header("Content-Length", str(len(action.body)))
                        for k, v in action.headers.items():
                            self.send_header(k, v)
                        self.send_header("Connection", "close")
                        self.end_headers()
                        self.wfile.write(action.body)
                        self.wfile.flush()
                        self.close_connection = True
                        return
                except (BrokenPipeError, ConnectionResetError, OSError):
                    self.close_connection = True

            def do_GET(self) -> None:
                self._handle_any()

            def do_POST(self) -> None:
                self._handle_any()

            def do_PUT(self) -> None:
                self._handle_any()

            def do_HEAD(self) -> None:
                self._handle_any()

        cls = _IPv6ThreadingHTTPServer if ":" in self.host else _IPv4ThreadingHTTPServer
        httpd = cls((self.host, 0), _Handler)
        if self.tls_cert is not None:
            assert self.tls_key is not None
            ctx = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
            if self.tls_max_version is not None:
                ctx.maximum_version = self.tls_max_version
            ctx.load_cert_chain(certfile=str(self.tls_cert), keyfile=str(self.tls_key))
            httpd.socket = ctx.wrap_socket(httpd.socket, server_side=True)
        self._httpd = httpd
        self.port = httpd.server_address[1]
        self._thread = threading.Thread(target=httpd.serve_forever, kwargs={"poll_interval": 0.05}, daemon=True)
        self._thread.start()
        return self

    def stop(self) -> None:
        if self._httpd is not None:
            self._httpd.shutdown()
            self._httpd.server_close()
            self._httpd = None
        if self._thread is not None:
            self._thread.join(timeout=5.0)
            self._thread = None

    def __enter__(self) -> MockService:
        return self.start()

    def __exit__(self, *exc: Any) -> None:
        self.stop()
