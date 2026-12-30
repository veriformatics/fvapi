"""Named live-server test cases for U8 section C (HTTP bundle + piece routes)."""
from __future__ import annotations

import copy
import json
import os
import re
import signal
import socket
import struct
import subprocess
import time
from collections.abc import Callable, Generator, Iterator
from contextlib import ExitStack, contextmanager
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from TestsU4.candidates import Candidates, Draft
from TestsU4.model import World
from TestsU4.oracle import FOUNDER, TERMS, sha as u4_sha, target as u4_target
from TestsU4N.binding import Trial
from TestsU8 import reference as ref
from TestsU8.probe import Case, Env, J, check, h, make_bundle, make_target, same

CALLER = "a" * 32
STORE = "b" * 32
TOKEN = b"fvapi_" + b"0123456789ab_" + b"deadbeef" * 8
BAD_TOKEN = b"fvapi_" + b"0123456789ab_" + b"00000000" * 8

CR = b"\r\n"
END = CR * 2
CONTINUE = b"HTTP/1.1 100 Continue" + END
REASON = {
    200: "OK",
    400: "Bad Request",
    401: "Unauthorized",
    404: "Not Found",
    413: "Content Too Large",
    500: "Internal Server Error",
    503: "Service Unavailable",
}
SRV_ENV = dict(
    os.environ,
    LEAN_NUM_THREADS="2",
    MIMALLOC_PURGE_DELAY="0",
    MIMALLOC_PAGE_RECLAIM_ON_FREE="-1",
    MIMALLOC_ALLOW_THP="0",
)
SRV_ENV.pop("NOTIFY_SOCKET", None)


class Founder(World):
    def stage_record(self, kind: str, p: J) -> J:
        if "caller_id" in p:
            p = dict(p, caller_id=CALLER)
        return super().stage_record(kind, p)

    def context(
        self,
        route: str,
        body: bytes,
        *,
        caller: str = CALLER,
        credential: str = "credential",
        query: bytes = b"",
        route_captures: dict[str, str] | None = None,
    ) -> J:
        return super().context(
            route, body, caller=caller, credential=credential, query=query, route_captures=route_captures
        )


class BundleCandidates(Candidates):
    """Candidates helper that stages exact caller-supplied archive bytes."""

    def draft_archive(
        self,
        entry_id: str,
        revision: int,
        archive_bytes: bytes,
        unpacked_bytes: int,
        *,
        targets: list[J] | None = None,
    ) -> Draft:
        profile, challenge = self.descriptors()
        identity = {"id": entry_id, "revision": revision}
        ts = copy.deepcopy(targets or [u4_target(entry_id, revision)])
        ts.sort(key=lambda t: tuple(t[k].encode() for k in ("spec_id", "statement_digest", "module", "declaration")))
        archive = self.w.stage_blob(archive_bytes)
        binding = {
            "subject": {"name": entry_id, "artifact_sha256": u4_sha(("artifact:" + entry_id).encode())},
            "targets": ts,
            "archive": archive,
            "unpacked_bytes": unpacked_bytes,
        }
        evidence_refs = []
        for i, claim in enumerate(ts, 1):
            evidence = {
                "caller_id": FOUNDER,
                "entry": identity,
                "target": claim,
                "profile": profile,
                "challenge": challenge,
                "challenge_export": self.w.stage_blob(f"u8 challenge export {entry_id} {revision} {i}\n".encode()),
                "solution_export": self.w.stage_blob(f"u8 solution export {entry_id} {revision} {i}\n".encode()),
                "config": self.typed("fvapi.comparator-config.v1", b'{"synthetic":true}'),
                "allowlist": self.typed("fvapi.axiom-allowlist.v1", b'["propext"]'),
                "report": self.typed("fvapi.replay-report.v1", b"synthetic report\x00\xff"),
                "kernels": [{"name": name, "status": "accept", "wall_ms": 0, "rc": 0} for name in self.kernel_order],
                "at_ms": 0,
            }
            evidence_refs.append(self.w.stage_record("evidence", evidence))
        receipt = {
            "caller_id": FOUNDER,
            "entry": identity,
            "binding": binding,
            "challenge": challenge,
            "profile": profile,
            "evidence": self.head({"name": "evidence", "entry": identity}, evidence_refs),
            "at_ms": 0,
        }
        receipt_ref = self.w.stage_record("admission-receipt", receipt)
        p: J = {
            "caller_id": FOUNDER,
            **identity,
            "title": entry_id,
            "entry_kind": "theorem",
            "claim": "synthetic claim",
            "subject": binding["subject"],
            "targets": ts,
            "toolchain": "lean-4.35.0",
            "licence_spdx": "Apache-2.0",
            "terms": TERMS,
            "archive": archive,
            "unpacked_bytes": unpacked_bytes,
            "admission": receipt_ref,
            "admitted_ms": 0,
        }
        return Draft(p, self.w.stage_record("entry-revision", p), receipt_ref, evidence_refs)


def _keyfile(key: bytes, caller: str = CALLER, store: str = STORE) -> bytes:
    return ref.canonical_json({
        "caller_id": caller,
        "created_ms": 0,
        "format": "fvapi.keys.v1",
        "id": key[6:18].decode("ascii"),
        "key_sha256": ref.sha256_hex(key),
        "store_id": store,
    })


@dataclass(frozen=True)
class EntrySpec:
    entry_id: str
    revision: int
    archive: bytes
    unpacked_bytes: int


def seed_store(
    env: Env,
    specs: list[EntrySpec],
    *,
    extra_blobs: list[bytes] | None = None,
) -> tuple[Path, list[J], list[str]]:
    """Seed a native store via fvapi dev store run; returns (state_dir, admitted_entries, non_archive_blob_shas)."""
    state = env.home / "state"
    state.mkdir(mode=0o700)
    trial = Trial(env.fvapi, env.home, env.home / "unused", env.home, timeout=60)
    entries: list[J] = []
    non_archive_shas: list[str] = []
    with trial.session(state / STORE, record=False) as session:
        w = Founder(session, store_id=STORE, founder=CALLER)
        facts = BundleCandidates(w)
        prof_ref, chal_ref = facts.descriptors()
        w.batch([{"type": "provision", "caller_id": CALLER, "record": r} for r in (prof_ref, chal_ref)])
        # Capture non-archive blobs that live in the store (challenge source + any caller-provided blobs)
        non_archive_shas.append(ref.sha256_hex(facts.source))
        for raw in extra_blobs or []:
            bref = w.stage_blob(raw)
            non_archive_shas.append(bref["sha256"])
        for sp in specs:
            draft = facts.draft_archive(sp.entry_id, sp.revision, sp.archive, sp.unpacked_bytes)
            w.batch([facts.admit(draft)])
            entries.append(draft.entry)
        w.close()
    keys_path = state / "keys.json"
    keys_path.write_bytes(_keyfile(TOKEN))
    keys_path.chmod(0o600)
    return state, entries, non_archive_shas


def put_piece(state: Path, digest: str, data: bytes) -> Path:
    pdir = state / "pieces" / digest[:2]
    pdir.mkdir(parents=True, exist_ok=True)
    fp = pdir / digest[2:]
    fp.write_bytes(data)
    return fp


def _until(fn: Callable[[], Any], why: str, limit: float = 15.0) -> Any:
    deadline = time.monotonic() + limit
    while time.monotonic() < deadline:
        res = fn()
        if res:
            return res
        time.sleep(0.01)
    raise AssertionError("timeout: " + why)


def _req(
    path: bytes,
    *,
    method: bytes = b"GET",
    key: bytes | None = TOKEN,
    fields: tuple[bytes, ...] = (),
    body: bytes = b"",
    length: int | None = None,
    expect: bool = False,
    close: bool = False,
) -> bytes:
    lines = [method + b" " + path + b" HTTP/1.1", b"Host: localhost", *fields]
    if key is not None:
        lines.append(b"Authorization: Bearer " + key)
    if body or length is not None:
        lines.append(b"Content-Length: %d" % (len(body) if length is None else length))
    if expect:
        lines.append(b"Expect: 100-continue")
    if close:
        lines.append(b"Connection: close")
    return CR.join(lines) + END + body


def _expected_head(status: int, content_type: bytes, length: int | None, close: bool) -> bytes:
    lines = [f"HTTP/1.1 {status} {REASON[status]}".encode("ascii"), b"content-type: " + content_type]
    if length is not None:
        lines.append(b"content-length: %d" % length)
    lines.append(b"cache-control: no-store")
    if status == 401:
        lines.append(b'www-authenticate: Bearer realm="fvapi"')
    if status == 503:
        lines.append(b"retry-after: 1")
    if close:
        lines.append(b"connection: close")
    return CR.join(lines) + END


class HttpClient:
    def __init__(self, sock: socket.socket, wait: float = 10.0):
        self.sock = sock
        self.sock.settimeout(wait)
        self.buf = bytearray()

    def __enter__(self) -> HttpClient:
        return self

    def __exit__(self, *exc: Any) -> None:
        self.sock.close()

    def send(self, data: bytes) -> None:
        self.sock.sendall(data)

    def read_exact(self, n: int) -> bytes:
        while len(self.buf) < n:
            part = self.sock.recv(65536)
            check(part, f"unexpected EOF after {len(self.buf)} of {n} bytes")
            self.buf.extend(part)
        out = bytes(self.buf[:n])
        del self.buf[:n]
        return out

    def read_head(self) -> bytes:
        while True:
            idx = self.buf.find(END)
            if idx >= 0:
                end = idx + len(END)
                out = bytes(self.buf[:end])
                del self.buf[:end]
                return out
            check(len(self.buf) < 4096, "unterminated response head")
            part = self.sock.recv(4096)
            check(part, "EOF before response head end")
            self.buf.extend(part)

    def interim(self) -> None:
        same(self.read_exact(len(CONTINUE)), CONTINUE, "100 Continue")

    def end(self) -> None:
        check(not self.buf and self.sock.recv(1) == b"", "expected EOF after close")

    def recv_bytes(self, status: int = 200, *, close: bool = False) -> bytes:
        head = self.read_head()
        m = re.search(rb"\r\ncontent-length: ([0-9]+)\r\n", head)
        assert m is not None, f"missing content-length: {head!r}"
        size = int(m[1])
        same(head, _expected_head(status, b"application/octet-stream", size, close), "B6 octet-stream head")
        return self.read_exact(size)

    def recv_json(self, status: int, code: str = "", *, close: bool = False, head_only: bool = False) -> J:
        head = self.read_head()
        if head_only:
            same(head, _expected_head(status, b"application/json", None, close), "B6 HEAD reply")
            return {}
        m = re.search(rb"\r\ncontent-length: ([0-9]+)\r\n", head)
        assert m is not None, f"missing content-length: {head!r}"
        size = int(m[1])
        same(head, _expected_head(status, b"application/json", size, close), f"B6 json head status={status}")
        body = self.read_exact(size)
        j = ref.decode_canonical(body)
        check(isinstance(j, dict), f"json reply not object: {j!r}")
        if code:
            same(j.get("error"), code, f"error code (body={j!r})")
            check(isinstance(j.get("detail"), str) and len(j["detail"].encode()) <= 4096, "error detail")
        return j

    def ask_bytes(self, path: bytes, *, close: bool = False, fields: tuple[bytes, ...] = (), key: bytes | None = TOKEN) -> bytes:
        self.send(_req(path, key=key, fields=fields, close=close))
        return self.recv_bytes(200, close=close)

    def ask_json(self, path: bytes, status: int, code: str = "", **kwargs: Any) -> J:
        req_bytes = _req(path, **kwargs)
        method = req_bytes.partition(b" ")[0]
        self.send(req_bytes)
        expect_close = kwargs.get("close", False) or (kwargs.get("length", 0) > 0 and not kwargs.get("body"))
        return self.recv_json(status, code, close=expect_close, head_only=method == b"HEAD")

    def abort_rst(self) -> None:
        """Close socket abruptly with TCP RST so a blocked server send sees ECONNRESET immediately."""
        try:
            self.sock.setsockopt(socket.SOL_SOCKET, socket.SO_LINGER, struct.pack("ii", 1, 0))
        except OSError:
            pass
        self.sock.close()


class LiveServer:
    def __init__(self, env: Env, state: Path):
        self.env = env
        self.state = state
        self.ready = env.home / "ready"
        self.events = env.home / "events"
        self.stderr = env.home / "stderr"
        self.notify = socket.socket(socket.AF_UNIX, socket.SOCK_DGRAM)
        self.notify.settimeout(10)
        name = "u8-" + os.urandom(12).hex()
        self.notify.bind("\0" + name)
        run_env = dict(SRV_ENV, NOTIFY_SOCKET="@" + name)
        args = [
            str(env.fvapi), "serve",
            "--state", str(state),
            "--ready-file", str(self.ready),
            "--events", str(self.events),
        ]
        with self.stderr.open("wb") as err:
            self.proc = subprocess.Popen(args, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=err, env=run_env)
        self.port = 0

    def start(self) -> LiveServer:
        def check_ready() -> J | None:
            if self.proc.poll() is not None:
                raise AssertionError(f"serve exited {self.proc.returncode}: {self.stderr.read_bytes()[:300]!r}")
            if self.ready.is_file():
                try:
                    return json.loads(self.ready.read_bytes())
                except ValueError:
                    return None
            return None

        info = _until(check_ready, "serve ready file", 25.0)
        m = re.fullmatch(r"http://127\.0\.0\.1:([0-9]+)/?", info["url"])
        assert m is not None, f"unexpected ready url: {info!r}"
        self.port = int(m[1])
        same(self.notify.recv(1024), b"READY=1", "READY=1")
        return self

    def connect(self, *, wait: float = 10.0, rcvbuf: int = 0) -> HttpClient:
        sock = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
        sock.settimeout(wait)
        sock.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
        if rcvbuf:
            sock.setsockopt(socket.SOL_SOCKET, socket.SO_RCVBUF, rcvbuf)
        try:
            sock.connect(("127.0.0.1", self.port))
        except Exception:
            sock.close()
            raise
        return HttpClient(sock, wait)

    def stop(self) -> None:
        if self.proc.poll() is None:
            self.proc.send_signal(signal.SIGTERM)
            rc = self.proc.wait(timeout=15)
            same(rc, 0, f"serve exit: {self.stderr.read_bytes()[-300:]!r}")

    def log(self) -> list[J]:
        raw = self.events.read_bytes()
        if raw:
            check(raw.endswith(b"\n"), "events incomplete line")
        return [ref.decode_json(line) for line in raw.splitlines()]

    def close(self) -> None:
        try:
            if self.proc.poll() is None:
                self.proc.kill()
                self.proc.wait(timeout=8)
        finally:
            self.notify.close()
            if self.proc.stdout:
                self.proc.stdout.close()


@contextmanager
def run_server(env: Env, state: Path) -> Generator[LiveServer, None, None]:
    srv = LiveServer(env, state)
    try:
        srv.start()
        yield srv
        srv.stop()
    finally:
        srv.close()


def _assert_no_leaks(events: list[J], forbidden: list[str]) -> None:
    for e in events:
        line = ref.canonical_json(e).decode("utf-8")
        for secret in forbidden:
            check(secret not in line, f"C8/C2 name leaked into event {e['event']}: {secret!r} in {line[:200]}")


# ---------------------------------------------------------------------------
# Named cases for section C
# ---------------------------------------------------------------------------

def c_archive_and_piece_routes(env: Env) -> None:
    # Two-piece export (4 MiB + 17 B) + shared piece across two entries + two revisions of alpha
    p_full = bytes((i * 31) & 0xFF for i in range(ref.PIECE_SIZE))
    p_tail = b"tail-17-bytes!!!!"
    p_shared = b"shared-piece-bytes-" * 7
    p_a2 = b"alpha-rev2-piece"
    p_beta = b"beta-only-piece-xyz"

    def m_alpha1(m: J) -> None:
        m["entry"]["targets"] = [make_target("s0", "d0"), make_target("s1", "d1")]
        m["proofs"] = [{"axioms": [], "export": 0}, {"axioms": [], "export": 1}]
        whole0 = p_full + p_tail
        m["exports"] = [
            {
                "axioms": [],
                "bytes": len(whole0),
                "pieces": [ref.sha256_hex(p_full), ref.sha256_hex(p_tail)],
                "sha256": ref.sha256_hex(whole0),
            },
            {
                "axioms": [],
                "bytes": len(p_shared),
                "pieces": [ref.sha256_hex(p_shared)],
                "sha256": ref.sha256_hex(p_shared),
            },
        ]

    def m_beta1(m: J) -> None:
        m["entry"]["targets"] = [make_target("s0", "d0"), make_target("s1", "d1")]
        m["proofs"] = [{"axioms": [], "export": 0}, {"axioms": [], "export": 1}]
        m["exports"] = [
            {
                "axioms": [],
                "bytes": len(p_shared),
                "pieces": [ref.sha256_hex(p_shared)],
                "sha256": ref.sha256_hex(p_shared),
            },
            {
                "axioms": [],
                "bytes": len(p_beta),
                "pieces": [ref.sha256_hex(p_beta)],
                "sha256": ref.sha256_hex(p_beta),
            },
        ]

    a1, _, c1 = make_bundle([("A.lean", b"rev1")], entry_id="alpha", revision=1, mutate_manifest=m_alpha1)
    a2, _, c2 = make_bundle([("A.lean", b"rev2")], entry_id="alpha", revision=2, pieces_bytes=[p_a2])
    b1, _, cb = make_bundle([("B.lean", b"beta")], entry_id="beta", revision=1, mutate_manifest=m_beta1)

    sha_a1, sha_a2, sha_b1 = ref.sha256_hex(a1), ref.sha256_hex(a2), ref.sha256_hex(b1)
    sha_full, sha_tail = ref.sha256_hex(p_full), ref.sha256_hex(p_tail)
    sha_shared, sha_a2p, sha_beta = ref.sha256_hex(p_shared), ref.sha256_hex(p_a2), ref.sha256_hex(p_beta)

    state, _, _ = seed_store(env, [
        EntrySpec("alpha", 1, a1, sum(len(x) for _, x in c1)),
        EntrySpec("alpha", 2, a2, sum(len(x) for _, x in c2)),
        EntrySpec("beta", 1, b1, sum(len(x) for _, x in cb)),
    ])
    for dig, data in [
        (sha_full, p_full), (sha_tail, p_tail), (sha_shared, p_shared),
        (sha_a2p, p_a2), (sha_beta, p_beta),
    ]:
        put_piece(state, dig, data)

    with run_server(env, state) as srv:
        with srv.connect(wait=20) as c:
            # Older revision + latest revision + other entry archives
            same(c.ask_bytes(f"/v1/bundles/{sha_a1}".encode()), a1, "C1 archive rev1")
            same(c.ask_bytes(f"/v1/bundles/{sha_a2}".encode()), a2, "C1 archive rev2")
            same(c.ask_bytes(f"/v1/bundles/{sha_b1}".encode()), b1, "C1 archive beta")
            # Empty query ? is valid
            same(c.ask_bytes(f"/v1/bundles/{sha_a2}?".encode()), a2, "C1 archive empty query")
            # Range header ignored (C2: No ranges)
            same(c.ask_bytes(f"/v1/bundles/{sha_a2}".encode(), fields=(b"Range: bytes=0-3",)), a2, "C2 Range ignored")
            # Multi-piece (4 MiB + 17 B) + shared piece under BOTH entries
            same(c.ask_bytes(f"/v1/bundles/{sha_a1}/pieces/{sha_full}".encode()), p_full, "C1 4MiB piece")
            same(c.ask_bytes(f"/v1/bundles/{sha_a1}/pieces/{sha_tail}".encode()), p_tail, "C1 tail piece")
            same(c.ask_bytes(f"/v1/bundles/{sha_a1}/pieces/{sha_shared}".encode()), p_shared, "C2 shared piece via alpha")
            same(c.ask_bytes(f"/v1/bundles/{sha_b1}/pieces/{sha_shared}".encode()), p_shared, "C2 shared piece via beta")
            same(c.ask_bytes(f"/v1/bundles/{sha_b1}/pieces/{sha_beta}?".encode()), p_beta, "C1 beta piece empty query")
            same(c.ask_bytes(f"/v1/bundles/{sha_a2}/pieces/{sha_a2p}".encode(), close=True), p_a2, "C1 piece with close")
            c.end()

    events = srv.log()
    _assert_no_leaks(events, [sha_a1, sha_a2, sha_b1, sha_full, sha_tail, sha_shared, sha_a2p, sha_beta, TOKEN[19:].decode()])
    reqs = [e for e in events if e["event"] == "request"]
    same(len(reqs), 11, "C8 bundle request count")
    for e in reqs:
        same(e.get("route"), "bundle", "C8 route bundle")
        same(e.get("status"), 200, "C8 status 200")
        same(e.get("sent"), True, "C8 sent true")
        same(e.get("caller_id"), CALLER, "C8 caller_id")
    same(reqs[5]["reply_bytes"], ref.PIECE_SIZE, "C4 reply_bytes for 4MiB piece")


def c_auth_query_routing(env: Env) -> None:
    p0 = b"piece-0"
    a1, _, c1 = make_bundle([("A.lean", b"x")], entry_id="alpha", revision=1, pieces_bytes=[p0])
    sha_a1, sha_p0 = ref.sha256_hex(a1), ref.sha256_hex(p0)
    state, _, _ = seed_store(env, [EntrySpec("alpha", 1, a1, sum(len(x) for _, x in c1))])
    put_piece(state, sha_p0, p0)

    arch_path = f"/v1/bundles/{sha_a1}".encode()
    piece_path = f"/v1/bundles/{sha_a1}/pieces/{sha_p0}".encode()

    with run_server(env, state) as srv:
        with srv.connect() as c:
            for base in (arch_path, piece_path):
                # Missing key and wrong key -> 401
                c.ask_json(base, 401, "unauthorized", key=None)
                c.ask_json(base, 401, "unauthorized", key=BAD_TOKEN)
                # Queries -> unknown_key, malformed, duplicate_key
                c.ask_json(base + b"?a=1", 400, "unknown_key")
                c.ask_json(base + b"?limit=1", 400, "unknown_key")
                c.ask_json(base + b"?a=%", 400, "malformed")
                c.ask_json(base + b"?a=", 400, "malformed")
                c.ask_json(base + b"?a=1&a=2", 400, "duplicate_key")
                # Non-GET methods -> 404 unknown_route
                c.ask_json(base, 404, "unknown_route", method=b"POST")
                c.ask_json(base, 404, "unknown_route", method=b"HEAD")
            # Query validation precedes capture validation (U7 C2)
            c.ask_json(b"/v1/bundles/notasha?a=1", 400, "unknown_key")
            c.ask_json(b"/v1/bundles/notasha?a=%", 400, "malformed")
            c.ask_json(b"/v1/bundles/notasha/pieces/notasha?a=1", 400, "unknown_key")
            # Malformed route shapes -> 404 unknown_route
            for bad_route in (
                b"/v1/bundles/",
                arch_path + b"/",
                arch_path + b"/other/" + sha_p0.encode(),
                arch_path + b"/pieces/",
                piece_path + b"/",
                piece_path + b"/extra",
                b"/v1/BUNDLES/" + sha_a1.encode(),
            ):
                c.ask_json(bad_route, 404, "unknown_route")
            # Valid request still works
            same(c.ask_bytes(arch_path), a1, "archive ok after errors")
            same(c.ask_bytes(piece_path), p0, "piece ok after errors")
        # Body length > 0 on mode=none -> 400 malformed, closes without taking body
        for base in (arch_path, piece_path):
            with srv.connect() as c:
                c.ask_json(base, 400, "malformed", length=1, expect=True)
                c.end()

    _assert_no_leaks(srv.log(), [sha_a1, sha_p0, TOKEN[19:].decode(), BAD_TOKEN[19:].decode()])


def c_unknown_captures(env: Env) -> None:
    p_a = b"piece-of-a"
    p_b = b"piece-of-b"
    p_orphan = b"orphan-piece-not-in-any-manifest"
    a1, _, c1 = make_bundle([("A.lean", b"a")], entry_id="alpha", revision=1, pieces_bytes=[p_a])
    b1, _, cb = make_bundle([("B.lean", b"b")], entry_id="beta", revision=1, pieces_bytes=[p_b])
    unadmitted_arch, _, _ = make_bundle([("U.lean", b"u")], entry_id="unadmitted", revision=1, pieces_bytes=[b"u"])

    sha_a, sha_b = ref.sha256_hex(a1), ref.sha256_hex(b1)
    sha_pa, sha_pb = ref.sha256_hex(p_a), ref.sha256_hex(p_b)
    sha_orphan = ref.sha256_hex(p_orphan)
    sha_unadmitted = ref.sha256_hex(unadmitted_arch)
    sha_none = h("completely-absent")

    state, _, non_archive_blobs = seed_store(
        env,
        [
            EntrySpec("alpha", 1, a1, sum(len(x) for _, x in c1)),
            EntrySpec("beta", 1, b1, sum(len(x) for _, x in cb)),
        ],
        extra_blobs=[unadmitted_arch, b"arbitrary-staged-blob"],
    )
    put_piece(state, sha_pa, p_a)
    put_piece(state, sha_pb, p_b)
    put_piece(state, sha_orphan, p_orphan)
    # Also place archive A's own sha256 as a file under pieces/!
    put_piece(state, sha_a, a1)

    with run_server(env, state) as srv:
        with srv.connect() as c:
            # Stage a live lookup request body blob in the store via POST /v1/lookup miss
            req_body = b'{"spec_id":"never-exists"}'
            sha_req_body = ref.sha256_hex(req_body)
            c.ask_json(b"/v1/lookup", 404, "miss", method=b"POST", body=req_body)

            # Archive captures that are not sha256 -> 404 unknown_bundle
            for bad_cap in (
                sha_a.upper(),
                sha_a[:-1],
                sha_a + "0",
                "g" * 64,
                "%61" + "a" * 62,
                "short",
            ):
                c.ask_json(f"/v1/bundles/{bad_cap}".encode(), 404, "unknown_bundle")
                c.ask_json(f"/v1/bundles/{sha_a}/pieces/{bad_cap}".encode(), 404, "unknown_bundle")
                c.ask_json(f"/v1/bundles/{bad_cap}/pieces/{sha_pa}".encode(), 404, "unknown_bundle")

            # Valid sha256s that are NOT admitted entry archives -> 404 unknown_bundle
            for non_arch in [sha_none, sha_req_body, sha_unadmitted, *non_archive_blobs]:
                c.ask_json(f"/v1/bundles/{non_arch}".encode(), 404, "unknown_bundle")
                c.ask_json(f"/v1/bundles/{non_arch}/pieces/{sha_pa}".encode(), 404, "unknown_bundle")

            # Piece of another entry's archive, orphan piece on disk, archive's own name as piece -> 404 unknown_bundle
            c.ask_json(f"/v1/bundles/{sha_a}/pieces/{sha_pb}".encode(), 404, "unknown_bundle")
            c.ask_json(f"/v1/bundles/{sha_a}/pieces/{sha_orphan}".encode(), 404, "unknown_bundle")
            c.ask_json(f"/v1/bundles/{sha_a}/pieces/{sha_a}".encode(), 404, "unknown_bundle")
            c.ask_json(f"/v1/bundles/{sha_a}/pieces/{sha_none}".encode(), 404, "unknown_bundle")

            # Positive sanity: real archive + real pieces still work
            same(c.ask_bytes(f"/v1/bundles/{sha_a}/pieces/{sha_pa}".encode()), p_a, "alpha piece ok")
            same(c.ask_bytes(f"/v1/bundles/{sha_b}/pieces/{sha_pb}".encode()), p_b, "beta piece ok")

    _assert_no_leaks(srv.log(), [sha_a, sha_b, sha_pa, sha_pb, sha_orphan, sha_unadmitted, sha_req_body])


def c_damaged_pieces(env: Env) -> None:
    """Every piece damage class -> 500 internal + damaged(piece, why) + no leaked names."""
    base_labels = [
        ("ok", b"good-piece-ok!!"),
        ("missing", b"piece-will-be-missing"),
        ("cut", b"piece-will-be-cut-short"),
        ("empty", b"piece-will-be-empty"),
        ("longer", b"piece-will-be-extended"),
        ("digest", b"piece-will-flip-one-byte"),
        ("dir", b"piece-replaced-by-a-dir"),
        ("link", b"piece-replaced-by-symlink"),
        ("fifo", b"piece-replaced-by-a-fifo"),
        ("unreadable", b"piece-chmod-zero-unreadable"),
    ]
    used_shards = {ref.sha256_hex(v)[:2] for _, v in base_labels}
    ms_data = b"piece-shard-dir-missing"
    n = 0
    while ref.sha256_hex(ms_data)[:2] in used_shards:
        n += 1
        ms_data = f"piece-shard-dir-missing-{n}".encode()
    labels = [base_labels[0], base_labels[1], ("missing-shard", ms_data), *base_labels[2:]]
    by_label = {k: (ref.sha256_hex(v), v) for k, v in labels}

    def m_multi(m: J) -> None:
        m["entry"]["targets"] = [make_target(spec_id=f"s{i:02d}") for i in range(len(labels))]
        m["proofs"] = [{"axioms": [], "export": i} for i in range(len(labels))]
        m["exports"] = [
            {"axioms": [], "bytes": len(v), "pieces": [ref.sha256_hex(v)], "sha256": ref.sha256_hex(v)}
            for _, v in labels
        ]

    arch, _, cont = make_bundle([("M.lean", b"ok")], entry_id="dmg", revision=1, mutate_manifest=m_multi)
    sha_arch = ref.sha256_hex(arch)
    state, _, _ = seed_store(env, [EntrySpec("dmg", 1, arch, sum(len(x) for _, x in cont))])

    # Populate each piece according to its damage class
    put_piece(state, *by_label["ok"])
    # missing: create shard dir, omit file
    (state / "pieces" / by_label["missing"][0][:2]).mkdir(parents=True, exist_ok=True)
    # missing-shard: omit shard dir entirely (ensure unique shard prefix from ok/missing if possible)
    p_cut_sha, p_cut_data = by_label["cut"]
    put_piece(state, p_cut_sha, p_cut_data[:-1])
    p_emp_sha, _ = by_label["empty"]
    put_piece(state, p_emp_sha, b"")
    p_lng_sha, p_lng_data = by_label["longer"]
    put_piece(state, p_lng_sha, p_lng_data + b"!")
    p_dig_sha, p_dig_data = by_label["digest"]
    put_piece(state, p_dig_sha, bytes([p_dig_data[0] ^ 1]) + p_dig_data[1:])

    p_dir_sha, _ = by_label["dir"]
    p_dir_path = state / "pieces" / p_dir_sha[:2] / p_dir_sha[2:]
    p_dir_path.mkdir(parents=True)

    p_lnk_sha, p_lnk_data = by_label["link"]
    real_target = env.home / "real-piece-target"
    real_target.write_bytes(p_lnk_data)
    p_lnk_path = state / "pieces" / p_lnk_sha[:2] / p_lnk_sha[2:]
    p_lnk_path.parent.mkdir(parents=True, exist_ok=True)
    p_lnk_path.symlink_to(real_target)

    p_fifo_sha, _ = by_label["fifo"]
    p_fifo_path = state / "pieces" / p_fifo_sha[:2] / p_fifo_sha[2:]
    p_fifo_path.parent.mkdir(parents=True, exist_ok=True)
    os.mkfifo(p_fifo_path)

    p_unr_sha, p_unr_data = by_label["unreadable"]
    p_unr_path = put_piece(state, p_unr_sha, p_unr_data)
    p_unr_path.chmod(0o000)

    expected_why = [
        ("missing", "missing"),
        ("missing-shard", "missing"),
        ("cut", "size"),
        ("empty", "size"),
        ("longer", "size"),
        ("digest", "digest"),
        ("dir", "kind"),
        ("link", "kind"),
        ("fifo", "kind"),
        ("unreadable", "io"),
    ]
    all_shas = [sha_arch, *[s for s, _ in by_label.values()]]

    try:
        check(not os.access(p_unr_path, os.R_OK), "test must run unprivileged for unreadable piece")
        with run_server(env, state) as srv:
            with srv.connect(wait=8) as c:
                # Healthy baseline
                same(c.ask_bytes(f"/v1/bundles/{sha_arch}/pieces/{by_label['ok'][0]}".encode()), by_label["ok"][1], "ok piece")
                for label, _ in expected_why:
                    psha = by_label[label][0]
                    err = c.ask_json(f"/v1/bundles/{sha_arch}/pieces/{psha}".encode(), 500, "internal")
                    err_text = ref.canonical_json(err).decode("utf-8")
                    check(psha not in err_text and sha_arch not in err_text, f"hash leaked in 500 detail ({label})")
                    # Server must stay healthy after each 500
                    same(c.ask_bytes(f"/v1/bundles/{sha_arch}/pieces/{by_label['ok'][0]}".encode()), by_label["ok"][1], f"ok after {label}")
    finally:
        p_unr_path.chmod(0o600)

    events = srv.log()
    _assert_no_leaks(events, [*all_shas, str(state), "pieces/"])
    damaged = [e for e in events if e["event"] == "damaged"]
    same(len(damaged), len(expected_why), f"damaged event count: {damaged!r}")
    for (label, want_why), ev in zip(expected_why, damaged, strict=True):
        same(set(ev) - {"lost"}, {"event", "at_ms", "what", "why"}, f"damaged schema ({label})")
        same((ev["what"], ev["why"]), ("piece", want_why), f"damaged word ({label})")


def c_damaged_shard_link(env: Env) -> None:
    """Shard directory pieces/XX as a symlink must not be followed (C2)."""
    data = b"shard-symlink-piece"
    psha = ref.sha256_hex(data)
    arch, _, cont = make_bundle([("M.lean", b"x")], entry_id="slink", revision=1, pieces_bytes=[data])
    sha_arch = ref.sha256_hex(arch)
    state, _, _ = seed_store(env, [EntrySpec("slink", 1, arch, sum(len(x) for _, x in cont))])

    real_shard = env.home / "real-shard"
    real_shard.mkdir()
    (real_shard / psha[2:]).write_bytes(data)
    (state / "pieces").mkdir(parents=True, exist_ok=True)
    (state / "pieces" / psha[:2]).symlink_to(real_shard)

    with run_server(env, state) as srv:
        with srv.connect() as c:
            c.ask_json(f"/v1/bundles/{sha_arch}/pieces/{psha}".encode(), 500, "internal")

    events = srv.log()
    _assert_no_leaks(events, [sha_arch, psha, str(state)])
    damaged = [e for e in events if e["event"] == "damaged"]
    same(len(damaged), 1, f"damaged count: {damaged!r}")
    same((damaged[0]["what"], damaged[0]["why"]), ("piece", "kind"), "shard symlink -> piece/kind")


def c_damaged_archive_form(env: Env) -> None:
    """Offered archive that is not a bundle: route 1 gives 200, route 2 gives 500 + damaged(archive, form)."""
    raw_bad = b"definitely-not-a-ustar-bundle-archive"
    sha_bad = ref.sha256_hex(raw_bad)
    any_piece = h("some-piece")
    state, _, _ = seed_store(env, [EntrySpec("badform", 1, raw_bad, len(raw_bad))])

    with run_server(env, state) as srv:
        with srv.connect() as c:
            # Route 1 serves stored archive bytes
            same(c.ask_bytes(f"/v1/bundles/{sha_bad}".encode()), raw_bad, "C1 route 1 serves offered archive")
            # Route 2 with invalid hex capture -> 404 before looking up archive
            c.ask_json(f"/v1/bundles/{sha_bad}/pieces/NOTHEX".encode(), 404, "unknown_bundle")
            # Route 2 with valid hex capture -> Bundle.read refuses -> 500 internal + damaged(archive, form)
            err = c.ask_json(f"/v1/bundles/{sha_bad}/pieces/{any_piece}".encode(), 500, "internal")
            err_text = ref.canonical_json(err).decode("utf-8")
            check(sha_bad not in err_text and any_piece not in err_text, "no hash in 500 detail")

    events = srv.log()
    _assert_no_leaks(events, [sha_bad, any_piece])
    damaged = [e for e in events if e["event"] == "damaged"]
    same(len(damaged), 1, f"damaged count: {damaged!r}")
    same(set(damaged[0]) - {"lost"}, {"event", "at_ms", "what", "why"}, "damaged schema")
    same((damaged[0]["what"], damaged[0]["why"]), ("archive", "form"), "damaged archive/form")


def c_room_transfers(env: Env) -> None:
    """C3/C7: 8 concurrent transfers + 9th 503 busy, precedence, departed readers, second wave."""
    # ~6 MiB archive exceeds Linux max tcp_wmem (4 MiB), guaranteeing blocked send() with small SO_RCVBUF.
    # Also include a full 4 MiB piece so we exercise both routes holding transfer places together.
    big_payload = bytes((i * 13) & 0xFF for i in range(6_288_000))
    p_big = bytes((i * 29) & 0xFF for i in range(ref.PIECE_SIZE))
    p_small = b"small-piece-16b!"

    def m_two(m: J) -> None:
        m["entry"]["targets"] = [make_target("s0", "d0"), make_target("s1", "d1")]
        m["proofs"] = [{"axioms": [], "export": 0}, {"axioms": [], "export": 1}]
        m["exports"] = [
            {"axioms": [], "bytes": len(p_big), "pieces": [ref.sha256_hex(p_big)], "sha256": ref.sha256_hex(p_big)},
            {"axioms": [], "bytes": len(p_small), "pieces": [ref.sha256_hex(p_small)], "sha256": ref.sha256_hex(p_small)},
        ]

    big_arch, _, cont = make_bundle([("big.bin", big_payload)], entry_id="big", revision=1, mutate_manifest=m_two)
    sha_big = ref.sha256_hex(big_arch)
    sha_pbig = ref.sha256_hex(p_big)
    sha_small = ref.sha256_hex(p_small)
    check(len(big_arch) > 6_000_000, "archive > 6 MiB")

    state, _, _ = seed_store(env, [EntrySpec("big", 1, big_arch, sum(len(x) for _, x in cont))])
    put_piece(state, sha_pbig, p_big)
    put_piece(state, sha_small, p_small)

    arch_path = f"/v1/bundles/{sha_big}".encode()
    big_piece_path = f"/v1/bundles/{sha_big}/pieces/{sha_pbig}".encode()
    piece_path = f"/v1/bundles/{sha_big}/pieces/{sha_small}".encode()

    def open_stuck(srv: LiveServer, stack: ExitStack, target_path: bytes) -> tuple[HttpClient, bytes]:
        # Set tiny SO_RCVBUF BEFORE connect() so TCP window stays small and server send() blocks.
        c = stack.enter_context(srv.connect(wait=15, rcvbuf=4096))
        c.send(_req(target_path))
        # Read 12 bytes to prove server acquired the transfer place and began sending HTTP/1.1 200.
        prefix = c.read_exact(12)
        same(prefix, b"HTTP/1.1 200", f"transfer started 200 on {target_path!r}")
        return c, target_path

    with run_server(env, state) as srv:
        # Wave 1: hold 8 transfer places across BOTH archive (4) and piece (4) routes
        with ExitStack() as stack:
            stuck = [open_stuck(srv, stack, arch_path if i < 4 else big_piece_path) for i in range(8)]
            with srv.connect() as ninth:
                # 9th transfer on BOTH routes -> 503 busy
                ninth.ask_json(arch_path, 503, "busy")
                ninth.ask_json(piece_path, 503, "busy")
                # C2 precedence while 8 transfer places full
                ninth.ask_json(arch_path, 401, "unauthorized", key=None)
                ninth.ask_json(arch_path + b"?x=%", 400, "malformed")
                ninth.ask_json(arch_path + b"?a=1&a=2", 400, "duplicate_key")
                ninth.ask_json(arch_path + b"?a=1", 503, "busy")
                ninth.ask_json(b"/v1/bundles/bad", 503, "busy")
                # Non-bundle routes unaffected (transfer places are their own kind)
                ninth.ask_json(b"/v1/health", 200, key=None)
                ninth.ask_json(b"/v1/me", 200)
                ninth.ask_json(b"/v1/catalog", 200)
                ninth.ask_json(b"/v1/entries/big", 200)

            # Readers that go away mid-transfer (one archive, one piece) must return their places
            stuck[0][0].abort_rst()
            stuck[4][0].abort_rst()

            def one_free() -> bool:
                with srv.connect() as probe_c:
                    probe_c.send(_req(piece_path))
                    head = probe_c.read_head()
                    m = re.search(rb"\r\ncontent-length: ([0-9]+)\r\n", head)
                    assert m is not None
                    body = probe_c.read_exact(int(m[1]))
                    if b" 200 " in head.split(CR)[0]:
                        same(body, p_small, "piece after abort")
                        return True
                    return False

            _until(one_free, "departed readers release transfer places", 5.0)

            # Re-fill the 2 freed places -> 9th is 503 again
            stuck[0] = open_stuck(srv, stack, arch_path)
            stuck[4] = open_stuck(srv, stack, big_piece_path)
            with srv.connect() as ninth:
                ninth.ask_json(arch_path, 503, "busy")
                ninth.ask_json(piece_path, 503, "busy")

            # Drain all 8 stuck transfers cleanly and verify exact complete bytes
            for idx, (sc, tp) in enumerate(stuck):
                sc.buf[:0] = b"HTTP/1.1 200"
                got = sc.recv_bytes(200)
                want_bytes = big_arch if tp == arch_path else p_big
                want_sha = sha_big if tp == arch_path else sha_pbig
                same(len(got), len(want_bytes), f"drained stuck[{idx}] len")
                same(ref.sha256_hex(got), want_sha, f"drained stuck[{idx}] sha")

        # Wave 2: all 8 places returned (no leak), fill 8 again, abort all 8, verify clean recovery
        with ExitStack() as stack:
            stuck2 = [open_stuck(srv, stack, arch_path) for _ in range(8)]
            with srv.connect() as ninth:
                ninth.ask_json(piece_path, 503, "busy")
            for sc, _ in stuck2:
                sc.abort_rst()

        # Verify all 8 recovered after mass abort
        def all_recovered() -> bool:
            with ExitStack() as stack:
                try:
                    holders = [open_stuck(srv, stack, arch_path) for _ in range(8)]
                except AssertionError:
                    return False
                for sc, _ in holders:
                    sc.abort_rst()
                return True

        _until(all_recovered, "all 8 transfer places recovered after mass abort", 5.0)
        with srv.connect() as c:
            same(c.ask_bytes(piece_path), p_small, "final piece ok")

    _assert_no_leaks(srv.log(), [sha_big, sha_pbig, sha_small])


def c_beside_stuck_readers(env: Env) -> None:
    """Both bundle routes succeed beside 8 and 16 stuck collection/entry readers."""
    p0 = b"piece-beside-readers"
    a1, _, c1 = make_bundle([("M.lean", b"ok")], entry_id="alpha", revision=1, pieces_bytes=[p0])
    sha_a1, sha_p0 = ref.sha256_hex(a1), ref.sha256_hex(p0)
    state, _, _ = seed_store(env, [EntrySpec("alpha", 1, a1, sum(len(x) for _, x in c1))])
    put_piece(state, sha_p0, p0)

    arch_path = f"/v1/bundles/{sha_a1}".encode()
    piece_path = f"/v1/bundles/{sha_a1}/pieces/{sha_p0}".encode()

    with run_server(env, state) as srv, ExitStack() as stack:
        readers: list[HttpClient] = []
        # First 8 stuck collection readers (paused behind Expect: 100-continue)
        for _ in range(8):
            rc = stack.enter_context(srv.connect())
            rc.send(_req(b"/v1/lookup", method=b"POST", length=16, expect=True))
            rc.interim()
            readers.append(rc)
        with srv.connect() as c:
            same(c.ask_bytes(arch_path), a1, "archive beside 8 stuck readers")
            same(c.ask_bytes(piece_path), p0, "piece beside 8 stuck readers")

        # Fill all 16 collection/entry reader places
        for _ in range(8):
            rc = stack.enter_context(srv.connect())
            rc.send(_req(b"/v1/lookup", method=b"POST", length=16, expect=True))
            rc.interim()
            readers.append(rc)
        with srv.connect() as c:
            c.ask_json(b"/v1/catalog", 503, "busy")
            same(c.ask_bytes(arch_path), a1, "archive beside 16 stuck readers")
            same(c.ask_bytes(piece_path), p0, "piece beside 16 stuck readers")

        # Cleanly end stuck readers
        for rc in readers:
            rc.sock.shutdown(socket.SHUT_WR)
            rc.end()

    _assert_no_leaks(srv.log(), [sha_a1, sha_p0])


def cases() -> Iterator[Case]:
    yield Case("c.archive-and-piece-routes", "C1/C2/C4", "both routes exact bytes, content-type, revisions, Range, shared piece", c_archive_and_piece_routes, server=True)
    yield Case("c.auth-query-routing", "C1/C2", "key/no-key/bad-key, queries, body mode, non-GET, route shapes", c_auth_query_routing, server=True)
    yield Case("c.unknown-captures", "C1", "bad hex, store non-archive blobs, other entry piece, orphan piece, archive-as-piece", c_unknown_captures, server=True)
    yield Case("c.damaged-pieces", "C2/C8", "missing, cut, empty, longer, digest, dir, link, fifo, unreadable -> 500 + damaged", c_damaged_pieces, server=True)
    yield Case("c.damaged-shard-link", "C2/C8", "pieces/XX shard symlink not followed -> 500 + damaged(piece, kind)", c_damaged_shard_link, server=True)
    yield Case("c.damaged-archive-form", "C1/C2/C8", "offered non-bundle archive: route 1 ok, route 2 -> 500 + damaged(archive, form)", c_damaged_archive_form, server=True)
    yield Case("c.room-transfers", "C2/C3/C7", "8 transfers + 9th 503, departed readers, full drain, second wave", c_room_transfers, server=True)
    yield Case("c.beside-stuck-readers", "C3/C7", "both bundle routes succeed beside 8 and 16 stuck collection readers", c_beside_stuck_readers, server=True)
