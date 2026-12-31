"""Scripted HTTP service. Only synthetic tools see the synthetic challenge format."""
from __future__ import annotations

import json
import shutil
import subprocess
import threading
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from typing import Any
from urllib.parse import parse_qsl, urlsplit

from TestsU9.tools import TEST_KEY, make_clean_env, make_synthetic_prefix, write_exec, write_key_file
from TestsU10.common import AXIOMS, KERNEL, Context, J, canon, require, same, sha
from TestsU10.fixture import SPEC, Bundle, chunks, manifest
from TestsU10.service import BODY, OCTETS

CERT = b"synthetic certificate\n"
EXPORT = b"synthetic checker export\n"
CHALLENGE = b"independent synthetic challenge\n"
VERIFY = ("--verify",)
REQUIRE = ("--require-certificate",)

# The synthetic helper validates its own invocation, not the client's outcome.
HELPER_SCRIPT = r'''#!/usr/bin/env -S python3 -I -B
import hashlib, json, sys
from pathlib import Path
root = Path(__file__).parent.parent
if sys.argv[1:] == ["--release"]:
    print(root / "lean-prefix")
    sys.exit(0)
assert sys.argv[1] == "--certificate" and len(sys.argv) == 3
run = Path(sys.argv[2])
def canon(x):
    return json.dumps(x, sort_keys=True, ensure_ascii=False, separators=(",", ":")).replace("\x7f", "\\u007f") + "\n"
line = sys.stdin.buffer.readline()
q = json.loads(line)
assert line == canon(q).encode()
for key in ("certificate", "export"):
    q[key] = hashlib.sha256(Path(q[key]).read_bytes()).hexdigest()
q["input_sha256"] = hashlib.sha256((run / "input").read_bytes()).hexdigest()
with (root / "helper-log").open("a") as f:
    f.write(canon(q))
mode = (root / "mode").read_text()
if mode == "silent":
    sys.exit(0)
if mode == "challenge_failed":
    print(canon(dict(cause=mode, detail="synthetic challenge")), end="")
    sys.exit(1)
axs = [name for name in q["axioms"] if name in ["Classical.choice", "propext", "Quot.sound"]]
name = "FvapiCertificate.answer"
canary = "fvapi.canary"
for f,t in [("challenge",name), ("canary",canary)]:
    (run/f).write_bytes(b"independent synthetic challenge\n" if f == "challenge" else b"synthetic canary\n")
    cfg = dict(challenge_module="Challenge", solution_module="Solution", definition_names=[], permitted_axioms=axs, theorem_names=[t])
    if mode == f:
        cfg["theorem_names"] = ["Other.statement"]
    (run/(f+".json")).write_text(canon(cfg))
print(canon(dict(theorem=name, canary=canary, package_modules=[], permitted_axioms=axs)), end="")
if mode == "two":
    print("{}")
'''


def failure(error: str, text: str = "synthetic error") -> bytes:
    return canon({"error": error, "detail": text})


class Mock:
    def __init__(self, ctx: Context, *, synth: bool = False, real: bool = False, timeout: int = 10000):
        self.home = ctx.home
        self.binary = ctx.fvapi
        self.key = write_key_file(self.home / "key")
        self.file = self.home / "input"
        self.cache = self.home / "cache"
        self.mode = self.home / "mode"
        self.helper_log = self.home / "helper-log"
        self.mode.write_text("pass")
        self.tools = None
        self.queries: list[tuple[str, str, bytes, str | None, bool]] = []
        self.posts: list[tuple[int, bytes]] = []
        self.objects: dict[str, tuple[int, bytes]] = {}
        self.trace: list[tuple[str, str, bytes, str | None, bool]] = []
        host = self

        class Handler(BaseHTTPRequestHandler):
            protocol_version = "HTTP/1.1"

            def send_answer(self) -> None:
                data = self.rfile.read(int(self.headers.get("Content-Length", "0")))
                host.queries.append((self.command, self.path, data, self.headers.get("Content-Type"),
                                     self.headers.get("Authorization") == "Bearer " + TEST_KEY))
                if self.command == "POST" and host.posts:
                    status, raw = host.posts.pop(0)
                else:
                    status, raw = host.objects.get(self.path, (404, failure("unknown_bundle")))
                if status == 0:
                    self.close_connection = True
                    return
                try:
                    self.send_response(status)
                    self.send_header("Content-Type", OCTETS if self.command == "GET" and status == 200 else "application/json")
                    self.send_header("Content-Length", str(len(raw)))
                    self.send_header("Connection", "close")
                    self.end_headers()
                    self.wfile.write(raw)
                except (ConnectionResetError, BrokenPipeError):
                    pass  # curl stopped at its bound

            do_GET = do_POST = send_answer

            def log_message(self, format: str, *args: Any) -> None:
                pass

        self.data = BODY
        self.bundle = Bundle.make(manifest(EXPORT), EXPORT)
        self.cert = CERT
        self.cert_path = ""
        self.pieces: list[str] = []
        self.wire: J = {}
        if synth:
            self.tools = make_synthetic_prefix(self.home, timeout_ms=timeout)
            self.binary = self.home / "bin" / "fvapi"
            self.binary.parent.mkdir()
            shutil.copy2(ctx.fvapi, self.binary)
            write_exec(self.binary.with_name("fvapi-digest"), HELPER_SCRIPT)
        self.http = ThreadingHTTPServer(("127.0.0.1", 0), Handler)
        self.thread = threading.Thread(target=self.http.serve_forever, args=(0.025,))
        self.url = f"http://127.0.0.1:{self.http.server_port}"
        self.env = make_clean_env(self.home, url=self.url, key_file=self.key, cache_dir=self.cache,
                                  profile_file=self.tools.profile_path if self.tools else None,
                                  sysroot=self.tools.prefix if self.tools else None,
                                  home_dir=Path.home() if real else None)
        self.env["LEAN_NUM_THREADS"] = "2"

    def __enter__(self) -> Mock:
        self.thread.start()
        return self

    def __exit__(self, *exc: Any) -> None:
        self.http.shutdown()
        self.thread.join()
        self.http.server_close()

    def stage(self, *, data: bytes = BODY, verdict: str = "accept", output: Any = None,
              status: str = KERNEL, coverage: str = "full", doc: J | None = None,
              export: bytes = EXPORT, cert: bytes = CERT, warm: bool = False) -> J:
        if not warm and self.cache.exists():
            shutil.rmtree(self.cache)
        self.data = data
        self.file.write_bytes(data)
        self.bundle = Bundle.make(doc or manifest(export, coverage=coverage), export)
        self.cert = cert
        self.cert_path = "/v1/bundles/" + sha(cert)
        archive = self.bundle.ref["path"]
        self.objects = {archive: (200, self.bundle.archive), self.cert_path: (200, cert)}
        self.pieces = []
        for piece in chunks(export):
            path = archive + "/pieces/" + sha(piece)
            self.pieces.append(path)
            self.objects[path] = (200, piece)
        self.wire = self.bundle.reply(data, output, verdict, status, sha(cert))
        self.posts.clear()
        self.queries.clear()
        self.helper_log.unlink(missing_ok=True)
        if self.tools is not None:
            self.tools.clear_traces()
            self.tools.set_kernels(solution_sha256=sha(cert))
        return self.wire

    def invoke(self, flags: tuple[str, ...] = (), *, args: list[str] | None = None, plain: bool = False,
               answer: tuple[int, bytes] | None = None) -> tuple[int, Any]:
        self.posts.append(answer or (200, canon(self.wire)))
        params = args if args is not None else ["echo", str(self.file), "--spec", SPEC, "--revision", "1"]
        argv = [str(self.binary), *([] if plain else ["--json"]), "check", *params, *flags]
        proc = subprocess.run(argv, env=self.env, cwd=self.home, capture_output=True, timeout=450)
        self.trace = self.queries.copy()
        self.queries.clear()
        self.posts.clear()
        require(TEST_KEY.encode() not in proc.stdout + proc.stderr, "key in output")
        run = self.cache / "run"
        require(not run.is_dir() or not any(run.iterdir()), "run directory left behind")
        if plain:
            return proc.returncode, proc.stdout.decode()
        require(proc.stdout.count(b"\n") == 1 and proc.stdout.endswith(b"\n"),
                f"--json object + LF, rc={proc.returncode}")
        record = json.loads(proc.stdout)
        require(isinstance(record, dict), "--json result not object")
        return proc.returncode, record

    def exchanged(self, *, posts: int = 1, gets: list[str] | None = None) -> None:
        require(all(q[4] for q in self.trace), "request without key")
        actual = [(m, path) for m, path, *_ in self.trace]
        same([m for m, _ in actual[:posts]], ["POST"]*posts, "G1 request count")
        for _, path, data, media, _ in self.trace[:posts]:
            u = urlsplit(path)
            same(u.path, "/v1/check/echo", "G1 entry")
            same(sorted(parse_qsl(u.query)), [("revision", "1"), ("spec", SPEC)], "G1 query")
            same(data, self.data, "G1 checker bytes")
            same(media, OCTETS, "G1 content type")
        same(sorted(actual[posts:]), sorted(("GET", path) for path in (gets or [])), "G3 GETs by name exactly once")
        require(all(not q[2] for q in self.trace[posts:]), "body sent on GET")

    def all_gets(self) -> list[str]:
        return [self.bundle.ref["path"], *self.pieces, self.cert_path]

    def helper(self, axioms: list[str] = AXIOMS) -> None:
        assert self.tools is not None
        require(self.helper_log.exists(), "C1 helper not asked")
        rows = self.helper_log.read_bytes().splitlines()
        same(len(rows), 1, "C1 helper count")
        q = json.loads(rows[0])
        same(sorted(q.pop("axioms")), sorted(axioms), "caller-held axioms")
        same(sorted(q.pop("targets")), sorted(self.tools.profile["comparator"]["targets"]), "fixed targets")
        same(q, {"input_sha256": sha(self.data), "declaration": self.bundle.doc["entry"]["checker"]["declaration"],
                 "output": self.wire["output"], "verdict": self.wire["verdict"], "export": sha(self.bundle.export),
                 "certificate": sha(self.cert)}, "C1 challenge inputs, verdict, checker, exports")
