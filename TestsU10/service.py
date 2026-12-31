"""Loopback service, bounded lifetime, no implementation imports."""
from __future__ import annotations

import http.client
import json
import os
import signal
import socket
import subprocess
from collections.abc import Generator
from contextlib import contextmanager
from pathlib import Path
from typing import Any
from urllib.parse import urlsplit

from TestsU8.cases_c import CALLER, SRV_ENV, TOKEN
from TestsU10.common import J, canon, require, same, sha, until
from TestsU10.records import State

BODY = b"u10-raw-marker-1297: \x00\xff\r\n"
DEFAULT = "/v1/check/echo?spec=shape&revision=1"
SECOND = "/v1/check/echo?revision=2&spec=shape"
OCTETS = "application/octet-stream"


def check_status(status: int, value: J, expected: int, code: str) -> None:
    same(status, expected, f"HTTP {code} {str(value)[:130]}")
    if expected != 200:
        same(value.get("error"), code, "wire error")
        require(isinstance(value.get("detail"), str), "error without detail")


def private(events: list[J], body: bytes) -> None:
    text = canon(events)
    require(TOKEN not in text and TOKEN[19:] not in text, "key in events")
    require(sha(body).encode() not in text and b"u10-raw-marker" not in text, "body or digest in events")
    require(not any(e["event"] == "reply" or e.get("lost", 0) for e in events), "invalid reply or dropped event")


def log_answer(event: J, status: str, size: int) -> None:
    same((event["event"], event["route"], event["status"], event["body_bytes"], event["verification"]),
         ("request", "check", 200, size, status), "E6 request outcome")
    for k in ("program_ms", "certificate_ms", "at_ms", "us", "reply_bytes"):
        require(type(event.get(k)) is int and event[k] >= 0, "E6 missing numeric " + k + "; event=" + repr(event))
    same((event["caller_id"], event["credential_id"]), (CALLER, TOKEN[6:18].decode()), "granted actor in event")
    require(set(event) <= {"event", "at_ms", "us", "reply_bytes", "body_bytes", "verification", "program_ms",
                          "certificate_ms", "sent", "credential_id", "caller_id", "status", "code", "route", "lost"},
            "request event outside U7 C8 + E6")


class Server:
    def __init__(self, state: State, seconds: int, env: dict[str, str] | None, *, port: int = 0, track: bool = False):
        self.state = state
        home = state.ctx.home
        self.ready = home / "ready"
        self.output = home / "events.log"
        self.ready.unlink(missing_ok=True)
        # Let the workers make progress on a shared machine (normal Worker argv: nice -n 19 ...).
        shim = home / "shim"
        shim.mkdir(exist_ok=True)
        self.worker_log = shim / "workers"
        self.worker_log.unlink(missing_ok=True)
        trace = ""
        if track:
            # The startup may fail before Popen returns. Observe worker identities
            # before exec; a start time disambiguates a PID reused after exit.
            trace = '''if [[ " $* " == *" --worker "* ]]; then
    read -ra fields < "/proc/$$/stat"
    echo "$$ ${fields[21]}" >> "$(dirname "$0")/workers"
fi
'''
        (shim / "nice").write_text('#!/usr/bin/bash\nif [[ $1 == -n && $2 == 19 ]]; then shift 2; fi\n' + trace + 'exec "$@"\n')
        (shim / "nice").chmod(0o755)
        settings = dict(SRV_ENV, PATH=str(shim) + ":" + SRV_ENV["PATH"], U10_GUEST_MARKER="not-for-checkers")
        settings.update(env or {})
        if env and "PATH" in env:
            settings["PATH"] = str(shim) + ":" + env["PATH"]
        with self.output.open("wb") as log:
            self.proc = subprocess.Popen([state.ctx.fvapi, "serve", "--state", state.root, "--listen", f"127.0.0.1:{port}",
                                          "--certificate-seconds", str(seconds), "--ready-file", self.ready],
                                         stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=log, env=settings)
        self.port = 0

    def start(self) -> None:
        def ready() -> Any:
            require(self.proc.poll() is None, f"serve exited {self.proc.returncode}: {self.output.read_bytes()[-300:]!r}")
            try:
                return json.loads(self.ready.read_bytes())["url"]
            except (FileNotFoundError, ValueError):
                return None
        self.url = until(ready, "service readiness", 35)
        address = urlsplit(self.url)
        same(address.hostname, "127.0.0.1", "loopback")
        self.port = address.port or 0

    def connect(self) -> socket.socket:
        return socket.create_connection(("127.0.0.1", self.port), timeout=180)

    def reply(self, resp: http.client.HTTPResponse, expected: int, code: str = "", binary: bool = False) -> Any:
        raw = resp.read()
        same(resp.getheader("content-length"), str(len(raw)), "B6 length")
        same(resp.getheader("cache-control"), "no-store", "B6 no-store")
        is_bytes = binary and resp.status == 200
        same(resp.getheader("content-type"), OCTETS if is_bytes else "application/json", "B6 content type")
        if is_bytes:
            same(resp.status, expected, "binary route")
            return raw
        value = json.loads(raw)
        same(raw, canon(value), "U7 C3 response canonical")
        check_status(resp.status, value, expected, code)
        if expected == 503:
            same(resp.getheader("retry-after"), "1", "busy retry")
        if expected == 401:
            same(resp.getheader("www-authenticate"), 'Bearer realm="fvapi"', "challenge")
        return value

    def ask(self, path: str = DEFAULT, data: bytes = BODY, expected: int = 200, code: str = "", *,
            method: str = "POST", key: bytes | None = TOKEN, media: str | None = OCTETS,
            binary: bool = False) -> Any:
        headers: dict[str, str] = {}
        if media is not None:
            headers["Content-Type"] = media
        if key is not None:
            headers["Authorization"] = "Bearer " + key.decode()
        conn = http.client.HTTPConnection("127.0.0.1", self.port, timeout=180)
        try:
            conn.request(method, path, data, headers)
            return self.reply(conn.getresponse(), expected, code, binary)
        finally:
            conn.close()

    def get(self, path: str, status: int = 200) -> Any:
        return self.ask(path, b"", status, {200: "", 404: "unknown_bundle", 500: "internal"}[status], method="GET", binary=True)

    def events(self, what: str = "") -> list[J]:
        data = self.output.read_bytes().split(b"\n")[:-1]
        parsed = [json.loads(x) for x in data]
        return [e for e in parsed if not what or e["event"] == what]

    def stop(self) -> None:
        if self.proc.poll() is None:
            self.proc.send_signal(signal.SIGTERM)
        try:
            same(self.proc.wait(timeout=35), 0, f"serve orderly stop; events={self.output.read_bytes()[-370:]!r}")
        finally:
            if self.proc.poll() is None:
                self.proc.kill()
                self.proc.wait(timeout=10)
        if self.port:
            with socket.socket() as sock:
                require(sock.connect_ex(("127.0.0.1", self.port)) != 0, "listener after stop")
            private(self.events(), BODY)


@contextmanager
def serving(state: State, seconds: int = 0, env: dict[str, str] | None = None) -> Generator[Server]:
    server = Server(state, seconds, env)
    try:
        server.start()
        yield server
    finally:
        if server.port or server.proc.poll() is None:
            server.stop()


def descendants(srv: Server, role: str) -> list[int]:
    """Only processes descended from our Popen; select a documented fvapi role by exact argv item."""
    seen: set[int] = set()
    todo = [srv.proc.pid]
    result: list[int] = []
    while todo:
        pid = todo.pop()
        if pid in seen:
            continue
        seen.add(pid)
        home = Path(f"/proc/{pid}")
        try:
            for t in (home / "task").iterdir():
                todo.extend(int(p) for p in (t / "children").read_text().split())
            argv = (home / "cmdline").read_bytes().split(b"\x00")
            if role.encode() in argv and Path(os.fsdecode(argv[0])).name == "fvapi":
                result.append(pid)
        except (ProcessLookupError, FileNotFoundError):
            continue
    return result
