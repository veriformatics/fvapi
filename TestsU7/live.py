"""Wire client + process boundary. Every operation targets this trial's private state."""
from __future__ import annotations

import json
import os
import re
import select
import signal
import socket
import subprocess
import time
from collections.abc import Callable, Generator
from contextlib import contextmanager
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from TestsU3B import oracle as wire
from TestsU7.event_schema import exact
from TestsU7.machine import check, same
from TestsU7.reference import CONTINUE, CR, END, J, canonical, keyfile, read_key, reply

TOKEN = b'fvapi_' + b'0123456789ab_' + b'deadbeef' * 8
SECOND = b'fvapi_' + b'abcdef012345_' + b'cafe' * 16
CALLER = 'a' * 32
STORE = 'b' * 32
HEALTH = b'/v1/health'
ME = b'/v1/me'
LOOKUP = b'/v1/lookup'
MATCHES = LOOKUP + b'/matches'
CATALOG = b'/v1/catalog'
ENTRY = b'/v1/entries/'
ROUTES = {(b'GET', HEALTH): 'health', (b'GET', ME): 'me', (b'GET', MATCHES): 'matches',
          (b'GET', CATALOG): 'catalog', (b'POST', LOOKUP): 'lookup'}
EXIT_WAIT = 60  # Harness wait: strace follows workers beyond the server's exit.
ENV = dict(os.environ, LEAN_NUM_THREADS='2', MIMALLOC_PURGE_DELAY='0',
           MIMALLOC_PAGE_RECLAIM_ON_FREE='-1', MIMALLOC_ALLOW_THP='0')
ENV.pop('NOTIFY_SOCKET', None)


def route_of(method: bytes, target: bytes) -> str:
    path = target.partition(b'?')[0]
    if method == b'GET' and path.startswith(ENTRY) and path != ENTRY and b'/' not in path[len(ENTRY):]:
        return 'entry'
    return ROUTES.get((method, path), '')


def request(path: bytes = ME, *, method: bytes | None = None, key: bytes | None = TOKEN,
            fields: tuple[bytes, ...] = (), body: bytes = b'', length: int | None = None,
            expect: bool = False, close: bool = False) -> bytes:
    verb = method or (b'POST' if path.partition(b'?')[0] == LOOKUP else b'GET')
    lines = [verb + b' ' + path + b' HTTP/1.1', b'Host: localhost', *fields]
    if key is not None:
        lines.append(b'Authorization: Bearer ' + key)
    if body or length is not None:
        lines.append(b'Content-Length: %d' % (len(body) if length is None else length))
    if expect:
        lines.append(b'Expect: 100-continue')
    if close:
        lines.append(b'Connection: close')
    return CR.join(lines) + END + body


class Client:
    def __init__(self, sock: socket.socket, wait: float = 6):
        self.sock = sock
        self.sock.settimeout(wait)
        self.buf = bytearray()

    def __enter__(self) -> Client:
        return self

    def __exit__(self, *exc: Any) -> None:
        self.sock.close()

    def send(self, data: bytes) -> None:
        self.sock.sendall(data)

    def read(self, n: int) -> bytes:
        while len(self.buf) < n:
            part = self.sock.recv(65536)
            check(part, f'B6 EOF after {len(self.buf)} of {n} bytes')
            self.buf.extend(part)
        out = bytes(self.buf[:n])
        del self.buf[:n]
        return out

    def quiet(self, wait: float = 0.1) -> None:
        check(not self.buf and not select.select([self.sock], [], [], wait)[0], 'response before verdict or place')

    def end(self) -> None:
        check(not self.buf and self.sock.recv(1) == b'', 'B7: expected EOF; extra reply bytes')

    def interim(self) -> None:
        same(self.read(len(CONTINUE)), CONTINUE, 'B5 interim')

    def receive(self, status: int, route: str = '', code: str = '', *, close: bool = False,
                head: bool = False) -> J:
        header = bytearray()
        while not header.endswith(END) and len(header) < 1024:
            header.extend(self.read(1))
        check(header.endswith(END), 'B6 unterminated response head')
        first = header.split(CR)[0]
        same(bytes(first.split(b' ')[1]), str(status).encode(), f'B6 status: {first!r}')
        if head:
            same(bytes(header), reply(status, b'', True, close), 'B6 HEAD')
            return {}
        m = re.search(rb'\r\ncontent-length: ([0-9]+)\r\n', header)
        assert m, f'B6 no length: {header[:160]!r}'
        size = int(m[1])
        check(0 < size <= 4194304, f'C7 response body size {size}')
        body = self.read(size)
        same(bytes(header) + body, reply(status, body, False, close), 'B6 bytes')
        if route:
            result = wire.response(route, status, body)
            check('ok' in result, f'C3 client did not accept {route}/{status}: {result!r}, {body[:160]!r}')
        j = wire.decode(body)
        check(isinstance(j, dict), 'response object')
        same(body, canonical(j), 'J4 response')
        if code:
            same(j.get('error'), code, f'C2 {route}/{status}')
            check(isinstance(j.get('detail'), str) and len(j['detail'].encode()) <= 4096, 'error detail')
        elif status == 200:
            check('error' not in j, '200 with error')
        return j

    def ask(self, path: bytes = ME, status: int = 200, code: str = '', **kwargs: Any) -> J:
        req = request(path, **kwargs)
        method = req.partition(b' ')[0]
        self.send(req)
        return self.receive(status, route_of(method, path), code, close=kwargs.get('close', False) or (
            kwargs.get('length', 0) > 0 and not kwargs.get('body')), head=method == b'HEAD')


@dataclass(frozen=True)
class Run:
    exe: Path
    home: Path

    @property
    def state(self) -> Path:
        return self.home / 'state'

    @property
    def keys(self) -> Path:
        return self.state / 'keys.json'

    def install(self, key: bytes = TOKEN) -> J:
        j = read_key(self.keys.read_bytes())
        assert j
        self.keys.write_bytes(keyfile(key, j['caller_id'], j['store_id']))
        return j

    def init(self) -> J:
        p = subprocess.run([self.exe, 'admin', 'init', '--state', self.state], env=ENV,
                           capture_output=True, timeout=15)
        same(p.returncode, 0, f'A3 setup: {p.stderr[:160]!r}')
        return self.install()


@dataclass(frozen=True)
class Case:
    name: str
    clause: str
    why: str
    fn: Callable[[Run], None]
    slow: bool = False


def until(test: Callable[[], Any], why: str, limit: float = 6) -> Any:
    deadline = time.monotonic() + limit
    while time.monotonic() < deadline:
        found = test()
        if found:
            return found
        time.sleep(.006)
    raise AssertionError('timeout: ' + why)


def lines(text: bytes) -> list[J]:
    if text:
        check(text.endswith(b'\n'), 'C8 incomplete JSON line')
    rows = [wire.decode(line) for line in text.splitlines()]
    exact(rows, TOKEN[19:], SECOND[19:])
    return rows


class Server:
    def __init__(self, run: Run, *, events: Path | None = None, listen: str = '',
                 stderr: int | None = None, trace: tuple[str, ...] = (),
                 settings: dict[str, str] | None = None):
        self.run = run
        self.ready = run.home / 'ready'
        self.output = run.home / 'stderr'
        self.events = events or self.output
        self.notify = socket.socket(socket.AF_UNIX, socket.SOCK_DGRAM)
        self.notify.settimeout(6)
        # Linux abstract name avoids the pathname limit and stale files.
        name = 'u7-' + os.urandom(12).hex()
        self.notify.bind('\0' + name)
        env = dict(ENV, NOTIFY_SOCKET='@' + name)
        if settings:
            env.update(settings)
        args = [str(run.exe), 'serve', '--ready-file', str(self.ready), '--state', str(run.state)]
        if listen:
            args.extend(['--listen', listen])
        if events:
            args.extend(['--events', str(events)])
        with self.output.open('wb') as err:
            self.proc = subprocess.Popen([*trace, *args], stdout=subprocess.PIPE, stdin=subprocess.DEVNULL,
                                         stderr=err if stderr is None else stderr, env=env)
        self.trace = trace
        self.port = 0

    def pid(self) -> int:
        if not self.trace:
            return self.proc.pid
        pid = self.proc.pid
        children = Path(f'/proc/{pid}/task/{pid}/children')
        return int(until(lambda: children.read_text().strip(), 'traced process').split()[0])

    def signal(self, sig: int = signal.SIGTERM) -> None:
        os.kill(self.pid(), sig)

    def started(self) -> Server:
        def test() -> J | None:
            if self.proc.poll() is not None:
                raise AssertionError(f'C9 exit {self.proc.returncode} before ready: {self.output.read_bytes()[:300]!r}')
            if self.ready.is_file():
                try:
                    return json.loads(self.ready.read_bytes())
                except ValueError:
                    pass
            return None
        ready = until(test, 'C9 ready file', 20)
        same(set(ready), {'url'}, 'C9 ready members')
        m = re.fullmatch(r'http://127\.0\.0\.1:([0-9]+)/?', ready['url'])
        assert m, 'C9 expected loopback URL'
        self.port = int(m[1])
        check(1 <= self.port <= 65535, 'C9 port')
        same(self.notify.recv(1024), b'READY=1', 'C9 notify')
        return self

    def connect(self, *, wait: float = 6, window: int = 0) -> Client:
        sock = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
        sock.settimeout(wait)
        sock.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
        if window:
            sock.setsockopt(socket.SOL_SOCKET, socket.SO_RCVBUF, window)
        try:
            sock.connect(('127.0.0.1', self.port))
        except Exception:
            sock.close()
            raise
        return Client(sock, wait)

    def exit(self, rc: int = 0, timeout: float = EXIT_WAIT) -> None:
        code = self.proc.wait(timeout=timeout)
        same(code, rc, f'C9 exit: {self.output.read_bytes()[-260:]!r}')
        check(not self.ready.exists(), 'C9 ready file left at exit')
        if self.port:
            with socket.socket() as s:
                check(s.connect_ex(('127.0.0.1', self.port)) != 0, 'listener after exit')

    def stop(self) -> None:
        self.signal()
        self.exit()

    def log(self) -> list[J]:
        return lines(self.events.read_bytes())

    def cleanup(self) -> None:
        try:
            if self.proc.poll() is None:
                try:
                    self.signal(signal.SIGKILL)
                except (ProcessLookupError, FileNotFoundError):
                    pass
                self.proc.wait(timeout=EXIT_WAIT)
        finally:
            self.notify.close()
            if self.proc.stdout:
                self.proc.stdout.close()


@contextmanager
def launch(run: Run, *, init: bool = True, start: bool = True, **kwargs: Any) -> Generator[Server, None, None]:
    if init:
        run.init()
    server = Server(run, **kwargs)
    try:
        if start:
            server.started()
        yield server
        if server.proc.poll() is None:
            server.stop()
    finally:
        server.cleanup()
