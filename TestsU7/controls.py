"""Sensitivity controls. First exercise the unchanged substitute, then one planted fault."""
from __future__ import annotations

import random
import socket
import tempfile
import threading
from collections.abc import Generator, Iterator
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
from pathlib import Path

from TestsU3B import oracle as wire
from TestsU7 import capacity, events, life, machine, routes
from TestsU7.live import CALLER, LOOKUP, STORE, TOKEN, Client, Run, request
from TestsU7.machine import Stream, same
from TestsU7.reference import CONTINUE, END, J, canonical, keyfile, parse, reply, split, values

MACHINE = ('cut', 'two-hosts', 'signed-length', 'two-lengths', 'transfer', 'premature', 'no-continue',
           'retain-body', 'ignore-close', 'reuse-refusal', 'head-body', 'echo')
LIVE = {'premature': 'routes.early', 'signed-length': 'http.length-plus', 'echo': 'http.minimal',
        'cached': 'access.replace', 'leak': 'room.places', 'content': 'events.content',
        'two-401': 'access.fields', 'order': 'routes.order', 'drop': 'stop.body',
        'wrong-me': 'access.fields', 'unchecked': 'access.fields'}


def witness(suite: Iterator[tuple[str, Stream]], wrong: str) -> str:
    for name, s in suite:
        if machine.transcript(s)[1] != machine.transcript(s, wrong)[1]:
            return name
    raise AssertionError('undetected machine variant: ' + wrong)


class Substitute:
    """Only the routes exercised here. Real loopback sockets, synthetic state, no child."""
    def __init__(self, root: Path, plant: str):
        self.plant = plant
        self.run = Run(Path('unused'), root)
        self.run.state.mkdir()
        self.original = keyfile(TOKEN, CALLER, STORE)
        self.run.keys.write_bytes(self.original)
        self.origin = dict(caller_id=CALLER, store_id=STORE)
        self.stop = threading.Event()
        self.lock = threading.Lock()
        self.n = self.large = 0
        self.events: list[J] = []
        self.jobs = ThreadPoolExecutor(20)
        self.listener = socket.socket()
        self.listener.bind(('127.0.0.1', 0))
        self.listener.listen()

    def connect(self, *, wait: float = 6, window: int = 0) -> Client:
        sock = socket.create_connection(self.listener.getsockname(), timeout=2)
        channel, _ = self.listener.accept()
        self.jobs.submit(self.serve, channel)
        return Client(sock, min(wait, 1.5))

    def close(self) -> None:
        self.listener.close()
        self.jobs.shutdown()

    @contextmanager
    def room(self, reader: bool, big: bool) -> Generator[bool, None, None]:
        with self.lock:
            ok = (not reader or self.n < 16) and (not big or self.large < 4)
            if ok:
                self.n += reader
                self.large += big
        try:
            yield ok
        finally:
            if ok and self.plant != 'leak':
                with self.lock:
                    self.n -= reader
                    self.large -= big

    def serve(self, channel: socket.socket) -> None:
        with channel:
            channel.settimeout(2)
            try:
                self.exchange(channel)
            except (ConnectionError, TimeoutError):
                pass

    def exchange(self, channel: socket.socket) -> None:
        data = b''
        while True:
            h, rest = split(data)
            if h is None:
                got = channel.recv(65536)
                if not got:
                    return
                data += got
                continue
            if h == 400 and self.plant == 'signed-length':
                h = parse(data.partition(END)[0] + END, self.plant) or 400
            if isinstance(h, int):
                body = dict(detail='', error='malformed' if h == 400 else 'too_large')
                channel.sendall(reply(h, canonical(body), False, True))
                return
            data = rest
            text = self.original if self.plant == 'cached' else self.run.keys.read_bytes()
            status, code, route = routes.verdict(h, text, self.origin)
            if self.plant == 'order' and status == 401 and not route:
                status, code = 404, 'unknown_route'
            reader = not status and route in ('catalog', 'entry', 'matches', 'lookup')
            with self.room(reader, reader and h.length > 65536) as ok:
                if not ok:
                    status, code = 503, 'busy'
                close = bool(status and h.length) or h.member(b'connection', b'close')
                if self.plant == 'premature' and status and h.length:
                    channel.sendall(CONTINUE)
                if not status:
                    if h.length and h.member(b'expect', b'100-continue'):
                        channel.sendall(CONTINUE)
                    while len(data) < h.length:
                        got = channel.recv(65536)
                        if not got:
                            return
                        data += got
                    body_bytes, data = data[:h.length], data[h.length:]
                    d = wire.request(route, h.target.partition(b'?')[2].decode(), body_bytes)
                    status, code = d.get('status', 200), d.get('error', '')
                detail = 'other' if self.plant == 'two-401' and status == 401 and values(h.fields, b'authorization') else ''
                body: J = dict(error=code, detail=detail)
                if status == 200:
                    if route == 'me':
                        body = dict(caller_id='other' if self.plant == 'wrong-me' else CALLER)
                        if self.plant == 'unchecked':
                            body = dict(caller_id=0)
                    elif route == 'catalog':
                        body = dict(catalog_revision=0, entries=[])
                    else:
                        body = dict(status='ok', version='v', toolchain='t', profile='sha256:' + 'a' * 64, catalog_revision=0)
                event: J = dict(event='request', at_ms=1, body_bytes=h.length, reply_bytes=len(canonical(body)),
                                sent=True, status=status, code=code or 'ok', us=1)
                if self.plant == 'content':
                    event['route'] = h.target.decode()
                self.events.append(event)
                close |= self.stop.is_set()
                if self.plant == 'drop' and self.stop.is_set():
                    return
                extra = b'x-path: ' + h.target if self.plant == 'echo' else b''
                channel.sendall(reply(status, canonical(body), h.method == b'HEAD', close, extra))
                if close:
                    return


def scenario(s: Substitute, name: str, generated: bool) -> None:
    # For stream plants exercise both the named probe and a random full-stream
    # exchange. Lifecycle and file plants additionally need the active fixture.
    if generated:
        if name == 'two-401':
            with s.connect() as c:
                a = c.ask(key=None, status=401, code='unauthorized')
                b = c.ask(key=random.Random(12).randbytes(20).hex().encode(), status=401, code='unauthorized')
                same(a, b, 'A5 one generated 401')
            return
        if name == 'content':
            marker = random.Random(12).randbytes(8).hex().encode()
            with s.connect() as c:
                c.ask(b'/' + marker, 404, 'unknown_route')
                events.exact(s.events, marker)
            return
        if name in ('wrong-me', 'unchecked'):
            stream = Stream(request(key=TOKEN), (random.Random(12).randrange(1, 90),))
        elif name == 'signed-length':
            stream = next(stream for n, stream in machine.generated(7081, 32) if n == 'gen.stream-001-spoiled')
        elif name == 'echo':
            stream = next(stream for n, stream in machine.generated(7081, 32) if n == 'gen.stream-000-valid')
        else:
            rng = random.Random(7081)
            raw = request(LOOKUP if name == 'premature' else b'/unknown', key=None, body=rng.randbytes(7), expect=True)
            stream = Stream(raw, (rng.randrange(1, len(raw)),))
        with s.connect() as c:
            routes.tcp(c, stream, random.Random(300), s.original, s.origin)
        return
    if name == 'leak':
        capacity.admission(s)
        return
    with s.connect() as c:
        if name == 'cached':
            routes.swap(s.run, c)
        elif name in ('two-401', 'wrong-me', 'unchecked'):
            routes.check_auth(c, s.original, s.origin)
        elif name == 'order':
            routes.order(c)
        elif name == 'drop':
            life.pending(c)
            s.stop.set()
            life.finish(c)
        elif name == 'content':
            c.ask(b'/' + events.MARKER, 404, 'unknown_route')
            events.exact(s.events, events.MARKER)
        elif name == 'premature':
            routes.early(c, LOOKUP, None, 1, 401, 'unauthorized')
        else:
            raw = machine.GET if name == 'echo' else machine.BASE + b'Content-Length:+4' + END + b'data'
            routes.tcp(c, Stream(raw), random.Random(12), s.original, s.origin)


def exercise(what: str, plant: bool, generated: bool) -> None:
    with tempfile.TemporaryDirectory() as tmp:
        s = Substitute(Path(tmp), what if plant else '')
        try:
            scenario(s, what, generated)
        finally:
            s.close()


def verify() -> int:
    for wrong in MACHINE:
        fixed = witness(((n, s) for n, _, _, s in machine.named()), wrong)
        generated = witness(machine.generated(7081, 32), wrong)
        print('caught F', wrong, fixed, generated)
    for name, fixed in LIVE.items():
        n = 2 if name in ('premature', 'signed-length', 'echo', 'order', 'wrong-me', 'unchecked', 'two-401', 'content') else 1
        for index in range(n):
            exercise(name, False, bool(index))
            try:
                exercise(name, True, bool(index))
            except AssertionError:
                continue
            raise AssertionError('undetected live variant: ' + name)
        print('caught TCP', name, fixed, '+ generated' if n == 2 else '')
    same(len(MACHINE) + len(LIVE), 23, 'plant count')
    return len(MACHINE) + len(LIVE)
