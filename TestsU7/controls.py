"""Sensitivity controls. First exercise the unchanged substitute, then one planted fault."""
from __future__ import annotations

import random
import socket
import tempfile
import threading
from collections.abc import Generator, Iterator
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
from itertools import product
from pathlib import Path

from TestsU3B import oracle as wire
from TestsU7 import capacity, events, life, machine, routes
from TestsU7.live import CALLER, LOOKUP, STORE, TOKEN, Client, Run, lines, request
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
                if code == 'unknown_route':
                    event.update(caller_id=CALLER, credential_id=TOKEN[6:18].decode())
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


def event_controls() -> int:
    """C8 sensitivity: a good line first, then one independent change."""
    start: J = dict(event='start', at_ms=0, version='v')
    yes: J = dict(event='certificates', at_ms=1, usable=True, causes=[])
    no: J = dict(yes, usable=False, causes=['tool_missing'])
    refusal: J = dict(event='certificate', at_ms=1, why='refused', causes=['kernel_rejected'])
    fallback: J = dict(refusal, why='late', causes=['late'])
    worker: J = dict(event='worker', at_ms=1, why='lost')
    checker: J = dict(event='checker', at_ms=1, why='signal')
    damaged: J = dict(event='damaged', at_ms=1, what='certificate', why='digest')
    failed: J = dict(event='failed', at_ms=1, what='workers')
    answer: J = dict(event='request', at_ms=1, route='check', caller_id=CALLER, credential_id='0123456789ab',
                     body_bytes=2, reply_bytes=12, us=1, sent=True, status=200, code='ok',
                     verification='kernel_certificate', program_ms=0, certificate_ms=2**53 - 1)
    normal: list[J] = [start, dict(event='listening', at_ms=1, port=80), dict(event='ready', at_ms=1, ms=1),
                       dict(event='stopping', at_ms=1), dict(event='stopped', at_ms=1, cut=0)]
    caught = 0

    def read(rows: list[J]) -> list[J]:
        return lines(b''.join(canonical(e) + b'\n' for e in rows))

    def reject(rows: list[J], why: str, *, saturation: bool = False) -> None:
        nonlocal caught
        try:
            parsed = read(rows)
            if saturation:
                events.lost_counts(parsed, 4)
        except (AssertionError, wire.JsonFailure):
            caught += 1
            return
        raise AssertionError('undetected C8 variant: ' + why)

    for row, changes in (
        (yes, [dict(usable=1), dict(causes=[1]), dict(causes=['lost'])]),
        (no, [dict(causes=[]), dict(causes='lost'), dict(causes=[events.MARKER.decode()])]),
        (refusal, [dict(why='late'), dict(causes=['late']), dict(causes=[None])]),
        (fallback, [dict(why=1), dict(causes=[]), dict(causes=['late', 'forbidden_axiom'])]),
        (worker, [dict(why=False), dict(why=''), dict(why=events.MARKER.decode())]),
        (checker, [dict(why='exit'), dict(why=1)]),
        (damaged, [dict(what='file'), dict(why='checksum'), dict(why=[])]),
        (failed, [dict(what='worker'), dict(errno=True), dict(error={'tag': 'closed', 'extra': 1})]),
        (answer, [dict(route='checks'), dict(route='lookup'), dict(verification='accepted'), dict(status=True),
                  dict(program_ms=False), dict(certificate_ms=-1), dict(program_ms=2**53), dict(code='done')]),
    ):
        read([start, row])
        for field in row:
            reject([start, {k: v for k, v in row.items() if k != field}], row['event'] + ' missing ' + field)
        reject([start, dict(row, extra=0)], row['event'] + ' extra')
        for change in changes:
            reject([start, {**row, **change}], row['event'] + ' ' + str(change))
    for why in ('missing', 'time', 'signal', 'status', 'output', 'sandbox'):
        read([start, dict(checker, why=why)])
    for what in ('archive', 'piece', 'certificate'):
        for why in ('missing', 'kind', 'io', 'size', 'digest', 'form'):
            read([start, dict(damaged, what=what, why=why)])
    for cause in ('kernel_rejected', 'forbidden_axiom', 'challenge_mismatch'):
        read([start, dict(refusal, causes=['late', cause]), dict(answer, verification='failed')])
    read([start, dict(fallback, why='certificate_damaged', causes=['certificate_damaged']),
          dict(answer, verification='compiled_evaluation')])
    read([start, worker, worker])
    reject([start, worker, worker, worker], 'third worker')
    reject([start, dict(yes, event='unknown')], 'unknown kind')
    for row in (yes, no, refusal, fallback, worker, checker, damaged):
        reject([row, *normal], 'before start')
        for end in (normal[-1], failed, dict(event='stalled', at_ms=1)):
            if row['event'] in ('certificates', 'certificate', 'worker'):
                # A cut trace needs no complete request pairs. Normal pairs below.
                last = dict(end, cut=1) if end['event'] == 'stopped' else end
                read([start, last, row])
                reject([start, last, dict(row, extra=0)], 'malformed late worker word')
            else:
                reject([start, end, row], f"after {end['event']}")
    # Complete, lossless traces under D3's default budget.
    compiled = dict(answer, verification='compiled_evaluation')
    error: J = dict(event='request', at_ms=1, route='check', caller_id=CALLER, credential_id='0123456789ab',
                    body_bytes=0, reply_bytes=12, us=1, sent=True, status=500, code='internal', cause=dict(tag='unavailable'))
    for alarm, result in ((checker, error), (damaged, dict(error, route='bundle')), (fallback, compiled),
                          (refusal, dict(answer, verification='failed'))):
        events.lifecycle(read([*normal[:3], alarm, result, *normal[3:]]))
        reject([*normal[:3], alarm, alarm, result, *normal[3:]], 'extra ' + str(alarm['event']))
        reject([*normal[:3], alarm, answer, *normal[3:]], 'unrelated ' + str(alarm['event']))
    lost = dict(fallback, why='lost', causes=['lost'])
    events.lifecycle(read([*normal[:3], worker, lost, dict(compiled, certificate_ms=0), *normal[3:]]))
    events.lifecycle(read([*normal[:3], dict(compiled, certificate_ms=0), *normal[3:], worker, lost]))
    reject([*normal[:3], dict(compiled, certificate_ms=1), *normal[3:], worker, lost], 'late E6 lost worker time')
    reject([*normal, dict(no, causes=[events.MARKER.decode()])], 'late content')
    reject([*normal[:3], worker, lost, dict(compiled, certificate_ms=1), *normal[3:]], 'E6 lost worker time')
    reject([*normal[:3], lost, dict(compiled, certificate_ms=0), *normal[3:]], 'D5 unreported worker loss')
    reject([*normal[:3], compiled, *normal[3:]], 'silent fallback')
    reject([*normal[:3], fallback, dict(answer, verification='failed'), *normal[3:]], 'no refusal')
    reject([*normal[:3], worker, *normal[3:]], 'unordered worker loss')
    # Exhaust all slots for 0, 1 and 2 reports, even after stopped.
    events.lifecycle(read(normal))
    for i in range(1, len(normal) + 1):
        one = [*normal[:i], no, *normal[i:]]
        events.lifecycle(read(one))
        for j in range(1, len(one) + 1):
            two = [*one[:j], yes, *one[j:]]
            events.lifecycle(read(two))
            reject([start, yes, *two[1:]], 'third worker report')
    # Each worker independently: not heard, visible (possibly reporting a
    # loss), or dropped in fill 0, 1 or 2. One shared pair across all fills.
    def fills(extra: list[int], visible: int) -> list[J]:
        health: J = dict(event='request', at_ms=1, route='health', status=200, code='ok',
                         body_bytes=0, reply_bytes=12, us=1, sent=True)
        boundary = dict(health, route='me', caller_id=CALLER, credential_id='0123456789ab')
        rows = normal[:3]
        for i, excess in enumerate(extra):
            rows.append(health)
            if i < visible:
                rows.extend((dict(no, lost=2 + excess), health))
            else:
                rows.append(dict(health, lost=2 + excess))
            if i != 2:
                rows.append(boundary)
        return rows + normal[3:]

    for schedule in product(range(5), repeat=2):
        stream = read(fills([schedule.count(i) for i in range(3)], schedule.count(3)))
        events.lifecycle(stream)
        events.lost_counts(stream, 4)
    for wrong, visible in (([-1, 0, 0], 0), ([1, 1, 1], 0), ([2, 1, 0], 0), ([1, 1, 0], 1), ([1, 0, 0], 2)):
        reject(fills(wrong, visible), 'lost counts', saturation=True)
    late = fills([0, 0, 0], 0)
    events.lost_counts(read([*late, dict(no, lost=1)]), 4)
    reject([*late, dict(no, lost=2)], 'visible + dropped reports after stopped', saturation=True)
    missing = fills([0, 0, 0], 0)
    del missing[5]  # first boundary
    reject(missing, 'missing fill boundary', saturation=True)
    print('caught C8', caught, 'certificates certificate worker checker damaged failed request + order')
    return caught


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
    return len(MACHINE) + len(LIVE) + event_controls()
