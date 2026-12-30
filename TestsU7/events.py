"""C8: distinguish request heads, operations, unsent replies, and dropped events."""
from __future__ import annotations

import fcntl
import os
import select
import socket
from collections.abc import Iterator
from pathlib import Path

from TestsU7.live import (ENTRY, HEALTH, LOOKUP, ME, TOKEN, Case, Run, launch,
                          lines, request)
from TestsU7.machine import check, same
from TestsU7.reference import J, canonical, read_key

MARKER = b'not-for-events'
FIXED = {'start': {'version'}, 'listening': {'port'}, 'ready': {'ms'}, 'keys': {'usable'},
         'reply': set(), 'trouble': {'errno'}, 'stopping': set(), 'stalled': set()}


def exact(rows: list[J], *markers: bytes) -> None:
    for e in rows:
        kind = e['event']
        for marker in markers:
            check(marker not in canonical(e), 'C8 marker escaped into ' + kind)
        keys = {'event', 'at_ms'}
        if 'lost' in e:
            check(type(e['lost']) is int and e['lost'] > 0, 'C8 lost is a positive count')
            keys.add('lost')
        if kind == 'request':
            keys |= {'body_bytes', 'reply_bytes', 'sent', 'us'}
            if 'status' in e:
                keys |= {'status', 'code'}
                if e['status'] == 500:
                    keys.add('cause')
            else:
                check(not e['sent'], 'C8 sent without a status')
            if 'route' in e:
                check(e['route'] in ('health', 'me', 'lookup', 'matches', 'catalog', 'entry'), 'C8 route')
                keys.add('route')
            if 'caller_id' in e:
                keys |= {'caller_id', 'credential_id'}
            check(type(e['sent']) is bool, 'C8 sent must be a bool')
        elif kind == 'stopped':
            if 'cut' in e:
                keys.add('cut')
        elif kind == 'failed':
            keys |= {'what'} | ({'errno', 'error', 'detail'} & set(e))
            check(e['what'] in ('events file', 'ready file', 'key file', 'store', 'signals', 'port', 'accept',
                                'thread', 'poisoned', 'close', 'exception'), 'C8 failure code')
        else:
            keys |= FIXED[kind]
        for k in {'at_ms', 'ms', 'us', 'body_bytes', 'reply_bytes', 'cut', 'port'} & set(e):
            check(type(e[k]) is int and 0 <= e[k] <= 2**53 - 1, 'C8 natural ' + k)
        same(set(e), keys, 'C8 ' + kind + ' members')


def lifecycle(rows: list[J]) -> None:
    kinds = [e['event'] for e in rows]
    same(kinds[:3], ['start', 'listening', 'ready'], 'C8 launch order')
    # Finishing a begun request can itself produce events after stopping (C9).
    same(kinds[-1], 'stopped', 'C8 last event')
    same([k for k in kinds if k != 'request'], ['start', 'listening', 'ready', 'stopping', 'stopped'], 'C8 multiplicity')


def content(r: Run) -> None:
    expected = []
    with launch(r, events=r.home / 'events') as srv:
        initial = read_key(r.keys.read_bytes())
        assert initial
        with srv.connect() as c:
            for path, status, code, route, auth, body in [
                (HEALTH, 200, 'ok', 'health', False, b''), (ME, 200, 'ok', 'me', True, b''),
                (ME, 401, 'unauthorized', None, False, b''),
                (ENTRY + MARKER, 404, 'unknown_entry', 'entry', True, b''),
                (b'/' + MARKER, 404, 'unknown_route', None, True, b''),
                (LOOKUP + b'?a=' + MARKER, 400, 'unknown_key', 'lookup', True, b'{}'),
                (LOOKUP, 404, 'miss', 'lookup', True, b'{"spec_id":"' + MARKER + b'"}'),
            ]:
                j = c.ask(path, status, code if status != 200 else '', key=TOKEN if auth else MARKER,
                          body=body, fields=(b'X-Marker: ' + MARKER,))
                e = dict(status=status, code=code, body_bytes=len(body), reply_bytes=len(canonical(j)), sent=True)
                if route:
                    e['route'] = route
                if auth:
                    e.update(caller_id=initial['caller_id'], credential_id=initial['id'])
                expected.append(e)
            c.send(request(LOOKUP, length=61, expect=True))
            c.interim()
            c.sock.shutdown(socket.SHUT_WR)
            c.end()
    same(srv.output.read_bytes(), b'', 'C8 two event destinations')
    events = srv.log()
    exact(events, MARKER, TOKEN[19:], initial['key_sha256'].encode())
    lifecycle(events)
    same(events[1]['port'], srv.port, 'C8 listening port')
    records = [e for e in events if e['event'] == 'request']
    same(len(records), len(expected) + 1, 'C8 verdict count')
    for full, short in zip(records, expected, strict=False):
        same({k: v for k, v in full.items() if k not in ('at_ms', 'us', 'event')}, short, 'C8 request')
    unfinished = records[-1]
    same((unfinished.get('status'), unfinished['body_bytes'], unfinished['sent']), (None, 61, False), 'C8 abandoned')


def malformed_event(r: Run) -> None:
    with launch(r) as srv, srv.connect() as c:
        c.send(b'bad' + MARKER + b'\r\n\r\n')
        c.receive(400, '', 'malformed', close=True)
        c.end()
    rows = srv.log()
    records = [e for e in rows if e['event'] == 'request']
    same(len(records), 1, 'C8 one malformed head')
    malformed = records[0]
    same((malformed['status'], malformed['code'], malformed['sent']), (400, 'malformed', True), 'C8 framing failure')
    exact(rows, MARKER)
    same(malformed['body_bytes'], 0, 'C8 no message has no body')


def combined(r: Run) -> None:
    with launch(r) as srv, srv.connect() as c:
        c.send(request(HEALTH) + b'bad' + MARKER + b'\r\n\r\n')
        c.receive(200, 'health')
        c.receive(400, '', 'malformed', close=True)
        c.end()
    rows = srv.log()
    exact(rows, MARKER)
    records = [e for e in rows if e['event'] == 'request']
    same([(e['status'], e['body_bytes'], e['sent']) for e in records],
         [(200, 0, True), (400, 0, True)], 'C8 two replies in order, possibly sent together')


def sink(r: Run, kind: str) -> None:
    fifo = r.home / 'sink'
    if kind == 'fifo':
        os.mkfifo(fifo)
        rd = os.open(fifo, os.O_NONBLOCK | os.O_RDONLY)
        wr = None
        events: Path | None = fifo
    else:
        rd, wr = os.pipe()
        events = None
    try:
        fcntl.fcntl(rd, fcntl.F_SETPIPE_SZ, 4096)
        if kind == 'failed':
            os.close(rd)
            rd = -1
        with launch(r, stderr=wr, events=events) as srv:
            if wr is not None:
                os.close(wr)
                wr = None
            with srv.connect() as c:
                n = 1400 if kind == 'lost' else 120
                for _ in range(n):
                    c.ask(HEALTH)
                drained = bytearray()
                if kind == 'lost':
                    while select.select([rd], [], [], .5)[0]:
                        part = os.read(rd, 65536)
                        check(part, 'event pipe ended during requests')
                        drained.extend(part)
                    c.ask(HEALTH)
            srv.stop()
            if kind == 'lost':
                while part := os.read(rd, 65536):
                    drained.extend(part)
                rows = lines(bytes(drained))
                exact(rows)
                lifecycle(rows)
                lost = sum(e.get('lost', 0) for e in rows)
                check(lost > 0, 'expected a full event list')
                same(sum(e['event'] == 'request' for e in rows) + lost, n + 1, 'C8 lost counts')
    finally:
        if wr is not None:
            os.close(wr)
        if rd >= 0:
            os.close(rd)


def stopped(r: Run) -> None:
    # C8 conditions lost, not cut. Keep the zero case separate from C9's
    # positive cut count and from the tests of ordering at a normal stop.
    with launch(r) as srv:
        srv.stop()
    event = srv.log()[-1]
    same(event['event'], 'stopped', 'C8 terminal')
    same(event.get('cut'), 0, 'C8 zero cut count')


def cases() -> Iterator[Case]:
    yield Case('events.content', 'C8', 'closed schema, verdict metadata and no request bytes', content)
    yield Case('events.stopped', 'C8', 'terminal cut count when nothing was cut', stopped)
    yield Case('events.malformed', 'C8', 'missing event or metrics on malformed head', malformed_event)
    yield Case('events.combined', 'C8', 'request followed by a framing refusal loses an event or counts a body', combined)
    for label in ('fifo', 'failed', 'pipe', 'lost'):
        yield Case('events.' + label, 'C8', 'blocked or failed event writer: ' + label, lambda r, k=label: sink(r, k))
