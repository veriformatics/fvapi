"""C8: distinguish request heads, operations, unsent replies, and dropped events."""
from __future__ import annotations

import fcntl
import os
import select
import socket
from collections.abc import Iterator
from pathlib import Path

from TestsU7.event_schema import MARKER, exact, lifecycle, service_end
from TestsU7.live import (ENTRY, HEALTH, LOOKUP, ME, TOKEN, Case, Run, launch,
                          lines, request)
from TestsU7.machine import check, same
from TestsU7.reference import J, canonical, read_key, sha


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
    same(next(e['port'] for e in events if e['event'] == 'listening'), srv.port, 'C8 listening port')
    records = [e for e in events if e['event'] == 'request']
    same(len(records), len(expected) + 1, 'C8 verdict count')
    for full, short in zip(records, expected, strict=False):
        same({k: v for k, v in full.items() if k not in ('at_ms', 'us', 'event')}, short, 'C8 request')
    unfinished = records[-1]
    same((unfinished.get('status'), unfinished['body_bytes'], unfinished['sent']), (None, 61, False), 'C8 abandoned')


def extensions(r: Run) -> None:
    # U8 C1 + U10 E2: no admitted entry needed. A refusal has no check answer (E6).
    archive, piece = sha(b'archive').encode(), sha(b'piece').encode()
    bundle = b'/v1/bundles/' + archive
    with launch(r) as srv, srv.connect() as c:
        owner = read_key(r.keys.read_bytes())
        assert owner
        expected = []
        for target, route, code, body in [
            (bundle, 'bundle', 'unknown_bundle', b''),
            (bundle + b'/pieces/' + piece, 'bundle', 'unknown_bundle', b''),
            (b'/v1/check/' + MARKER + b'?spec=' + MARKER + b'&revision=1', 'check', 'unknown_entry', MARKER),
        ]:
            c.send(request(target, method=b'POST' if body else b'GET', body=body))
            answer = c.receive(404, route, code)
            expected.append(dict(route=route, caller_id=owner['caller_id'], credential_id=owner['id'],
                                 status=404, code=code, sent=True, body_bytes=len(body), reply_bytes=len(canonical(answer))))
    rows = srv.log()
    exact(rows, archive, piece, sha(MARKER).encode(), owner['key_sha256'].encode())
    lifecycle(rows)
    records = [{k: v for k, v in e.items() if k not in ('event', 'at_ms', 'us')} for e in rows if e['event'] == 'request']
    same(records, expected, 'C8 bundle and check refusals')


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


def lost_counts(rows: list[J], expected: int) -> None:
    # C8 counts dropped *lines*. Either D2 report can itself be dropped.
    # Three fills in one process guarantee at least one exact request-only
    # total. The other two share the remaining report budget; none may undercount.
    totals = []
    seen = lost = reports = 0
    for e in rows:
        lost += e.get('lost', 0)
        check(e['event'] not in ('certificate', 'worker'), 'C8 check alarm in health/me fills')
        if e['event'] == 'certificates':
            reports += 1
        if e['event'] == 'request':
            same((e.get('status'), e.get('sent')), (200, True), 'C8 saturation reply')
            if e.get('route') == 'health':
                seen += 1
                continue
            same(e.get('route'), 'me', 'C8 fill boundary')
        elif e['event'] != 'stopped':
            continue
        check(lost > 0 and 0 < seen < expected, 'expected a full event list and missing requests')
        totals.append(seen + lost)
        seen = lost = 0
    same(len(totals), 3, 'C8 disjoint fills')
    same(min(totals), expected, 'C8 lost counts')
    # A report behind stopped can itself count a lost report.
    check(reports + lost + sum(total - expected for total in totals) <= 2, 'D2 too many visible + dropped reports')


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
                drained = bytearray()
                if kind != 'lost':
                    for _ in range(120):
                        c.ask(HEALTH)
                else:
                    for i in range(3):
                        for _ in range(1400):
                            c.ask(HEALTH)
                        while select.select([rd], [], [], .5)[0]:
                            part = os.read(rd, 65536)
                            check(part, 'event pipe ended during requests')
                            drained.extend(part)
                        c.ask(HEALTH)
                        if i != 2:
                            c.ask(ME)  # an acknowledged boundary on the same connection
            srv.stop()
            if kind == 'lost':
                while part := os.read(rd, 65536):
                    drained.extend(part)
                rows = lines(bytes(drained))
                lifecycle(rows)
                lost_counts(rows, 1401)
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
    event = service_end(srv.log())
    same(event['event'], 'stopped', 'C8 terminal')
    same(event.get('cut'), 0, 'C8 zero cut count')


def cases() -> Iterator[Case]:
    yield Case('events.content', 'C8', 'closed schema, verdict metadata and no request bytes', content)
    yield Case('events.extensions', 'C8/U8 C1/U10 E2/E6', 'bundle and check refusal metadata or request bytes in events', extensions)
    yield Case('events.stopped', 'C8', 'terminal cut count when nothing was cut', stopped)
    yield Case('events.malformed', 'C8', 'missing event or metrics on malformed head', malformed_event)
    yield Case('events.combined', 'C8', 'request followed by a framing refusal loses an event or counts a body', combined)
    for label in ('fifo', 'failed', 'pipe', 'lost'):
        yield Case('events.' + label, 'C8', 'blocked or failed event writer: ' + label, lambda r, k=label: sink(r, k))
