"""A4–A5, C1–C4 and the live half of the generated stream differential."""
from __future__ import annotations

import os
import random
import socket
import time
from collections.abc import Iterator

from TestsU3B import oracle as wire
from TestsU7.live import (CATALOG, ENTRY, HEALTH, LOOKUP, MATCHES, ME, SECOND, TOKEN,
                          Case, Client, Run, launch, request, route_of)
from TestsU7.machine import GET, Stream, check, same
from TestsU7.reference import Head, J, canonical, grant, read_key, sha, split


def auth_fields() -> Iterator[tuple[str, tuple[bytes, ...]]]:
    ok = b'Bearer ' + TOKEN
    values = {
        'absent': (), 'empty': (b'',), 'empty-scheme': (TOKEN,), 'other-scheme': (b'Basic ' + TOKEN,),
        'tab': (b'Bearer\t' + TOKEN,), 'no-space': (b'Bearer' + TOKEN,), 'no-value': (b'Bearer',),
        'double': (ok, ok), 'second-blank': (ok, b' '), 'first-blank': (b' ', ok),
        'compound': (ok + b', ' + ok,), 'trailing': (ok + b' more',), 'wrong-id': (ok.replace(b'0123', b'3210'),),
        'prefix': (ok.replace(b'fvapi_', b'FVAPI_'),), 'id-size': (ok.replace(b'0123', b'012'),),
        'uppercase-id': (ok.replace(b'ab_', b'AB_'),), 'wrong-value': (ok[:-1] + b'0',),
        'upper': (ok[:-1] + b'F',), 'short': (ok[:-1],), 'long': (ok + b'0',), 'obs': (ok[:-1] + b'\xff',),
        'mixed-case': (b'\t bEaReR     ' + TOKEN + b'\t',), 'good': (ok,),
    }
    for name, vals in values.items():
        yield name, tuple((b'aUtHoRiZaTiOn:' if i == 0 else b'Authorization: ') + v for i, v in enumerate(vals))


def check_auth(c: Client, file: bytes, j: J) -> None:
    failures: set[bytes] = set()
    for label, fields in auth_fields():
        h, _ = split(request(key=None, fields=fields))
        assert isinstance(h, Head)
        allowed = grant(h.fields, file, j['caller_id'], j['store_id'])
        if allowed:
            same(c.ask(key=None, fields=fields), {'caller_id': allowed}, f'A4 {label}')
        else:
            answer = c.ask(ME, 401, 'unauthorized', key=None, fields=fields)
            failures.add(canonical(answer))
        c.ask(HEALTH, key=None, fields=fields)
    same(len(failures), 1, 'A5 one failure text')


def access(r: Run) -> None:
    j = r.init()
    with launch(r, init=False) as srv, srv.connect() as c:
        check_auth(c, r.keys.read_bytes(), j)


def swap(r: Run, c: Client) -> None:
    caller = c.ask()['caller_id']
    r.install(SECOND)
    c.ask(ME, 401, 'unauthorized')
    same(c.ask(key=SECOND), {'caller_id': caller}, 'A4 new caller')
    r.install()
    c.ask(ME, 401, 'unauthorized', key=SECOND)
    same(c.ask(), {'caller_id': caller}, 'A4 restored caller')


def replace_file(r: Run) -> None:
    with launch(r) as srv, srv.connect() as c:
        swap(r, c)
        active = read_key(r.keys.read_bytes())
        assert active
        r.keys.write_bytes(canonical(dict(active, created_ms=2**53 - 1)))
        same(c.ask(), {'caller_id': active['caller_id']}, 'A2 largest timestamp')


def key_forms(r: Run, form: str) -> None:
    initial = r.init()
    valid = r.keys.read_bytes()
    j = read_key(valid)
    assert j
    wrong = dict(j, id='9' * 12)
    bad_key = TOKEN[:-1] + b'F'
    bad = {
        'not-json': b'[', 'not-object': b'[]', 'space': b' ' + valid, 'lf': valid + b'\n',
        '512': valid.ljust(512), '513': valid.ljust(513), 'order': b'{"id":"' + j['id'].encode() + b'",' +
        canonical({k: v for k, v in j.items() if k != 'id'})[1:],
        'duplicate': b'{"id":"' + j['id'].encode() + b'",' + valid[1:],
        'extra': canonical(dict(j, extra=True)), 'missing': canonical({k: v for k, v in j.items() if k != 'id'}),
        'negative': canonical(dict(j, created_ms=-1)), 'bool': canonical(dict(j, created_ms=True)),
        'over-ms': canonical(dict(j, created_ms=2**53)), 'wrong-format': canonical(dict(j, format='fvapi.keys.v2')),
        'id-length': canonical(dict(j, id='a' * 11)), 'hash-case': canonical(dict(j, key_sha256='A' * 64)),
        'hash-length': canonical(dict(j, key_sha256='a' * 65)), 'caller-width': canonical(dict(j, caller_id='b' * 31)),
        'store-hex': canonical(dict(j, store_id='G' * 32)), 'other-caller': canonical(dict(j, caller_id='0' * 32)),
        'other-store': canonical(dict(j, store_id='0' * 32)), 'digest-only': canonical(wrong),
        'key-shape': canonical(dict(j, key_sha256=sha(bad_key))),
    }
    with launch(r, init=False) as srv, srv.connect() as c:
        c.ask()
        denied = c.ask(ME, 401, 'unauthorized', key=None)
        if form in ('fifo', 'directory', 'absent'):
            r.keys.unlink()
            if form == 'directory':
                r.keys.mkdir()
            elif form == 'fifo':
                os.mkfifo(r.keys)
        elif form == 'unreadable':
            r.keys.chmod(0)
            check(not os.access(r.keys, os.R_OK), 'fixture must run unprivileged')
        else:
            r.keys.write_bytes(bad[form])
        c.ask(HEALTH, key=None)
        for _ in range(2):
            answer = c.ask(ME, 401, 'unauthorized', key=bad_key if form == 'key-shape' else TOKEN)
            same(answer, denied, 'A5 same 401 for file and field')
        if form == 'directory':
            r.keys.rmdir()
        elif form == 'unreadable':
            r.keys.chmod(0o600)
        elif form == 'fifo':
            r.keys.unlink()
        r.keys.write_bytes(valid)
        r.keys.chmod(0o600)
        same(c.ask(), {'caller_id': initial['caller_id']}, 'A4 recovered')
        c.ask()
    changes = [e['usable'] for e in srv.log() if e['event'] == 'keys']
    same(changes, [] if form in ('digest-only', 'key-shape') else [False, True], 'C8 changes only')


def order(c: Client) -> None:
    c.ask(b'/unknown?x=%', 401, 'unauthorized', key=None)
    c.ask(b'/unknown?x=%', 404, 'unknown_route')
    c.ask(HEALTH + b'?a=1&a=2&b=%', 400, 'malformed', key=None)
    c.ask(HEALTH + b'?a=1&a=2', 400, 'duplicate_key', key=None)
    c.ask(LOOKUP + b'?limit=1&limit=2', 400, 'duplicate_key', length=0)
    c.ask(LOOKUP + b'?other=1', 400, 'malformed', body=b'[')
    c.ask(LOOKUP + b'?other=1&limit=0', 400, 'unknown_key', body=b'{}')
    c.ask(LOOKUP + b'?limit=0', 400, 'malformed', body=b'{}')
    c.ask(ENTRY + b'absent?revision=0', 400, 'malformed')


def stages(r: Run) -> None:
    with launch(r) as srv, srv.connect() as c:
        order(c)
        for path in (HEALTH + b'/', b'/V1/me', b'/v1/%6de', ENTRY, ENTRY + b'a/b', b'//v1/health'):
            c.ask(path, 404, 'unknown_route')
        for method in (b'get', b'POST', b'HEAD', b'PUT', b'xxx'):
            c.ask(HEALTH, 401, 'unauthorized', method=method, key=None)
            c.ask(HEALTH, 404, 'unknown_route', method=method)
        c.ask(HEALTH + b'?', key=None)
        c.ask(HEALTH + b'?v=1', 400, 'unknown_key', key=None)
        for capture in (b'%61', b'A', b'.', b'a' * 129, b'none'):
            c.ask(ENTRY + capture, 404, 'unknown_entry')
        c.ask(CATALOG + b'?cursor=unknown', 400, 'malformed')
        c.ask(MATCHES, 400, 'malformed')
        c.ask(MATCHES + b'?cursor=unknown', 400, 'malformed')
        for limit in (b'0', b'1001', b'01', b'-1', b'1e1', b'1+', b'1?', b'9' * 128):
            c.ask(CATALOG + b'?limit=' + limit, 400, 'malformed')
        for q in (b'=', b'x=', b'=x', b'x==x', b'a=1&', b'&a=1', b'a=x?x', b'x=+1', b'%61=1'):
            c.ask(ME + b'?' + q, 400, 'malformed')
        c.ask(ME + b'?aA9._~-=aA9._~-', 400, 'unknown_key')


def bodies(r: Run) -> None:
    with launch(r) as srv, srv.connect(wait=15) as c:
        for b in [b'', b'x', b'null', b'[]', b'{}', b'{"a":0,"\\u0061":1}', b'{"a":false}',
                  b'{"spec_id":0}', b'{"spec_id":"A"}', b'{"x":null,"spec_id":0}',
                  b'{"statement_digest":"sd0:' + b'a' * 64 + b'"}', b'{"spec_id":"\xff"}',
                  b'[XYZ' + b'[' * 32, b'[' * 32 + b']' * 32, b'"' + b'[' * 33,
                  b'{"x":-0}', b'{"x":1.2}', b'{"x":9007199254740992}', b'{"x":"\\ud800"}',
                  b'\xef\xbb\xbf{}', b'{"x":"' + b'a' * 65536 + b'"}',
                  b'{"a":1,"a":2,"b":"' + b'a' * 65537 + b'"}', b'"' + b'a' * 65537 + b'"x',
                  b'{}' + b' ' * (1048576 - 2)]:
            expected = wire.request('lookup', '', b)
            c.ask(LOOKUP, expected['status'], expected['error'], body=b)


def early(c: Client, path: bytes, key: bytes | None, size: int, status: int, code: str) -> None:
    c.send(request(path, key=key, length=size, expect=True))
    method = b'POST' if path.partition(b'?')[0] == LOOKUP else b'GET'
    c.receive(status, route_of(method, path), code, close=True)
    c.end()


def unsent(r: Run) -> None:
    with launch(r) as srv:
        for path, key, length, status, code in [
            (LOOKUP, None, 1, 401, 'unauthorized'), (b'/none?x=%', TOKEN, 5, 404, 'unknown_route'),
            (HEALTH, None, 1, 400, 'malformed'), (ME, TOKEN, 1, 400, 'malformed'),
            (LOOKUP + b'?x=1&x=2&%=', TOKEN, 1048577, 400, 'malformed'),
            (LOOKUP + b'?x=1&x=2', TOKEN, 1048577, 400, 'duplicate_key'),
            (LOOKUP + b'?x=1', TOKEN, 1048577, 413, 'too_large'),
            (LOOKUP, TOKEN, 1048577, 413, 'too_large'),
        ]:
            with srv.connect(wait=3) as c:
                early(c, path, key, length, status, code)
        with srv.connect() as c:
            c.send(request(LOOKUP + b'?limit=1&limit=2', body=b'x'))
            c.receive(400, 'lookup', 'duplicate_key', close=True)
            c.end()
        with srv.connect() as c:
            c.send(request(LOOKUP, body=b'{}', expect=True) + request(HEALTH, close=True))
            c.interim()
            c.receive(400, 'lookup', 'empty_query')
            c.receive(200, 'health', close=True)
            c.end()
        with srv.connect() as c:
            c.send(request(LOOKUP, key=None, body=b'{}', expect=True) + GET)
            c.receive(401, 'lookup', 'unauthorized', close=True)
            c.end()
        with srv.connect() as c:
            c.send(b'POST /v1/lookup HTTP/1.1\r\nContent-Length: 1\r\n\r\n')
            c.receive(400, '', 'malformed', close=True)
            c.end()


def verdict(h: Head, text: bytes, who: J, room: bool = True) -> tuple[int, str, str]:
    route = route_of(h.method, h.target)
    if route != 'health' and grant(h.fields, text, who['caller_id'], who['store_id']) is None:
        return 401, 'unauthorized', route
    if not route:
        return 404, 'unknown_route', ''
    try:
        wire.parse_query(h.target.partition(b'?')[2].decode())
    except wire.JsonFailure as error:
        return 400, str(error), route
    if route == 'lookup' and h.length > 1048576:
        return 413, 'too_large', route
    if route != 'lookup' and h.length:
        return 400, 'malformed', route
    return (0, '', route) if room else (503, 'busy', route)


def tcp(c: Client, s: Stream, rng: random.Random, text: bytes, who: J) -> None:
    pos = 0
    for end in (*s.cuts, len(s.data)):
        try:
            c.send(s.data[pos:end])
        except BrokenPipeError:
            break  # B10 may already have closed; compare its entire response below.
        if end < len(s.data):
            time.sleep(rng.random() * .004)
        pos = end
    try:
        c.sock.shutdown(socket.SHUT_WR)
    except OSError:
        pass
    rest = s.data
    while rest:
        h, rest = split(rest)
        if h is None:
            break
        if isinstance(h, int):
            c.receive(h, code='malformed' if h == 400 else 'too_large', close=True)
            break
        status, code, route = verdict(h, text, who)
        close = h.member(b'connection', b'close') or bool(status and h.length)
        body = b''
        if not status:
            if h.member(b'expect', b'100-continue') and h.length:
                c.interim()
            if len(rest) < h.length:
                break
            body, rest = rest[:h.length], rest[h.length:]
            d = wire.request(route, h.target.partition(b'?')[2].decode(), body)
            status, code = d.get('status', 200), d.get('error', '')
            if 'ok' in d and route == 'catalog' and 'cursor' in d['ok']['query']:
                status, code = 400, 'malformed'
            if 'ok' in d and route in ('entry', 'matches', 'lookup'):
                status, code = {'entry': (404, 'unknown_entry'), 'matches': (400, 'malformed'),
                                'lookup': (404, 'miss')}[route]
        j = c.receive(status, route, code, head=h.method == b'HEAD', close=close)
        if status == 200 and route == 'me':
            same(j, {'caller_id': who['caller_id']}, 'generated principal')
        if status == 200 and route == 'catalog':
            same(j, {'catalog_revision': 0, 'entries': []}, 'generated empty catalog')
        if status == 200 and route == 'health':
            same(j['catalog_revision'], 0, 'generated health revision')
        if code == 'miss':
            keys = wire.decode(body)
            same(j['keys'], [dict(key=k, value=keys[k], matched_count=0, matched=[])
                             for k in ('spec_id', 'artifact_sha256', 'statement_digest') if k in keys],
                 'generated empty key matches')
            same(j['row']['state'], 'queued', 'generated demand')
        if close:
            break
    c.end()


def route_streams(seed: int, count: int) -> Iterator[tuple[str, Stream]]:
    rng = random.Random(seed ^ 0xC2)
    for i in range(count):
        for path in (HEALTH, ME, CATALOG, ENTRY + b'unknown', LOOKUP, MATCHES):
            q = rng.choice([b'', b'?', b'?limit=2', b'?limit=1&limit=2', b'?cursor=never',
                            b'?other=x', b'?limit=01', b'?limit=0', b'?x=,', b'?x=%00'])
            body = rng.choice([b'{}', b'{}\n', b'[]', rng.randbytes(19), b'{"spec_id":"random"}',
                               b'{"unknown":false}', b'{"a":0,"a":1}']) if path == LOOKUP else b''
            key = rng.choice([TOKEN, TOKEN, TOKEN, None, SECOND])
            if i % 8 == 0:
                key = TOKEN
                q = b'?cursor=invalid' if path == MATCHES else b''
                if path == LOOKUP:
                    body = canonical(dict(spec_id='z%d' % rng.randrange(1000), artifact_sha256=sha(rng.randbytes(32))))
            msg = request(path + q, key=key, body=body,
                          expect=rng.choice([True, False]), close=rng.choice([True, False]))
            name = f'gen.route-{i:03d}-' + route_of(msg.partition(b' ')[0], path)
            yield name, Stream(msg, (rng.randrange(1, len(msg)),))


def cases() -> Iterator[Case]:
    yield Case('access.fields', 'A1/A4/A5', 'authorization cardinality, scheme, key and one 401; health exempt', access)
    yield Case('access.replace', 'A4', 'cache across calls on one connection', replace_file)
    for form in ('absent unreadable fifo directory 512 513 lf space order not-json not-object duplicate extra missing '
                 'negative bool over-ms wrong-format id-length hash-case hash-length caller-width store-hex other-caller '
                 'other-store digest-only key-shape').split():
        yield Case('keys.' + form, 'A1/A2/A4/C8', 'file ' + form + ': denial and change events',
                   lambda r, f=form: key_forms(r, f))
    yield Case('routes.order', 'A5/C1/C2', 'adjacent failing stages and exact method, path, query, capture', stages)
    yield Case('routes.body', 'C2/J1–J4', 'mode, size, depth, syntax, duplicate, member, type and digest order', bodies)
    yield Case('routes.early', 'B5/B7/C2', 'head refusals before unsent body, or with pipeline already there', unsent)
