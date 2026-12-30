"""§ F: script a connection from the relation; compare every observable at every command."""
from __future__ import annotations

import json
import random
import subprocess
from collections.abc import Iterator
from dataclasses import dataclass, replace
from pathlib import Path
from typing import Any

from TestsU3B import oracle as wire
from TestsU7.reference import CAP, CR, END, Answer, J, Story, canonical, reply, story

GET = b'GET / HTTP/1.1\r\nHost:x\r\n\r\n'
FIRST = b'GET / HTTP/1.1\r\n'
BASE = GET[:-2]
LENGTH = b'Content-Length:'
FOUR = LENGTH + b'4'
EXPECT = b'Expect: 100-continue'
CLOSE = b'Connection: close'


def check(ok: Any, reason: str) -> None:
    if not ok:
        raise AssertionError(reason)


def same(got: Any, expected: Any, label: str) -> None:
    if got == expected and type(got) is type(expected):
        return
    i = 0
    a, b = repr(got), repr(expected)
    while i < min(len(a), len(b)) and a[i] == b[i]:
        i += 1
    raise AssertionError(f'{label} at {i}: want {b[max(0,i-28):i+140]}, got {a[max(0,i-28):i+140]}')


@dataclass(frozen=True)
class Stream:
    data: bytes
    cuts: tuple[int, ...] = ()
    answer: Answer = Answer()
    refuse: bool = False
    misuse: bool = False
    bad: bytes = b''


def sized(n: int) -> bytes:
    prefix = BASE + b'pad:'
    return prefix + b'x' * (n - len(prefix) - len(END)) + END


def named() -> Iterator[tuple[str, str, str, Stream]]:
    def field(line: bytes, suffix: bytes = b'') -> bytes:
        return BASE + line + END + suffix

    def heads(items: dict[str, bytes], clause: str, why: str) -> Iterator[tuple[str, str, str, Stream]]:
        for name, data in items.items():
            yield 'http.' + name, clause, why + ': ' + name, Stream(data)

    yield from heads({
        'minimal': GET, 'empty-method': GET[3:], 'empty-target': GET.replace(b'/', b'', 1),
        'token-punctuation': GET.replace(b'GET', b"!#$%&'*+-.^_\x60|~Az09"),
        'tab': GET.replace(b' ', b'\t', 1), 'two-spaces': GET.replace(b' ', b'  ', 1),
        'version': GET.replace(b'1.1', b'1.0'), 'absolute': GET.replace(b'/', b'http://x/', 1),
        'star': GET.replace(b'/', b'*', 1), 'hash': GET.replace(b'/', b'/#x', 1),
        'all-target': GET.replace(b'/', b'/' + bytes(n for n in range(33, 127) if n != 35), 1),
        'bare-lf': GET.replace(CR, b'\n'), 'bare-cr': GET.replace(CR, b'\r'),
        'mixed-lf': GET.replace(CR, b'\n', 1), 'mixed-cr': GET.replace(CR, b'\r', 1),
        'leading-empty': CR + GET, 'first-empty': CR, 'empty-name': field(b':x'),
        'no-colon': field(b'foo'), 'space-colon': field(b'foo :x'),
        'fold-space': field(b'x: a\r\n b'), 'fold-tab': field(b'x:a\r\n\tb'),
        'blank': field(b'x:\t \t'), 'empty': field(b'x:'),
        'ows': field(b'X:\t  one\t two:three \t\t'),
        'value-ranges': field(b'z:' + bytes(range(32, 127)) + b'\t' + bytes(range(128, 256))),
    }, 'B1/B4/B11', 'request line or field grammar')
    for family, template, edges in [
        ('method', b'a%sb / HTTP/1.1\r\nHost:x' + END, (9, 32, 33, 34, 47, 48, 57, 58, 64, 65, 90, 91, 96, 97, 122, 123, 126, 127, 128, 255)),
        ('target', GET.replace(b'/', b'/%s', 1), (32, 33, 34, 35, 36, 126, 127, 128, 255)),
        ('name', field(b'x%sy:z'), (9, 32, 33, 34, 47, 48, 57, 64, 65, 90, 91, 96, 97, 122, 123, 126, 127, 128, 255)),
        ('value', field(b'x:a%sb'), (0, 8, 9, 10, 13, 31, 32, 33, 126, 127, 128, 255)),
    ]:
        for n in edges:
            yield f'http.{family}-{n:02x}', 'B1', f'{family} byte 0x{n:02x}', Stream(template % bytes([n]))
    yield from heads({
        'no-host': FIRST + CR, 'empty-host': FIRST + b'Host: \t' + END,
        'two-hosts': field(b'hOsT:x'), 'other-host': field(b'HOST:y'),
        'host-255': FIRST + b'host:' + b'x' * 255 + END,
        'host-256': FIRST + b'host:' + b'x' * 256 + END,
        'host-chars': FIRST + b'HOST:\tAZaz09.-_:[]\t ' + END,
        'host-space': FIRST + b'host:a b' + END, 'host-obs': FIRST + b'host:a\xff' + END,
        'host-slash': FIRST + b'host:a/b' + END,
        'two-lengths': field(FOUR + CR + b'content-LENGTH:04'),
        'conflicting-length': field(FOUR + CR + b'Content-Length:0'),
        'transfer': field(b'tRaNsFeR-EnCoDiNg: chunked'), 'empty-transfer': field(b'Transfer-Encoding:'),
        'identity-transfer': field(b'transfer-encoding: identity\r\nContent-Length:0'),
        'other-fields': field(b'Content_Length: 4\r\nTE:trailers\r\nExpect:x'),
        'connection-list': field(b'Connection: other\r\nCONNECTION: ,x, \tClOse\t , y', GET),
        'connection-text': field(b'Connection: ,xclose, close-me, "close"', GET),
    }, 'B2', 'cardinality or field-specific value')
    for name, digits in [('empty', b''), ('leading', b'00004'), ('zero', b'0'), ('zeros', b'000'),
                         ('plus', b'+4'), ('minus', b'-4'), ('hex', b'0x4'), ('comma', b'4, 4'),
                         ('embedded', b'4\t4'), ('ows', b' \t04\t '), ('max64', b'18446744073709551615'),
                         ('over64', b'18446744073709551616'), ('huge', b'9' * 10000),
                         ('huge-zeros', b'0' * 10000 + b'4')]:
        yield 'http.length-' + name, 'B2/B8', 'decimal content length: ' + name, Stream(field(LENGTH + digits, b'data'))
    for n in (CAP - 1, CAP, CAP + 1):
        yield f'http.head-{n}', 'B4', f'empty line ends at {n}', Stream(sized(n), (n - 2, n - 1))
        yield f'http.unfinished-{n}', 'B4', f'no empty line by {n}', Stream(b'a' * n)
    yield 'http.bad-at-limit', 'B4', '400 before 413 at the bound', Stream(b' ' + sized(CAP - 1))
    for name, expectation in [('member', b'Expect:x, 100-cOntinue ,y\r\nExPeCt:x'),
                              ('twice', EXPECT + CR + EXPECT), ('other', EXPECT + b'!')]:
        yield 'http.expect-' + name, 'B5', 'continue by member: ' + name, Stream(field(expectation + CR + FOUR, b'data'))
    with_body = field(FOUR + CR + EXPECT)
    for n in (0, 1, 3, 4):
        yield f'http.expect-{n}', 'B5/B8', f'body bytes already waiting: {n}', Stream(with_body + b'data' + GET, (len(with_body) + n,))
    yield 'http.expect-zero', 'B5', 'no continue at zero', Stream(field(EXPECT))
    for status in (200, 400, 401, 404, 413, 500, 503):
        for head in (False, True):
            data = GET.replace(b'GET', b'HEAD') if head else GET
            name = 'head' if head else 'get'
            yield f'http.{name}-{status}', 'B6/B7', 'fixed reply lines and last: ' + name, Stream(
                data + GET, answer=Answer(status, b'\0\xff\n', True))
    yield 'http.head-malformed', 'B4/B6', 'bad HEAD uses GET reply', Stream(b'HEAD / HTTP/1.0' + END)
    yield 'http.head-lower', 'B6', 'case matters for HEAD', Stream(GET.replace(b'GET', b'head'))
    for label, text in [('zero', GET), ('close', field(CLOSE)), ('partial', with_body + b'da'),
                        ('waiting', with_body), ('complete', with_body + b'data')]:
        yield 'http.refused-' + label, 'B5/B7', 'reject without a body: ' + label, Stream(text + GET, refuse=True)
    yield 'http.refused-last', 'B7', 'forced last even when refused', Stream(GET + GET, refuse=True, answer=Answer(401, b'', True))
    yield 'http.pipeline', 'B3/B8', 'held body is not a prefix of the next head', Stream(
        with_body + b'\r\n\0\xff' + GET + field(CLOSE) + GET, (7, len(with_body), len(with_body) + 3))
    yield 'http.bad-behind', 'B3/B8', 'wait until first reply before diagnosing second', Stream(GET + b'bad' + END)
    yield 'http.body-cut', 'B8', 'missing count beyond one read', Stream(field(LENGTH + b'65538', b'xy' * 32769), (64, 512))
    yield 'http.inapplicable', 'F', 'commands that answer another want are inert', Stream(with_body + b'data', (1, len(with_body)), misuse=True)
    yield 'http.first-empty-cut', 'B4/B11', 'initial CRLF waits; following request completes a malformed head', Stream(CR + GET, (len(CR),))
    yield 'http.no-line', 'F', 'EOF at the start', Stream(b'')
    for label, bad in [('unknown', b'other\n'), ('double-space', b'received  1\nx'), ('suffix', b'take x\n')]:
        yield 'http.line-' + label, 'F', 'invalid command: ' + label, Stream(b'', bad=bad)


def generated(seed: int, count: int) -> Iterator[tuple[str, Stream]]:
    """Pairs: a valid message/pipeline and a local change to one field or byte."""
    rng = random.Random(seed)
    for i in range(count):
        method = rng.choice([b'GET', b'HEAD', b'POST', b'!'])
        target = rng.choice([b'/', b'/v1/me', b'/v1/health', b'/a?x=2'])
        host = rng.choice([b'HosT:x', b'host:[::1]', b'HOST:Z'])
        fields = [host]
        tail = b''
        body = b''
        if i % 6:
            body = rng.randbytes(rng.choice([1, 4, 7, 64, 257, 4096]))
            fields += [LENGTH + (b'0' * rng.randrange(3)) + str(len(body)).encode()]
            if i % 3:
                fields.append(rng.choice([EXPECT, b'Expect: other, 100-CoNTinue']))
            if i % 4:
                tail = GET * rng.randint(1, 3)
            if i % 5 == 2:
                fields.append(b'connection: x, CLOSE')
        if i % 2:
            fields.append(b'X: ' + bytes(rng.choices([9, 32, 33, 65, 126, 128, 255], k=rng.randint(2, 32))))
        rng.shuffle(fields)
        line = method + b' ' + target + b' HTTP/1.1' + CR
        head = line + CR.join(fields) + END
        data = head + body + tail
        edits = [head[:-2] + host + END + body,
                 data.replace(LENGTH, LENGTH + b'+', 1),
                 head[:-2] + FOUR + (b'' if body else CR + FOUR) + END + body,
                 head[:-2] + b'Transfer-Encoding:' + END + body,
                 data.replace(b'HTTP/1.1', b'HTTP/1.0', 1),
                 data.replace(b'/', b'/#', 1),
                 data.replace(b':', b' :', 1),
                 data.replace(CR, b'\n', 1)]
        bad = edits[i % len(edits)]
        if bad == data:
            bad = data.replace(b' ', b'\t', 1)
        for label, raw in [('valid', data), ('spoiled', bad)]:
            cuts = {len(head), rng.randrange(1, len(raw)), rng.randrange(1, len(raw))}
            if body and i % 3 == 1:
                cuts.discard(len(head))
            c = tuple(sorted(n for n in cuts if 0 < n < len(raw)))
            yield f'gen.stream-{i:03d}-{label}', Stream(raw, c, Answer(rng.choice([200, 401, 503]), rng.randbytes(8)), i % 5 == 3)


def partitions(s: Stream) -> Iterator[Stream]:
    yield s
    if len(s.data) <= 40:
        yield replace(s, cuts=())
        for i in range(1, len(s.data)):
            yield replace(s, cuts=(i,))


def transcript(s: Stream, wrong: str = '') -> tuple[bytes, list[Story]]:
    commands = bytearray()
    observations = [story(b'', [])]
    history: list[Answer | None] = []
    pos = 0
    sent = 0
    while True:
        w = observations[-1].want
        if s.misuse:
            commands.extend(b'received 1\n!' if 'judge' in w else b'take\n')
            observations.append(Story(b'', w))
            if 'receive' in w:
                commands.extend(b'received 0\n')
                observations.append(Story(b'', w))
            if w.get('receive') == 'idle':
                commands.extend(b'received 65537\n' + b'x' * 65537)
                observations.append(Story(b'', w))
            if w.get('receive') == 'body':
                n = w['missing'] + 1
                commands.extend(b'received %d\n' % n + b'?' * n)
                observations.append(Story(b'', w))
        if 'receive' in w:
            if pos == len(s.data):
                break
            end = min([pos + min(65536, w.get('missing', 65536)), len(s.data)] + [k for k in s.cuts if k > pos])
            commands.extend(b'received %d\n' % (end - pos) + s.data[pos:end])
            pos = end
        elif 'judge' in w and not s.refuse:
            history.append(None)
            commands.extend(b'take\n')
        elif 'judge' in w or 'run' in w:
            history.append(s.answer)
            commands.extend(s.answer.command())
        else:
            break
        obs = story(s.data[:pos], history, wrong)
        if wrong == 'cut' and pos in s.cuts and obs.want == {'receive': 'head'}:
            obs = Story(b'', {'receive': 'idle'})
        observations.append(replace(obs, text=obs.text[sent:]))
        sent = len(obs.text)
    return bytes(commands) + s.bad, observations


# C3 fixes each B4 text but supplies no literal for its detail. Compare
# independent cases as well as validating the complete envelope below.
FAILURE_TEXT: dict[int, bytes] = {}


def fixed_failure(text: bytes, status: int) -> None:
    body = text.partition(END)[2]
    code = {400: 'malformed', 413: 'too_large'}[status]
    checked = wire.response('me', status, body)
    check(checked.get('ok', {}).get('error') == code, f'B4 expected {status} {code}, got {text[:300]!r}')
    same(text, reply(status, canonical(checked['ok']), False, True), 'B4/B6')
    same(text, FAILURE_TEXT.setdefault(status, text), 'C3 fixed error text')


def run(driver: Path, s: Stream) -> None:
    data, obs = transcript(s)
    p = subprocess.run([driver, 'dev', 'http'], input=data, capture_output=True, timeout=15)
    same(p.returncode, 2 if s.bad else 0, f'driver rc; stderr={p.stderr[:128]!r}')
    lines = p.stdout.split(b'\n')
    same(lines[-1], b'', 'F final LF')
    same(len(lines) - 1, len(obs), 'F line count')
    for step, (raw, exp) in enumerate(zip(lines[:-1], obs, strict=True)):
        actual: J = json.loads(raw)
        same(set(actual), {'say', 'want'}, 'F members')
        same(canonical(actual['want']), canonical(exp.want), f'F want[{step}]')
        if exp.failure:
            text = bytes.fromhex(actual['say'])
            same(text[:len(exp.text)], exp.text, f'F before B4[{step}]')
            fixed_failure(text[len(exp.text):], exp.failure)
        else:
            same(actual['say'], exp.text.hex(), f'F say[{step}]')
