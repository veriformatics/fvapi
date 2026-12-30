"""U7 § A + B. Re-read the entire stream, one message at a time. No incremental state."""
from __future__ import annotations

import hashlib
import json
import re
from dataclasses import dataclass
from typing import Any

from TestsU3B import oracle as wire

J = dict[str, Any]
Fields = tuple[tuple[bytes, bytes], ...]
CR = b"\r\n"
END = CR * 2
CONTINUE = b"HTTP/1.1 100 Continue" + END
CAP = 16384
TOKEN = re.compile(rb"[!#$%&'*+.^_|~\x60a-zA-Z0-9-]+")
HOST = re.compile(rb"[a-zA-Z0-9._:\[\]-]{1,255}")
KEY = re.compile(rb"fvapi_([0-9a-f]{12})_[0-9a-f]{64}")
REASON = {200: 'OK', 400: 'Bad Request', 401: 'Unauthorized', 404: 'Not Found',
          413: 'Content Too Large', 500: 'Internal Server Error', 503: 'Service Unavailable'}


def canonical(v: Any) -> bytes:
    # Scalar order = UTF-8 order. Python leaves DEL literal; J4 quotes it.
    return json.dumps(v, ensure_ascii=False, sort_keys=True, separators=(',', ':'),
                      allow_nan=False).replace('\x7f', r'\u007f').encode()


def sha(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


def keyfile(key: bytes, caller: str, store: str, at: int = 0) -> bytes:
    m = KEY.fullmatch(key)
    assert m
    return canonical(dict(format='fvapi.keys.v1', caller_id=caller, store_id=store,
                          created_ms=at, id=m[1].decode(), key_sha256=sha(key)))


def read_key(text: bytes) -> J | None:
    if len(text) > 512:
        return None
    try:
        j = wire.decode(text)
    except wire.JsonFailure:
        return None
    widths = dict(caller_id=32, store_id=32, id=12, key_sha256=64)
    if not isinstance(j, dict) or set(j) != set(widths) | {'format', 'created_ms'}:
        return None
    if j['format'] != 'fvapi.keys.v1' or type(j['created_ms']) is not int or j['created_ms'] < 0:
        return None
    if any(not isinstance(j[k], str) or not re.fullmatch('[0-9a-f]{%d}' % n, j[k])
           for k, n in widths.items()):
        return None
    return j if canonical(j) == text else None


def values(fields: Fields, name: bytes) -> list[bytes]:
    return [v for n, v in fields if n.lower() == name]


def grant(fields: Fields, text: bytes, caller: str, store: str) -> str | None:
    a = values(fields, b'authorization')
    j = read_key(text)
    if len(a) != 1 or not j or (j['caller_id'], j['store_id']) != (caller, store):
        return None
    scheme, _, rest = a[0].partition(b' ')
    key = rest.lstrip(b' ')
    m = KEY.fullmatch(key)
    if scheme.lower() != b'bearer' or not m or m[1].decode() != j['id'] or sha(key) != j['key_sha256']:
        return None
    return caller


@dataclass(frozen=True)
class Head:
    method: bytes
    target: bytes
    fields: Fields
    length: int

    def member(self, name: bytes, member: bytes) -> bool:
        return any(s.strip(b' \t').lower() == member for v in values(self.fields, name) for s in v.split(b','))

    def json(self) -> J:
        return dict(method=self.method.hex(), target=self.target.hex(),
                    fields=[[k.hex(), v.hex()] for k, v in self.fields])


def parse(text: bytes, wrong: str = '') -> Head | None:
    lines = text.removesuffix(END).split(CR)
    first = lines[0].split(b' ')
    if len(first) != 3:
        return None
    method, target, version = first
    if not TOKEN.fullmatch(method) or version != b'HTTP/1.1':
        return None
    if not re.fullmatch(rb'/[\x21-\x22\x24-\x7e]*', target):
        return None
    fields = []
    for line in lines[1:]:
        name, colon, value = line.partition(b':')
        if not colon or not TOKEN.fullmatch(name) or not re.fullmatch(rb'[\t -~\x80-\xff]*', value):
            return None
        fields.append((name, value.strip(b' \t')))
    pairs = tuple(fields)
    hosts = values(pairs, b'host')
    if not hosts or (len(hosts) != 1 and wrong != 'two-hosts') or not HOST.fullmatch(hosts[0]):
        return None
    lengths = values(pairs, b'content-length')
    digits = lengths[0] if lengths else b'0'
    if wrong == 'signed-length':
        digits = digits.removeprefix(b'+')
    if (len(lengths) > 1 and wrong != 'two-lengths') or not digits.isdigit():
        return None
    if values(pairs, b'transfer-encoding') and wrong != 'transfer':
        return None
    return Head(method, target, pairs, int(digits))


def split(data: bytes) -> tuple[Head | int | None, bytes]:
    # None = short; a status = B4; the remainder is opaque until judgement.
    part = data[:CAP]
    i = part.find(END)
    if i < 0:
        return (413 if len(part) == CAP else None), b''
    end = i + len(END)
    return parse(part[:end]) or 400, data[end:]


def reply(status: int, body: bytes, head: bool, close: bool, extra: bytes = b'') -> bytes:
    lines = [f'HTTP/1.1 {status} {REASON[status]}'.encode(), b'content-type: application/json']
    if not head:
        lines.append(b'content-length: %d' % len(body))
    lines.append(b'cache-control: no-store')
    if status == 401:
        lines.append(b'www-authenticate: Bearer realm="fvapi"')
    if status == 503:
        lines.append(b'retry-after: 1')
    if close:
        lines.append(b'connection: close')
    if extra:
        lines.append(extra)
    return CR.join(lines) + END + (b'' if head else body)


@dataclass(frozen=True)
class Answer:
    status: int = 200
    body: bytes = b'{"ok":true}'
    last: bool = False

    def command(self) -> bytes:
        return b'reply %d %s %d\n' % (self.status, b'last' if self.last else b'on', len(self.body)) + self.body


@dataclass(frozen=True)
class Story:
    text: bytes
    want: J
    failure: int = 0  # B4 fixed detail text not specified. Validate separately.


def story(data: bytes, answers: list[Answer | None], wrong: str = '') -> Story:
    said = bytearray()
    it = iter(answers)
    while True:
        message = data
        h, data = split(message)
        if h is None:
            return Story(bytes(said), {'receive': 'head' if message else 'idle'})
        if h == 400 and wrong:
            h = parse(message[:len(message) - len(data)], wrong) or 400
        if isinstance(h, int):
            return Story(bytes(said), {'close': True}, h)
        judge = dict(judge=h.json(), length=h.length)
        if wrong == 'premature' and h.length > len(data):
            judge = dict(receive='body', missing=h.length - len(data))
        try:
            answer = next(it)
        except StopIteration:
            return Story(bytes(said), judge)
        refused = answer is not None
        if answer is None:
            if h.length and h.member(b'expect', b'100-continue') and (wrong != 'no-continue' or not data):
                said.extend(CONTINUE)
            if len(data) < h.length:
                return Story(bytes(said), dict(receive='body', missing=h.length - len(data)))
            body = data[:h.length]
            if wrong != 'retain-body':
                data = data[h.length:]
            try:
                answer = next(it)
            except StopIteration:
                return Story(bytes(said), dict(run=h.json(), body=body.hex()))
            assert answer is not None
        close = ((wrong != 'ignore-close' and h.member(b'connection', b'close')) or answer.last
                 or (wrong != 'reuse-refusal' and refused and h.length != 0))
        said.extend(reply(answer.status, answer.body, h.method == b'HEAD' and wrong != 'head-body', close,
                          b'x-path: ' + h.target if wrong == 'echo' else b''))
        if close:
            return Story(bytes(said), {'close': True})
