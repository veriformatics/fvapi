"""B9, C9, D3 wall-clock cases. Delays and errors apply to this trial's child only."""
from __future__ import annotations

import time
from collections.abc import Iterator
from functools import partial

from TestsU7.event_schema import service_end
from TestsU7.live import HEALTH, LOOKUP, Case, Run, launch, request, until
from TestsU7.machine import check, same


def trace(r: Run, call: str, fault: str, path: str = '') -> tuple[str, ...]:
    path_filter = ('-P', path) if path else ()
    return ('strace', '-qq', '-f', '-o', str(r.home / 'calls'), *path_filter,
            '-e', 'trace=' + call, '-e', 'raw=' + call, '-e', 'inject=' + call + ':' + fault)


def elapsed(start: float, seconds: int, slack: float = 6) -> None:
    observed = time.monotonic() - start
    check(seconds - 1 <= observed <= seconds + slack, f'expected {seconds}s; got {observed:.2f}s')


def receive(kind: str, seconds: int, r: Run) -> None:
    with launch(r) as srv, srv.connect(wait=seconds + 10) as c:
        start = time.monotonic()
        if kind == 'head':
            c.send(b'G')
            c.quiet(5)
            c.send(b'E')  # progress must not reset an absolute deadline
        elif kind == 'body':
            c.send(request(LOOKUP, length=2, expect=True))
            c.interim()
            c.quiet(15)
            c.send(b'{')
        c.end()
        elapsed(start, seconds)
        with srv.connect() as fresh:
            fresh.ask(HEALTH)
    records = [e for e in srv.log() if e['event'] == 'request']
    same(len(records), 2 if kind == 'body' else 1, 'B9: no request before judgement')
    if kind == 'body':
        check(not records[0]['sent'] and 'status' not in records[0], 'unfinished body got a reply')


def sending(progress: bool, r: Run) -> None:
    # Suppress kernel buffering as a variable. Worker sends one real reply, then
    # each send reports either one byte or no progress. More than 150 bytes due.
    seconds = 300 if progress else 60
    fault = 'retval=1:delay_enter=2s' if progress else 'error=EAGAIN:delay_enter=200ms'
    with launch(r, events=r.home / 'events', trace=trace(r, 'sendto', fault + ':when=2+')) as srv, srv.connect(wait=seconds + 15) as c:
        c.ask(HEALTH)
        start = time.monotonic()
        c.send(request(HEALTH))
        try:
            c.end()
        except TimeoutError as error:
            injected = (r.home / 'calls').read_bytes().count(b'INJECTED')
            waited = time.monotonic() - start
            raise AssertionError(f'B9 no EOF at {waited:.2f}s ({injected} send injections)') from error
        elapsed(start, seconds, 10)
    check((r.home / 'calls').read_bytes().count(b'INJECTED') >= 100, 'no repeated send injection')
    records = [e for e in srv.log() if e['event'] == 'request']
    same([e['sent'] for e in records], [True, False], 'B9 send deadline')


def pulse(r: Run) -> None:
    with launch(r) as srv:
        srv.notify.settimeout(17)
        r.keys.unlink()
        begin = time.monotonic()
        same(srv.notify.recv(1024), b'WATCHDOG=1', 'C9 pulse')
        elapsed(begin, 10)
    same([e['usable'] for e in srv.log() if e['event'] == 'keys'], [False], 'pulse must read keys')


def stalled(r: Run) -> None:
    # strace counts per thread: first pulse is a time origin, second stalls.
    with launch(r, events=r.home / 'events', trace=trace(r, 'openat', 'delay_enter=130s:when=2+', 'keys.json')) as srv:
        srv.notify.settimeout(17)
        same(srv.notify.recv(1024), b'WATCHDOG=1', 'first pulse')
        start = time.monotonic()
        srv.exit(70, 150)
        elapsed(start, 120, 24)  # tracer can hold the delayed thread past _exit
        check(any(e['event'] == 'stalled' for e in srv.log()), 'C9 stalled event')
        check(not any(e['event'] == 'stopped' for e in srv.log()), 'stalled reported stopped')


def accept(r: Run) -> None:
    with launch(r, trace=trace(r, 'accept4', 'error=EMFILE:when=1+')) as srv, srv.connect():
        start = time.monotonic()
        srv.exit(70, 75)
        elapsed(start, 60, 10)
        events = srv.log()
        check(any(e['event'] == 'trouble' and e['errno'] == 24 for e in events), 'no EMFILE event')
        check(any(e.get('what') == 'accept' for e in events), 'C9 accept failure')


def cut(r: Run) -> None:
    with launch(r) as srv, srv.connect(wait=32) as c:
        c.send(request(LOOKUP, length=4, expect=True))
        c.interim()
        start = time.monotonic()
        srv.signal()
        c.end()
        elapsed(start, 20)
        srv.exit()
        elapsed(start, 20, 10)
        same(service_end(srv.log()).get('cut'), 1, 'C9 count at stop')


def poison(r: Run) -> None:
    opts = trace(r, 'renameat', 'error=EIO:when=1', 'CURRENT')
    with launch(r, trace=opts, events=r.home / 'events') as srv, srv.connect() as c:
        j = c.ask(LOOKUP, 500, 'internal', body=b'{"spec_id":"m"}')
        check('record' in j['detail'] and 'may' in j['detail'], 'C4 no unknown-effect warning')
        c.ask(HEALTH, 503, 'busy')
        srv.exit(70, 17)
        events = srv.log()
        same([e['what'] for e in events if e['event'] == 'failed'], ['poisoned'], 'C9 poisoned end')
        records = [e for e in events if e['event'] == 'request']
        check(len(records) == 2 and 'cause' in records[0], 'C8 500 without cause')
        same((r.home / 'calls').read_bytes().count(b'INJECTED'), 1, 'C4 never resubmit')


def close_limit(r: Run) -> None:
    lock = r.state / r.init()['store_id'] / 'LOCK'
    opts = trace(r, 'close', 'delay_enter=36s:when=1', str(lock))
    with launch(r, init=False, trace=opts, events=r.home / 'events') as srv:
        start = time.monotonic()
        srv.signal()
        srv.exit(70, 42)
        elapsed(start, 30, 11)
        same(service_end(srv.log())['event'], 'failed', 'C9 stop deadline')
        # The tracer can outlive _exit. Grade the service clock too.
        rows = srv.log()
        span = service_end(rows)['at_ms'] - next(e['at_ms'] for e in rows if e['event'] == 'stopping')
        check(29000 <= span < 35000, f'C9 stop timer {span} ms')


def unread(r: Run) -> None:
    with launch(r) as srv, srv.connect(window=1024, wait=15) as c:
        c.ask(HEALTH)
        # More replies than both TCP buffers together. Observe the writer
        # coming to rest while requests remain; never read even one byte.
        c.send(request(HEALTH, key=None) * 24000)
        until(lambda: srv.output.stat().st_size > 100000, 'response stream', 10)
        last = srv.output.stat().st_size
        for _ in range(30):
            time.sleep(.2)
            if last == srv.output.stat().st_size:
                break
            last = srv.output.stat().st_size
        else:
            raise AssertionError('unread client did not apply backpressure')
        start = time.monotonic()
        srv.signal()
        srv.exit(0, 33)
        elapsed(start, 20, 10)
        same(service_end(srv.log()).get('cut'), 1, 'C9 cut with unread reply')


def cases() -> Iterator[Case]:
    for kind, seconds in [('head', 10), ('body', 60), ('idle', 150)]:
        yield Case(f'time.{kind}-{seconds}', 'B9', 'absolute ' + kind + ' deadline', partial(receive, kind, seconds), True)
    yield Case('time.write-60', 'B9/D1', 'lack of send progress', partial(sending, False), True)
    yield Case('time.write-300', 'B9/D1', 'absolute send limit despite progress', partial(sending, True), True)
    yield Case('time.poison-10', 'C4/C8/C9', 'poison signal, no repeat, unhealthy engine', poison, True)
    yield Case('time.close-30', 'C9', 'stop fails to bound engine shutdown', close_limit, True)
    yield Case('time.unread-20', 'C9', 'nonreading peer turns orderly stop into failure', unread, True)
    yield Case('time.cut-20', 'C9', 'incomplete request held past the stop budget or not counted', cut, True)
    yield Case('time.pulse-10', 'C8/C9', 'pulse reported without key read', pulse, True)
    yield Case('time.stalled-120', 'C9', 'supervisor waits on a stuck key read', stalled, True)
    yield Case('time.accept-60', 'C9/D3', 'permanent acceptance error retains the listener', accept, True)
