"""C8–C9 and D: process exits, notifications, pending peers and signal order."""
from __future__ import annotations

import re
import resource
import signal
import socket
import subprocess
from collections.abc import Iterator
from contextlib import ExitStack
from functools import partial

from TestsU7.capacity import peers
from TestsU7.deadlines import trace
from TestsU7.event_schema import lifecycle, service_end, service_kinds
from TestsU7.live import (ENV, EXIT_WAIT, HEALTH, LOOKUP, ME, Case, Client, Run, launch,
                          request, until)
from TestsU7.machine import check, same


def switched_off(c: Client) -> None:
    try:
        c.end()
    except ConnectionResetError:
        pass  # the waiting socket may never have been accepted


def pending(c: Client) -> None:
    c.send(request(LOOKUP, length=2, expect=True))
    c.interim()
    c.send(b'{')


def finish(c: Client) -> None:
    c.send(b'}')
    c.receive(400, 'lookup', 'empty_query', close=True)
    c.end()


def stop(phase: str, r: Run) -> None:
    opts = ()
    if phase == 'pipeline':
        # Acknowledged first response; the worker is still in sendto with
        # the next bytes in its first receive, before requesting a new head.
        opts = trace(r, 'sendto', 'delay_exit=600ms:when=1')
    if phase == 'backoff':
        opts = trace(r, 'accept4', 'error=EMFILE:when=1+')
    with launch(r, trace=opts) as srv, ExitStack() as stack:
        if phase == 'queued':
            users = peers(srv, stack)
            c = stack.enter_context(srv.connect())
            c.send(request(HEALTH))
            c.quiet(.15)
        else:
            users = []
            c = stack.enter_context(srv.connect())
            if phase in ('body', 'two-signals'):
                pending(c)
            elif phase == 'head':
                c.send(request(HEALTH) + b'GET /v1/m')
                c.receive(200, 'health')
                c.quiet(.08)
            elif phase == 'pipeline':
                c.send(request(HEALTH) + request(ME))
                c.receive(200, 'health')
            elif phase == 'backoff':
                until(lambda: b'"trouble"' in srv.output.read_bytes(), 'D3 backoff')
            else:
                c.ask(HEALTH)
        srv.signal(signal.SIGINT if phase == 'interrupt' else signal.SIGTERM)
        until(lambda: not srv.ready.exists(), 'C9 remove ready before finishing requests')
        if phase == 'two-signals':
            srv.signal(signal.SIGINT)
        if phase in ('body', 'two-signals'):
            finish(c)
        elif phase in ('head', 'pipeline'):
            if phase == 'head':
                c.send(request(ME)[len(b'GET /v1/m'):])
            c.receive(200, 'me', close=True)
            c.end()
        elif phase in ('queued', 'backoff'):
            switched_off(c)
            for idle in users:
                idle.end()
        else:
            c.end()
        srv.exit()
        same(srv.notify.recv(1024), b'STOPPING=1', 'C9 notify stop')
        rows = srv.log()
        lifecycle([e for e in rows if e['event'] != 'trouble'])
        same(service_end(rows).get('cut', 0), 0, 'C9 unnecessary cut')


def listen(r: Run) -> None:
    r.init()
    for address in ('', '127.0.0.1:0', 'explicit'):
        if address == 'explicit':
            with socket.socket() as probe:
                probe.bind(('127.0.0.1', 0))
                address = '127.0.0.1:%d' % probe.getsockname()[1]
        (r.home / 'ready').write_bytes(b'old')
        with launch(r, init=False, listen=address) as srv, srv.connect() as c:
            if address and not address.endswith(':0'):
                same(srv.port, int(address.partition(':')[2]), 'C9 explicit port')
            c.ask(HEALTH)


def usage(r: Run) -> None:
    flag = ['--state', str(r.state)]
    bad = [[], ['--state'], flag + flag, [*flag, '--extra'], [*flag, '--ready-file'],
           [*flag, '--listen', '127.0.0.1:0', '--listen', '127.0.0.1:0'],
           [*flag, '--events', 'a', '--events', 'b'], [*flag, '--ready-file', 'a', '--ready-file', 'b']]
    for address in ['127.0.0.1:65536', '127.0.0.1:-1', '127.0.0.1:1x', '127.0.0.1:', '127.0.0.1:+4',
                    '[::1]:1234', 'localhost:1234', '0.0.0.0:1234', '127.0.0.2:1', '1', '']:
        bad.append([*flag, '--listen', address])
    for args in bad:
        p = subprocess.run([r.exe, 'serve', *args], env=ENV, capture_output=True, timeout=5, cwd=r.home)
        same(p.returncode, 2, f'C9 usage {args!r}')
        check(not list(r.home.iterdir()), 'invalid invocation touched files')


def failed(kind: str, r: Run) -> None:
    with ExitStack() as stack:
        opts = ()
        listen = ''
        if kind != 'absent':
            r.init()
        ready = r.home / 'ready'
        ready.write_bytes(b'old')
        if kind == 'key file':
            r.keys.write_bytes(b'{}')
        elif kind == 'store':
            root = next(path for path in r.state.iterdir() if path.is_dir())
            root.rename(r.home / 'moved')
        elif kind == 'ready file':
            ready.unlink()
            ready.mkdir()
        elif kind == 'port':
            held = stack.enter_context(socket.socket())
            held.bind(('127.0.0.1', 0))
            held.listen()
            listen = '127.0.0.1:%d' % held.getsockname()[1]
        with launch(r, init=False, start=False, trace=opts, listen=listen) as srv:
            if kind == 'ready file':
                same(srv.proc.wait(timeout=EXIT_WAIT), 70, 'C9 ready directory')
                check(not ready.is_file(), 'ready file at failed start')
            else:
                srv.exit(70)
            rows = srv.log()
            check(not any(e['event'] == 'ready' for e in rows), 'C9 ready after failed start')
            if kind == 'absent':
                check(not r.state.exists(), 'C9 serve initialized missing state')
            else:
                check(service_end(rows).get('event') == 'failed', 'no C8 failed event')
                same(service_end(rows)['what'], kind, 'C8 failure reason')
            check(not __import__('select').select([srv.notify], [], [], .05)[0], 'C9 false READY=1')


def before(r: Run) -> None:
    ready = r.home / 'ready'
    ready.write_bytes(b'old')
    options = trace(r, 'openat', 'delay_enter=700ms:when=1', 'keys.json')
    with launch(r, start=False, trace=options, events=r.home / 'events') as srv:
        until(lambda: not ready.exists(), 'old ready file removed before key read')
        srv.signal()
        srv.exit(-signal.SIGTERM)
        check(not srv.events.exists() or not any(e['event'] == 'ready' for e in srv.log()), 'C9 ready before signal handler')


def retry(r: Run) -> None:
    for err in ('EINTR', 'EAGAIN', 'ECONNABORTED', 'ENETUNREACH', 'EMFILE', 'ENOMEM'):
        with launch(r, init=not r.state.exists(), trace=trace(r, 'accept4', f'error={err}:when=1')) as srv:
            with srv.connect(wait=15) as c:
                c.ask(HEALTH)
        rows = srv.log()
        check(b'INJECTED' in (r.home / 'calls').read_bytes(), 'D3 unused fault ' + err)
        same(any(e['event'] == 'trouble' for e in rows), err in ('EMFILE', 'ENOMEM'), 'D3 event ' + err)


def behind(r: Run) -> None:
    # eventfd2 and rt_sigaction also belong to the Lean runtime before main.
    # The first bind is the distinct observable just behind service handlers.
    opts = trace(r, 'bind', 'signal=SIGTERM:when=1')
    with launch(r, start=False, trace=opts, events=r.home / 'events') as srv:
        srv.exit()
        kinds = service_kinds(srv.log())
        same(kinds[-2:], ['stopping', 'stopped'], 'C9 early stop')
        check(b'SIGTERM' in (r.home / 'calls').read_bytes(), 'no signal delivered at bind')


def close_error(r: Run) -> None:
    lock = r.state / r.init()['store_id'] / 'LOCK'
    with launch(r, init=False, trace=trace(r, 'close', 'error=EIO:when=1', str(lock))) as srv:
        srv.signal()
        srv.exit(70)
        rows = srv.log()
        same(service_kinds(rows)[-2:], ['stopping', 'failed'], 'C9 failed close')
        same(service_end(rows)['what'], 'close', 'C8 close reason')


def broken(r: Run) -> None:
    # U4B R1: the kernel cannot claim more output than it was offered. Only
    # a synthetic write result tests this end. No input buffer is involved.
    fd = ''
    for twin in (True, False):
        p = Run(r.exe, r.home / str(twin))
        p.home.mkdir()
        store = p.state / p.init()['store_id']
        calls = p.home / 'calls'
        opts = ('strace', '-qq', '-f', '-s', '0', '-yy', '-o', str(calls), '-e', 'trace=write')
        if not twin:
            opts += ('--trace-fds=' + fd, '-e', 'inject=write:retval=1048576:when=1')
        with launch(p, init=False, trace=opts, events=p.home / 'events') as srv, srv.connect() as c:
            c.send(request(LOOKUP, body=b'{"spec_id":"z"}'))
            if twin:
                c.receive(404, 'lookup', 'miss')
                m = re.search(r'write\((\d+)<' + re.escape(str(store)) + '/', calls.read_text())
                assert m, 'unobserved store write'
                fd = m[1]
            else:
                c.end()
                same(srv.proc.wait(timeout=EXIT_WAIT), 70, 'C9 broken')
                check(any(str(store) + '/' in line and 'INJECTED' in line for line in calls.read_text().splitlines()),
                      'unreached store boundary')
                check(b'broken' in srv.output.read_bytes(), 'C9 missing stderr diagnostic')
                check(not any(e['event'] in ('failed', 'stopped') for e in srv.log()), 'C9 broken event')
                check(not srv.ready.exists(), 'F ready file after engine broken')


def killed(r: Run) -> None:
    with launch(r) as srv:
        text = srv.ready.read_bytes()
        srv.signal(signal.SIGKILL)
        same(srv.proc.wait(timeout=EXIT_WAIT), -signal.SIGKILL, 'C9 killed process')
        same(srv.ready.read_bytes(), text, 'SIGKILL leaves the old ready file')
    # A failed restart must also invalidate the killed process's URL.
    r.keys.unlink()
    with launch(r, init=False, start=False) as restart:
        restart.exit(70)


def no_memory(r: Run) -> None:
    # Limit new mappings in this child alone, after readiness. A pre-reserved
    # mimalloc arena can otherwise serve the entire fixture at RLIMIT_AS=0.
    settings = dict(MIMALLOC_ARENA_RESERVE='0', MIMALLOC_DISALLOW_ARENA_ALLOC='1')
    with launch(r, events=r.home / 'events', settings=settings) as srv, srv.connect() as c:
        c.ask(HEALTH)
        resource.prlimit(srv.pid(), resource.RLIMIT_AS, (0, 0))
        try:
            c.send(request(LOOKUP, body=b'[' + b'0,' * 524286 + b'0]'))
        except ConnectionError:
            pass
        srv.exit(1)
        check(b'memory' in srv.output.read_bytes().lower(), 'C9 no runtime memory diagnostic')
        check(not any(e['event'] in ('failed', 'stopped') for e in srv.log()), 'C9 runtime event')


def cases() -> Iterator[Case]:
    for phase in ('idle', 'interrupt', 'head', 'body', 'two-signals', 'pipeline', 'queued', 'backoff'):
        yield Case('stop.' + phase, 'B7–B10/C9/D2', 'stop during ' + phase, partial(stop, phase))
    yield Case('life.listen', 'C9', 'argument order, stale ready, dynamic and explicit ports', listen)
    yield Case('life.usage', 'C9', 'invalid listen addresses and duplicate flags', usage)
    for kind in ('absent', 'key file', 'store', 'ready file', 'port'):
        yield Case('life.' + kind.replace(' ', '-'), 'C8/C9', 'false readiness on ' + kind, partial(failed, kind))
    yield Case('life.signals', 'C9/D2', 'stop between taking signals and listening', behind)
    yield Case('life.close', 'C8/C9', 'report success after close failed', close_error)
    yield Case('life.broken', 'C9/F', 'impossible store acknowledgement, exit, diagnostic and ready file', broken)
    yield Case('life.killed', 'C9', 'stale ready file survives a failed restart after SIGKILL', killed)
    yield Case('life.no-memory', 'C9', 'runtime memory limit exit, diagnostic and ready file', no_memory)
    yield Case('life.before', 'C9', 'SIGTERM before signal handling', before)
    yield Case('life.retry', 'D3', 'interrupted, transient and resource-refused accept', retry)
