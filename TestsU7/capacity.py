"""C7: occupy each counted place behind a 100, not by sleeping after a write."""
from __future__ import annotations

import socket
from collections.abc import Iterator
from contextlib import ExitStack
from typing import Protocol

from TestsU7.live import CATALOG, ENTRY, HEALTH, LOOKUP, MATCHES, ME, Case, Client, Run, launch, request
from TestsU7.machine import check


class Origin(Protocol):
    def connect(self, *, wait: float = 6, window: int = 0) -> Client: ...


def waiting(c: Client, size: int) -> None:
    c.send(request(LOOKUP, length=size, expect=True))
    c.interim()


def peers(srv: Origin, stack: ExitStack) -> list[Client]:
    opened = []
    for _ in range(64):
        c = stack.enter_context(srv.connect())
        c.ask(HEALTH)
        opened.append(c)
    return opened


def connections(r: Run) -> None:
    with launch(r) as srv, ExitStack() as stack:
        clients = peers(srv, stack)
        with srv.connect() as c:
            c.send(request(HEALTH))
            c.quiet(.2)
            clients[0].sock.close()
            c.receive(200, 'health')
            c.ask()


def admission(srv: Origin) -> None:
    with ExitStack() as stack:
        held = [stack.enter_context(srv.connect()) for _ in range(16)]
        for c in held[:4]:
            waiting(c, 65537)
        with srv.connect() as extra:
            extra.ask(LOOKUP, 503, 'busy', length=65537, expect=True)
            extra.end()
        # Failed two-place acquisition must not have reserved a reader.
        for c in held[4:]:
            waiting(c, 65536)
        with srv.connect() as other:
            for path in (CATALOG, ENTRY + b'x', MATCHES, LOOKUP):
                other.ask(path, 503, 'busy')
            other.ask(CATALOG + b'?x=%', 400, 'malformed')
            other.ask(CATALOG + b'?x=1', 503, 'busy')
            other.ask(CATALOG, 401, 'unauthorized', key=None)
            other.ask(HEALTH)
            other.ask(ME)
            # Body finished, W rejected. Re-acquire on that very socket.
            held[0].send(b'{}' + b' ' * 65535)
            held[0].receive(400, 'lookup', 'empty_query')
            waiting(held[0], 65537)
            other.ask(CATALOG, 503, 'busy')
        # A peer vanishing after the 100 returns both places too.
        held[1].sock.shutdown(socket.SHUT_WR)
        held[1].end()
        with srv.connect() as fresh:
            waiting(fresh, 65537)
            fresh.send(b'{}' + b' ' * 65535)
            fresh.receive(400, 'lookup', 'empty_query')
            fresh.ask(CATALOG)
            fresh.ask(ME)
        for c in held[2:]:
            c.sock.shutdown(socket.SHUT_WR)
            c.end()
        held[0].sock.shutdown(socket.SHUT_WR)
        held[0].end()


def room(r: Run) -> None:
    with launch(r) as srv:
        admission(srv)
        admission(srv)  # no leaked space from any of the paths above


def readers_first(r: Run) -> None:
    with launch(r) as srv, ExitStack() as stack:
        held = [stack.enter_context(srv.connect()) for _ in range(16)]
        for c in held:
            waiting(c, 1)
        for _ in range(5):
            with srv.connect() as c:
                c.ask(LOOKUP, 503, 'busy', length=65537, expect=True)
                c.end()
        for c in held[:4]:
            c.send(b'x')
            c.receive(400, 'lookup', 'malformed')
            waiting(c, 65537)
        with srv.connect() as c:
            c.ask(LOOKUP, 503, 'busy', length=1)
            c.end()
        for c in held:
            c.sock.shutdown(socket.SHUT_WR)
            c.end()


def vanish(r: Run) -> None:
    with launch(r) as srv:
        for phase in (b'', b'GET /v1', request(LOOKUP, length=32) + b'{',
                      request(LOOKUP, body=b'{}'), request(HEALTH) * 3):
            with srv.connect() as c:
                c.send(phase)
            with srv.connect() as c:
                c.ask()
        with srv.connect() as c:
            c.send(request(HEALTH) + request(ME, key=None))
            c.sock.shutdown(socket.SHUT_WR)
            c.receive(200, 'health')
            c.receive(401, 'me', 'unauthorized')
            c.end()
        with srv.connect() as c:
            c.send(request(LOOKUP, length=10, expect=True))
            c.interim()
            c.send(b'{}')
            c.sock.shutdown(socket.SHUT_WR)
            c.end()
    check(any(e['event'] == 'request' and not e['sent'] for e in srv.log()), 'C8 verdict with no reply lost')


def cases() -> Iterator[Case]:
    yield Case('room.connections', 'C7', '64th peer waits, or 65th runs before a prior peer leaves', connections)
    yield Case('room.places', 'C2/C7', '4 long, 16 readers, two-place refusal rollback and release on all paths', room)
    yield Case('room.readers-first', 'C7', 'denied reader reserves a long-body place', readers_first)
    yield Case('room.eof', 'B9/B10/C7/C8', 'abort by phase and half-close after two complete requests', vanish)
