#!/usr/bin/env python3
"""The running service under load (contract docs/contracts/U7-load.md): each window over a copy of
one store, every reply checked, the record judged by itself.

usage: strain.py FVAPI BUILDER dry [WINDOW ...]          seconds each, on tmpfs (stage `serve`)
       strain.py FVAPI BUILDER run RECORD [WINDOW ...]   vflab, sudo: what the record lacks
       strain.py - - judge RECORD
BUILDER = fvapi-store-load. FVAPI_LEAKING, FVAPI_EARLY = the planted programs of W5 + W6
(tests/serve/plants.sh --keep DIR leaking early). rc 1 = a wrong reply, an effect lost or doubled, a missed bar."""

from __future__ import annotations

import gzip
import hashlib
import json
import math
import os
import queue
import random
import shutil
import signal
import socket
import statistics
import subprocess
import sys
import tempfile
import threading
import time
from collections import Counter
from collections.abc import Callable, Iterator
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "store/cost"))
sys.path.insert(0, str(Path(__file__).resolve().parent))
import live
import load
import proxy

Line = dict[str, Any]
KEY = "fvapi_" + "5e" * 6 + "_" + "c3" * 32
BLANKS = b" \t\r\n"
ms = 1_000_000  # ns
now = time.monotonic_ns


# ---- the store as a state

class Shelf:
    """A store's files, read by nobody of the service: every record by its name's digest."""

    def __init__(self, store: Path, known: dict[str, Line] | None = None) -> None:
        self.store, self.known = store, {} if known is None else known
        current = json.loads((store / "CURRENT").read_bytes())
        self.root: Line = self.record(current["generation"])

    def record(self, reference: Line) -> Line:
        name = reference["sha256"]
        if name not in self.known:
            text = (self.store / "records" / name[:2] / name[2:]).read_bytes()
            if hashlib.sha256(text).hexdigest() != name or len(text) != reference["bytes"]:
                raise AssertionError(f"record {name}")
            self.known[name] = json.loads(text)["payload"]
        return self.known[name]

    def items(self, stream: str) -> list[Line]:
        """All of a stream, oldest first."""
        def below(reference: Line) -> Iterator[Line]:
            node = self.record(reference)
            if reference["kind"] == "segment":
                yield from node["items"]
            else:
                for child in node["children"]:
                    yield from below(child["object"])
        head = self.root[stream]
        found = list(below(head["root"])) if "root" in head else []
        if len(found) != head["count"]:
            raise AssertionError(f"{stream}: {len(found)} of {head['count']}")
        return found


def state_of(store: Path) -> Path:
    """The directory that `serve` takes: the store under its own name, a key file for its founder."""
    root = Shelf(store).root
    state = store.parent if store.name == "store" else store.with_name(store.name + ".state")
    state.mkdir(exist_ok=True)
    store.rename(state / root["store_id"])
    keys = {"caller_id": root["caller_id"], "created_ms": 0, "format": "fvapi.keys.v1", "id": KEY.split("_")[1],
            "key_sha256": hashlib.sha256(KEY.encode()).hexdigest(), "store_id": root["store_id"]}
    (state / "keys.json").write_text(json.dumps(keys, separators=(",", ":"), sort_keys=True))
    return state


def store_in(state: Path) -> Path:
    return state / json.loads((state / "keys.json").read_text())["store_id"]


# ---- the service, watched

class Service(live.Service):
    """`apart`: in a control group of its own."""

    def __init__(self, state: Path, *, apart: bool = False, wrap: list[str] | None = None, program: Path = live.FVAPI) -> None:
        self.group: Path | None = None
        home = Path(tempfile.mkdtemp(prefix="run-", dir=state.parent))
        name = f"fvapi-strain-{os.getpid()}-{home.name}.scope"
        if apart:
            settings = [f"--setenv={key}={value}" for key, value in live.ENV.items() if key.startswith("MIMALLOC")]
            wrap = ["sudo", "systemd-run", "--scope", "--quiet", f"--unit={name}", f"--uid={os.getuid()}", f"--gid={os.getgid()}",
                    "--slice=fvapi_gate.slice", *settings, "--"]
        super().__init__(state, wrap=wrap, home=home, program=program, opens=3600)
        if not self.port:
            raise RuntimeError(f"no service: {self.log.read_text() if self.log.exists() else ''}")
        self.pid = self.process.pid
        if apart:
            shown = subprocess.run(["systemctl", "show", "-P", "ControlGroup", name], capture_output=True, text=True, check=True).stdout.strip()
            self.group = Path("/sys/fs/cgroup" + shown)
            self.pid = int((self.group / "cgroup.procs").read_text().split()[0])
        elif wrap:
            self.pid = int(Path(f"/proc/{self.pid}/task/{self.pid}/children").read_text().split()[0])

    def look(self) -> Line:
        status = dict(line.split(":", 1) for line in Path(f"/proc/{self.pid}/status").read_text().splitlines())
        said: Line = {key: int(status[name].split()[0]) * scale for key, name, scale in
                      [("anon", "RssAnon", 1024), ("peak", "VmHWM", 1024), ("threads", "Threads", 1)]}
        said["files"] = len(os.listdir(f"/proc/{self.pid}/fd"))
        said["cpu_ms"] = sum(map(int, Path(f"/proc/{self.pid}/stat").read_text().rsplit(")", 1)[1].split()[11:13])) * 1000 // os.sysconf("SC_CLK_TCK")
        if self.group:
            said["group_peak"] = int((self.group / "memory.peak").read_text())
            parts = dict(line.split() for line in (self.group / "memory.stat").read_text().splitlines())
            said["group"] = {key: int(parts[key]) for key in ("anon", "file", "kernel", "sock")}
        return said

    def peak_from_here(self) -> None:
        Path(f"/proc/{self.pid}/clear_refs").write_text("5")

    def send(self, number: int) -> None:
        os.kill(self.pid, number)

    def ended(self, timeout: float = 40) -> int:
        return self.process.wait(timeout)

    def queued(self) -> int:
        """Connections in whose way out ≥ 1 MiB waits: whoever fills it further is held."""
        port, held = f":{self.port:04X}", 0
        for line in Path("/proc/net/tcp").read_text().splitlines()[1:]:
            fields = line.split()
            held += fields[1].endswith(port) and fields[3] == "01" and int(fields[4].split(":")[0], 16) >= 2**20
        return held


# ---- the client

@dataclass
class Row:
    """One request: times in ns of this machine's monotonic clock, 0 = it never came so far."""
    kind: str
    data: bytes
    wants: Any = None
    due: int = 0
    given: int = 0
    taken: int = 0
    sent: int = 0
    first: int = 0
    last: int = 0
    status: int = 0
    body: bytes = b""
    lost: str = ""
    age: int = 0  # ms: of the cursor that it brings

    def waited(self) -> float:
        return (self.last - self.due) / ms


class Peer:
    """A connection that is used again + again, as a proxy does; one that ended between two requests is made anew."""

    def __init__(self, port: int) -> None:
        self.port, self.held = port, b""
        self.socket: socket.socket | None = None

    def ask(self, row: Row, timeout: float = 90, again: bool = True) -> Row:
        row.taken = now()
        while True:
            fresh = self.socket is None
            try:
                if self.socket is None:
                    self.socket, self.held = socket.create_connection(("127.0.0.1", self.port), timeout=timeout), b""
                self.socket.sendall(row.data)
                row.sent = now()
                self.reply(row)
                return row
            except OSError as error:
                self.end()
                if fresh or not again or row.first or isinstance(error, TimeoutError):
                    row.lost = f"{type(error).__name__} {error}"
                    return row

    def more(self, row: Row) -> None:
        assert self.socket
        piece = self.socket.recv(1 << 18)
        row.first = row.first or now()
        if not piece:
            row.first = 0 if not self.held else row.first
            raise ConnectionError("ended")
        self.held += piece

    def reply(self, row: Row) -> None:
        while b"\r\n\r\n" not in self.held:
            self.more(row)
        head, self.held = self.held.split(b"\r\n\r\n", 1)
        lines = head.lower().split(b"\r\n")
        length = next(int(line[15:]) for line in lines if line.startswith(b"content-length:"))
        while len(self.held) < length:
            self.more(row)
        row.last = now()
        row.status, row.body, self.held = int(head[9:12]), self.held[:length], self.held[length:]
        if b"connection: close" in lines:
            self.end()

    def end(self) -> None:
        if self.socket:
            self.socket.close()
        self.socket = None


def get(target: str) -> bytes:
    return live.request("GET", target, KEY)


def lookup(keys: Line, blanks: bytes = b"", limit: int = 100) -> bytes:
    return live.request("POST", f"/v1/lookup?limit={limit}", KEY, json.dumps(keys).encode() + blanks)


def mark(number: int) -> bytes:
    """Twelve blanks that no other number has."""
    return bytes(BLANKS[number >> 2 * i & 3] for i in range(12))


class Mix:
    """What is asked, drawn from a seed. Of the library: `entries` = spec id -> entry id; the crowd's list has a second page."""
    SHARES = (("crowd", 100), ("hit", 400), ("new", 125), ("old", 125), ("entry", 100), ("catalog", 50), ("matches", 50), ("me", 50))
    counter = iter(range(1 << 24))  # of bodies: every one in a run is another
    cursor: tuple[str, int] = ("", 0)  # the newest that a reply brought, when
    whole = 0  # entries of the catalog, less its last: the widest needs a page of its own

    def __init__(self, entries: dict[str, str], seed: str) -> None:
        self.entries, self.seed, self.pick = entries, seed, random.Random(seed)
        self.specs, self.fresh = sorted(entries), 0

    def draw(self, kinds: tuple[tuple[str, int], ...] = SHARES) -> Row:
        kind = self.pick.choices([kind for kind, _ in kinds], [share for _, share in kinds])[0]
        body = mark(next(Mix.counter))
        match kind:
            case "crowd":
                return Row(kind, lookup({"spec_id": "crowd.000"}, body), "crowd")
            case "hit":
                spec = self.pick.choice(self.specs)
                return Row(kind, lookup({"spec_id": spec}, body), self.entries[spec])
            case "new" | "old":
                self.fresh += 1
                spec = f"new.{self.seed}.{self.fresh}" if kind == "new" else f"old.{self.pick.randrange(50)}"
                return Row(kind, lookup({"spec_id": spec}, body), spec)
            case "entry":
                entry = self.entries[self.pick.choice(self.specs)]
                return Row(kind, get(f"/v1/entries/{entry}"), entry)
            case "catalog":
                return Row(kind, get("/v1/catalog?limit=100"), min(100, Mix.whole))
            case "matches":
                return Row(kind, b"")
            case "health":
                return Row(kind, live.request("GET", "/v1/health"))
            case "refused":
                return Row(kind, live.request("GET", "/v1/me"))
        return Row("me", get("/v1/me"))


def send(peer: Peer, row: Row) -> Row:
    if row.kind == "matches":
        cursor, since = Mix.cursor
        row.data, row.age = get(f"/v1/lookup/matches?cursor={cursor}&limit=100"), (now() - since) // ms
    peer.ask(row)
    if row.kind == "crowd" and row.status == 200:
        Mix.cursor = json.loads(row.body)["other_matches"]["next_cursor"], row.last
    return row


READS = ("entry", "catalog", "matches", "me", "health")
LOOKUPS = ("crowd", "hit", "new", "old")


def wrong(row: Row, rows: dict[str, str]) -> str:
    """What is wrong with the reply. `rows` = the row that each missing key has."""
    if row.lost:
        return row.lost
    value = json.loads(row.body)
    if row.status == 503:
        return "" if value["error"] == "busy" else "503"
    if row.status != {"new": 404, "old": 404, "refused": 401}.get(row.kind, 200):
        return f"{row.status} {row.body[:200]!r}"
    match row.kind:
        case "crowd":
            good = value["entry"] == "crowd" and value["other_matches"]["count"] == value["revision"] - 1 and len(value["other_matches"]["items"]) == 100
        case "hit":
            good = value["entry"] == row.wants
        case "new" | "old":
            good = value["error"] == "miss" and rows.setdefault(row.wants, value["row"]["id"]) == value["row"]["id"]
        case "entry":
            good = value["id"] == row.wants
        case "catalog":
            good = len(value["entries"]) == row.wants
        case "matches":
            good = value["count"] > 100 and len(value["items"]) == value["count"] - 100
        case "me":
            good = set(value) == {"caller_id"}
        case "health":
            good = value["status"] == "ok"
        case _:
            good = value["error"] == "unauthorized"
    counts = [len(value[name]) for name in ("entries", "items") if name in value]
    return "" if good else f"{counts} wanted {row.wants}: {row.body[:200]!r}"


def judged(asked: list[Row]) -> list[str]:
    rows: dict[str, str] = {}
    return [f"{row.kind}: {why}" for row in asked if (why := wrong(row, rows))]


def rank(times: list[float], share: float) -> float:
    """Nearest rank."""
    return sorted(times)[max(0, math.ceil(share * len(times)) - 1)] if times else 0.0


def figures(asked: list[Row]) -> Line:
    """By kind: count, refusals, quantiles of the latency in ms of what was not refused."""
    said: Line = {}
    for name, kinds in [*((kind, (kind,)) for kind, _ in Mix.SHARES), ("health", ("health",)), ("reads", READS), ("lookups", LOOKUPS)]:
        mine = [row for row in asked if row.kind in kinds]
        times = [row.waited() for row in mine if row.last and row.status != 503]
        if mine:
            said[name] = {"count": len(mine), "busy": sum(row.status == 503 for row in mine), "p50": round(rank(times, 0.5), 2), "p95": round(rank(times, 0.95), 2),
                          "p99": round(rank(times, 0.99), 2), "most": round(max(times, default=0), 2)}
    return said


def open_loop(port: int, tape: list[tuple[float, Row]], peers: int) -> tuple[list[Row], Line]:
    """Each request at its time, whatever became of the others; the first free connection takes it."""
    waiting: queue.SimpleQueue[Row | None] = queue.SimpleQueue()

    def serve() -> None:
        peer = Peer(port)
        while row := waiting.get():
            send(peer, row)
        peer.end()

    threads = [threading.Thread(target=serve) for _ in range(peers)]
    for thread in threads:
        thread.start()
    begin, used = now() + 50 * ms, time.process_time()
    for at, row in tape:
        row.due = begin + int(at * 1e9)
        while (left := row.due - now()) > 0:
            time.sleep(left / 1e9)
        row.given = now()
        waiting.put(row)
    behind = sum(not row.last for _, row in tape)
    for _ in threads:
        waiting.put(None)
    for thread in threads:
        thread.join()
    asked = [row for _, row in tape]
    late = [(row.given - row.due) / ms for row in asked]
    end = asked[-1].due
    return asked, {"late_p99": round(rank(late, 0.99), 2), "late_most": round(max(late), 2), "behind": behind,
                   "unanswered_10s": sum(row.last == 0 or row.last > end + 10_000 * ms for row in asked),
                   "for_a_connection_most": round(max((row.taken - row.given) / ms for row in asked), 2), "client_cpu_s": round(time.process_time() - used, 1)}


def tape_of(mix: Mix, seconds: float, rate: float = 20) -> list[tuple[float, Row]]:
    at, tape = 0.0, []
    while (at := at + mix.pick.expovariate(rate)) < seconds:
        tape.append((at, mix.draw()))
    return tape


def library(port: int) -> dict[str, str]:
    """Of each entry: its first target's spec id -> its id, by the catalog. One crowd's cursor, the fifty old misses."""
    peer, found, cursor, Mix.whole = Peer(port), {}, "", 0
    while True:
        page = json.loads(peer.ask(Row("catalog", get(f"/v1/catalog?limit=1000{cursor}"))).body)
        found |= {f"{entry['id']}.000": entry["id"] for entry in page["entries"]}
        Mix.whole += len(page["entries"])
        if "next_cursor" not in page:
            break
        cursor = f"&cursor={page['next_cursor']}"
    Mix.whole -= 1
    del found["crowd.000"], found["widest.000"]
    send(peer, Row("crowd", lookup({"spec_id": "crowd.000"}, mark(next(Mix.counter)))))
    for n in range(50):
        peer.ask(Row("old", lookup({"spec_id": f"old.{n}"}, mark(next(Mix.counter)))))
    peer.end()
    return found


# ---- W1, W2, W3: steady, full, behind the proxy

class Holders:
    """Connections that hold what they can as slowly as they can; each is begun anew when it ends."""

    def __init__(self, port: int, heads: int, idle: int, bodies: int, blocked: int, spread: float) -> None:
        self.port, self.over, self.held, self.spread = port, threading.Event(), Counter[str](), spread
        self.lock, self.seen = threading.Lock(), list[Line]()
        works = [(self.head, heads), (self.idle, idle), (self.body, bodies), (self.blocked, blocked)]
        self.threads = [threading.Thread(target=self.again, args=(work,)) for work, count in works for _ in range(count)]

    def again(self, work: Callable[[socket.socket], None]) -> None:
        name = work.__name__
        self.over.wait(random.uniform(0, self.spread))  # not all of them begin anew at once
        while not self.over.is_set():
            line = socket.socket()
            if name == "blocked":
                line.setsockopt(socket.SOL_SOCKET, socket.SO_RCVBUF, 4096)
            try:
                line.connect(("127.0.0.1", self.port))
                if name == "body":  # held from the verdict on: its places are taken
                    line.sendall(live.request("POST", "/v1/lookup", KEY, more="content-length: 100000\r\nexpect: 100-continue\r\n"))
                    line.settimeout(20)
                    if not line.recv(100).startswith(b"HTTP/1.1 100"):
                        self.over.wait(0.5)
                        continue
                with self.lock:
                    self.held[name] += 1
                try:
                    work(line)
                finally:
                    with self.lock:
                        self.held[name] -= 1
            except OSError:
                pass
            finally:
                line.close()

    def drip(self, line: socket.socket, piece: bytes) -> None:
        """A piece a second, until the service ends it."""
        line.setblocking(False)
        while not self.over.wait(1):
            line.send(piece)
            try:
                line.recv(1000)
                return
            except BlockingIOError:
                pass

    def head(self, line: socket.socket) -> None:
        line.sendall(b"GET /v1/me HTTP/1.1\r\nhost: a\r\nx-slow: ")
        self.drip(line, b"a")

    def body(self, line: socket.socket) -> None:
        self.drip(line, b" " * 1024)

    def idle(self, line: socket.socket) -> None:
        self.over.wait(140)

    def blocked(self, line: socket.socket) -> None:
        """Six replies of 1.8 MB, none of them taken; gone before the service gives it up (60 s)."""
        line.sendall(get("/v1/entries/widest") * 6)
        self.over.wait(random.uniform(40, 55))

    def __enter__(self) -> Holders:
        for thread in self.threads:
            thread.start()
        return self

    def __exit__(self, *_: object) -> None:
        self.over.set()
        for thread in self.threads:
            thread.join()

    def look(self, service: Service) -> None:
        with self.lock:
            self.seen.append({**self.held, "queued": service.queued()})

    def exposed(self, held: int, readers: int) -> bool:
        """At every look so many were held, so many of them on a reader's place."""
        return bool(self.seen) and all(sum(look.get(name, 0) for name in ("head", "idle", "body")) + look["queued"] >= held and
                                       look.get("body", 0) + look["queued"] >= readers for look in self.seen)


def steady(service: Service, mix: Mix, seconds: float, held: bool, spread: float) -> Line:
    """W1; `held` = W1h: 38 connections beside it that hold what they can."""
    count = (20, 12, 3, 3) if held else (0, 0, 0, 0)
    with Holders(service.port, *count, spread=spread) as holders:
        time.sleep(spread + 2 if held else 0)
        over = threading.Event()

        def watch() -> None:
            while not over.wait(1):
                holders.look(service)

        thread = threading.Thread(target=watch)
        thread.start()
        asked, client = open_loop(service.port, tape_of(mix, seconds), 20)
        over.set()
        thread.join()
    exposed = not held or holders.exposed(34, 5)
    return {"asked": asked, "wrong": judged(asked), "figures": figures(asked), "client": client, "exposed": exposed,
            "held": [min((look.get(name, 0) for look in holders.seen), default=0) for name in ("head", "idle", "body", "queued")] if held else []}


def newcomer(service: Service, seconds: float) -> Line:
    """64 connections that are never idle have every thread; a 65th waits until one of them ends."""
    over, faults = [threading.Event() for _ in range(64)], list[str]()

    def one(n: int) -> None:
        peer = Peer(service.port)
        while not over[n].is_set():
            if why := wrong(peer.ask(Row("me", get("/v1/me"))), {}):
                faults.append(why)
        peer.end()

    threads = [threading.Thread(target=one, args=(n,)) for n in range(64)]
    for thread in threads:
        thread.start()
    time.sleep(seconds)
    late = Row("health", live.request("GET", "/v1/health"))
    threads.append(threading.Thread(target=Peer(service.port).ask, args=(late,)))
    threads[-1].start()
    time.sleep(seconds)
    waits, freed = not late.last, now()
    over[0].set()
    threads[-1].join()
    for each in over:
        each.set()
    for thread in threads:
        thread.join()
    if why := wrong(late, {}):
        faults.append(why)
    return {"wrong": faults, "exposed": waits, "newcomer_behind_ms": round((late.last - freed) / ms, 1)}


def full(service: Service, entries: dict[str, str], seconds: float) -> Line:
    """W2: 64 connections that ask as fast as they are answered."""
    begin, asked, lock = time.monotonic(), list[Row](), threading.Lock()

    def one(n: int) -> None:
        peer, mix, mine = Peer(service.port), Mix(entries, f"full.{begin}.{n}"), list[Row]()
        while time.monotonic() < begin + seconds:
            row = mix.draw()
            row.due = now()
            mine.append(send(peer, row))
        peer.end()
        with lock:
            asked.extend(mine)

    threads = [threading.Thread(target=one, args=(n,)) for n in range(64)]
    for thread in threads:
        thread.start()
    for thread in threads:
        thread.join()
    good = sum(row.kind in LOOKUPS and row.status in (200, 404) for row in asked)
    end = int((begin + seconds) * 1e9)
    return {"asked": asked, "wrong": judged(asked), "figures": figures(asked), "lookups_a_second": round(good / seconds, 1),
            "unanswered_10s": sum(row.last > end + 10_000 * ms for row in asked)}


def proxied(service: Service, entries: dict[str, str], caddy: Path, seconds: float, clients: int, bound: str) -> Line:
    """W3: so many clients behind Caddy."""
    work = Path(tempfile.mkdtemp(prefix="caddy-"))
    config = proxy.PROXY.replace("ORIGIN", str(service.port)).replace("LOG", str(work / "log")).replace("keepalive 2m", f"keepalive 2m\n{bound}")
    front = proxy.Caddy(caddy, work, config, "front")
    try:
        asked, lock, end = list[Row](), threading.Lock(), time.monotonic() + seconds

        def one(n: int) -> None:
            peer, mix, mine = Peer(front.port), Mix(entries, f"proxied.{n}"), list[Row]()
            while time.monotonic() < end:
                row = mix.draw()
                row.due = now()
                mine.append(send(peer, row))
            peer.end()
            with lock:
                asked.extend(mine)

        threads = [threading.Thread(target=one, args=(n,)) for n in range(clients)]
        for thread in threads:
            thread.start()
        for thread in threads:
            thread.join()
        return {"wrong": judged(asked), "figures": figures(asked), "count": len(asked)}
    finally:
        front.stop()
        shutil.rmtree(work, ignore_errors=True)


# ---- W4: every place at its worst

def shapes(size: int = 2**20) -> dict[str, bytes]:
    """Bodies of the greatest length that a lookup may bring, each dear in another way."""
    def many(one: Callable[[int], str], opening: str = "[", closing: str = "]") -> bytes:
        parts, room, n = list[str](), size - len(opening) - len(closing) + 1, 0
        while (room := room - len(part := one(n)) - 1) >= 0:
            parts.append(part)
            n += 1
        return (opening + ",".join(parts) + closing).encode()
    return {
        "numbers": many(lambda _: "0"), "lists": many(lambda _: "[]"), "strings": many(lambda _: '"a"'),
        "names": many(lambda n: f'"{n:x}":0', "{", "}"), "depth": many(lambda _: "[" * 30 + "]" * 30),
        "escapes": many(lambda _: '"' + "\\u00e9" * 9 + '"'), "legal": b'{"spec_id":"crowd.000"}'.ljust(size),
    }


class Stuck:
    """So many readers whose replies nobody takes."""

    def __init__(self, service: Service, count: int) -> None:
        self.lines, end = list[socket.socket](), time.monotonic() + 30
        for _ in range(count):
            line = socket.socket()
            line.setsockopt(socket.SOL_SOCKET, socket.SO_RCVBUF, 4096)
            line.connect(("127.0.0.1", service.port))
            line.sendall(get("/v1/entries/widest") * 6)
            self.lines.append(line)
        while (held := service.queued()) < count and time.monotonic() < end:
            time.sleep(0.02)
        self.held = held

    def end(self) -> None:
        for line in self.lines:
            line.close()


def places(service: Service, mix: Mix, bodies: dict[str, bytes], cursors: int, quiet: float, expiry: float) -> Line:
    """W4."""
    def warm(n: int) -> None:
        peer = Peer(service.port)
        for kinds in Mix.SHARES:
            for _ in range(3):  # a refusal for want of a place warms nothing
                if send(peer, Mix(mix.entries, f"warm.{n}").draw((kinds,))).status != 503:
                    break
                time.sleep(0.05 * (n % 8 + 1))
        time.sleep(1)  # all 64 threads have one
        peer.end()

    threads = [threading.Thread(target=warm, args=(n,)) for n in range(64)]
    for thread in threads:
        thread.start()
    for thread in threads:
        thread.join()
    time.sleep(quiet)
    said: Line = {"rest": service.look(), "wrong": [], "exposed": True, "rise": {}, "body_ms": {}}

    def risen(name: str) -> None:
        said["rise"][name] = service.look()["peak"] - said["rest"]["anon"]

    # (a) every reader's place behind a reply that nobody takes.
    service.peak_from_here()
    stuck = Stuck(service, 16)
    turned_away = Peer(service.port).ask(mix.draw((("hit", 1),)))
    said["exposed"] &= stuck.held == 16 and turned_away.status == 503
    risen("readers")
    stuck.end()

    # (b) 12 of them, four long bodies that end at once, 48 others.
    def beside(name: str, body: bytes) -> None:
        time.sleep(1)
        service.peak_from_here()
        stuck, over = Stuck(service, 12), threading.Event()

        def small() -> None:
            peer = Peer(service.port)
            while not over.is_set():
                if row_wrong := wrong(peer.ask(Row("health", live.request("GET", "/v1/health"))), {}):
                    said["wrong"].append(row_wrong)
            peer.end()

        others = [threading.Thread(target=small) for _ in range(48)]
        for thread in others:
            thread.start()
        lines = [Peer(service.port) for _ in range(4)]
        for line in lines:
            line.socket = socket.create_connection(("127.0.0.1", service.port), timeout=90)
            line.socket.sendall(live.request("POST", "/v1/lookup", KEY, more=f"content-length: {len(body)}\r\nexpect: 100-continue\r\n"))
        for line in lines:
            assert line.socket
            if not (word := line.socket.recv(25)).startswith(b"HTTP/1.1 100"):
                said["exposed"] = False
                said["wrong"].append(f"{name}: {word!r}")
            line.socket.sendall(body[:-1])
        rows, gate = [Row(name, body[-1:]) for _ in lines], threading.Barrier(4)

        def last(line: Peer, row: Row) -> None:
            gate.wait()
            row.due = now()
            line.ask(row, again=False)

        ends = [threading.Thread(target=last, args=pair) for pair in zip(lines, rows, strict=True)]
        for thread in ends:
            thread.start()
        for thread in ends:
            thread.join()
        said["exposed"] &= stuck.held == 12
        risen(name)
        for row in rows:
            if row.lost or row.status != (200 if name.startswith("legal") else 400):
                said["wrong"].append(f"{name}: {row.lost or row.status} {row.body[:100]!r}")
        said["body_ms"][name] = round(max(row.waited() for row in rows))
        over.set()
        for thread in others:
            thread.join()
        stuck.end()
        for line in lines:
            line.end()

    for name, body in bodies.items():
        beside(name, body)
    # (c) the dearest beside a full table of cursors, each on a root of its own.
    dearest = max(bodies, key=lambda name: said["rise"][name])

    def draws(n: int) -> None:
        peer = Peer(service.port)
        for _ in range(cursors // 8):
            row = peer.ask(Row("crowd", lookup({"spec_id": "crowd.000"}, mark(next(Mix.counter)), 1)))
            if row.status != 200:
                said["wrong"].append(f"a cursor: {row.status} {row.lost}")
        peer.end()

    threads = [threading.Thread(target=draws, args=(n,)) for n in range(8)]
    for thread in threads:
        thread.start()
    for thread in threads:
        thread.join()
    beside(f"{dearest} beside {cursors} cursors", bodies[dearest])
    time.sleep(quiet)
    said["behind"] = service.look()
    if expiry:
        time.sleep(expiry - quiet)
        send(Peer(service.port), Row("catalog", get("/v1/catalog?limit=1")))
        time.sleep(1)
        said["expired"] = service.look()
    return said


# ---- W5: a day

DAY = (("me", 250), ("catalog", 100), ("entry", 250), ("health", 200), ("refused", 200))


def day(services: dict[str, Service], mix: Mix, looks_: int, each: float, rate: float) -> Line:
    """So many quiet looks at each, `each` seconds of requests between them; "alone" is asked nothing."""
    said: Line = {name: [service.look()] for name, service in services.items()}
    said["wrong"], said["count"], said["seconds"] = [], 0, each

    def ask(name: str, service: Service, n: int) -> None:
        mine = Mix(mix.entries, f"day.{name}.{n}")
        tape, at = list[tuple[float, Row]](), 0.0
        while (at := at + mine.pick.expovariate(rate)) < each:
            tape.append((at, mine.draw(DAY)))
        asked, _ = open_loop(service.port, tape, 8)
        for _ in range(int(each * rate / 20)):  # connections that break off in a head
            with socket.create_connection(("127.0.0.1", service.port)) as line:
                line.sendall(b"GET /v1/me HTTP/1.1\r\nho")
        said["wrong"] += judged(asked)
        said["count"] += len(asked)

    for n in range(looks_):
        threads = [threading.Thread(target=ask, args=(name, service, n)) for name, service in services.items() if name != "alone"]
        for thread in threads:
            thread.start()
        for thread in threads:
            thread.join()
        time.sleep(3)
        for name, service in services.items():
            said[name].append(service.look())
    return said


def slope(looks_: list[Line], key: str = "anon") -> float:
    """What the last eighth of the looks has over the second one: medians."""
    part = max(1, len(looks_) // 8)
    return statistics.median(look[key] for look in looks_[-part:]) - statistics.median(look[key] for look in looks_[part:2 * part])


# ---- W6: what was told is on record

def effects(before: Shelf, after: Shelf, asked: list[Row]) -> list[str]:
    """B9: each lookup that was told has one request + one answer, with what it was told; one that was refused none; one that nobody was
    told of one or none; nothing else has come, nothing old has changed."""
    found, fresh = list[str](), dict[str, list[Line]]()
    for stream in ("authority", "requests", "answers", "changes"):
        old, new = before.items(stream), after.items(stream)
        fresh[stream] = new[len(old):]
        if new[:len(old)] != old:
            found.append(f"{stream}: another history")
    sent = {hashlib.sha256(row.data.split(b"\r\n\r\n", 1)[1]).hexdigest(): row for row in asked}
    requests, answers = dict[str, list[str]](), dict[str, list[Line]]()
    for reference in fresh["requests"]:
        body = after.record(after.record(reference)["content"])["body"]["sha256"]
        requests.setdefault(body, []).append(reference["sha256"])
    for reference in fresh["answers"]:
        answer = after.record(reference)
        answers.setdefault(answer["request"]["sha256"], []).append(answer)
    found += [f"on record, never sent: {body}" for body in requests if body not in sent]
    rows, misses = dict[str, Line](), Counter[str]()
    for reference in after.items("changes"):
        row = after.record(reference)
        rows[row["id"]] = row
    for reference in after.items("answers"):
        result = after.record(reference)["result"]
        misses[json.dumps(result.get("keys"), sort_keys=True)] += result.get("outcome") == "miss"  # a check has neither
    for body, row in sent.items():
        mine = requests.get(body, [])
        made = [answer["result"] for request in mine for answer in answers.get(request, [])]
        what = f"{row.kind} told {row.status or 'nothing'}"
        if len(mine) > 1 or len(made) != len(mine):
            found.append(f"{what}: {len(mine)} requests, {len(made)} answers on record")
        elif row.status in (200, 404) and not mine:
            found.append(f"{what}: nothing on record")
        elif row.status not in (0, 200, 404) and mine:
            found.append(f"{what}: on record all the same")
        elif row.status == 200:
            value = json.loads(row.body)
            if made[0].get("entry") != {"id": value["entry"], "revision": value["revision"]}:
                found.append(f"{what}: {value['entry']}, on record {made[0]}")
        elif row.status == 404:
            its = rows.get(json.loads(row.body)["row"]["id"])
            keys = json.dumps(made[0]["keys"], sort_keys=True)
            if made[0]["outcome"] != "miss" or not its or json.dumps(after.record(its["origin"])["keys"], sort_keys=True) != keys or its["count"] != misses[keys]:
                found.append(f"{what}: row {its and its['count']} for {misses[keys]} misses of {keys}")
    return found


KILLED = (("crowd", 1), ("hit", 3), ("new", 3), ("old", 3))


def ended(state: Path, entries: dict[str, str], number: int, seconds: float, known: dict[str, Line], program: Path) -> Line:
    """16 connections that look up as fast as they can, a signal among them, then the ledger."""
    before, asked, lock = Shelf(store_in(state), known), list[Row](), threading.Lock()
    service = Service(state, program=program)
    begin = time.monotonic()

    def one(n: int) -> None:
        peer, mix, mine = Peer(service.port), Mix(entries, f"ended.{begin}.{n}"), list[Row]()
        while not mine or not mine[-1].lost:
            mine.append(peer.ask(mix.draw(KILLED), again=False))
        with lock:
            asked.extend(mine)

    threads = [threading.Thread(target=one, args=(n,)) for n in range(16)]
    for thread in threads:
        thread.start()
    time.sleep(seconds)
    service.send(number)
    code = service.ended()
    for thread in threads:
        thread.join()
    after = Shelf(store_in(state), known)
    found = effects(before, after, asked) + [why for why in judged([row for row in asked if not row.lost])]
    last = service.events()[-1]["event"]
    if (code, last == "stopped") != ((0, True) if number == signal.SIGTERM else (-9, False)):
        found.append(f"exit {code} behind {last}")
    return {"wrong": found, "told": sum(row.status in (200, 404) for row in asked), "untold": sum(bool(row.lost) for row in asked),
            "untold_on_record": len(after.items("answers")) - len(before.items("answers")) - sum(row.status in (200, 404) for row in asked),
            "generations": after.root["number"] - before.root["number"]}


def held(state: Path, entries: dict[str, str], behind: bool, program: Path) -> Line:
    """The commit of one lookup stands still, before CURRENT has its new name or behind it, + the process is killed there."""
    before = Shelf(store_in(state))
    hold = ["strace", "-qq", "-f", "-o", "/dev/null", "-P", "CURRENT", "-e", "trace=renameat"]
    service = Service(state, wrap=[*hold, "-e", f"inject=renameat:delay_{'exit' if behind else 'enter'}=4s:when=1"], program=program)
    row = Peer(service.port).ask(Mix(entries, f"held.{time.time()}").draw((("hit", 1),)), timeout=2, again=False)
    service.send(signal.SIGKILL)
    service.ended()
    after = Shelf(store_in(state))
    found, on_record = effects(before, after, [row]), len(after.items("answers")) - len(before.items("answers"))
    if row.status or on_record != int(behind):
        found.append(f"held {'behind' if behind else 'before'} the name: told {row.status or 'nothing'}, {on_record} on record")
    return {"wrong": found}


# ---- the campaign

def built(builder: str, at: load.Plain, name: str, stock: int, cycles: int) -> None:
    store = at.new(name)
    for step in (("stock", store, stock, "a"), ("grow", store, 64, cycles), ("crowd", store, 130)):
        said = load.ran(builder, *step)
        if said["rc"]:
            raise SystemExit(f"strain: {step[0]}: {said['tail']}")
    at.keep(name, "S")


def written(record: Path | None, name: str, said: Line) -> None:
    asked = said.pop("asked", [])
    told = {key: said[key] for key in ("rise", "body_ms", "lookups_a_second", "unanswered_10s", "newcomer_behind_ms", "client", "held", "count", "told", "untold", "untold_on_record") if key in said}
    print(f"{time.strftime('%T', time.gmtime())} {name} wrong={len(said['wrong'])} {'' if said.get('exposed', True) else 'NOT EXPOSED '}{json.dumps(told)}", flush=True)
    for why in said["wrong"][:3]:
        print(f"  {why[:300]}")
    if record:
        with record.open("a") as out:
            out.write(json.dumps({"step": name, **said}) + "\n")
        if isinstance(asked, list):
            with gzip.open(record.with_name(f"{record.name}.{name}.tsv.gz"), "wt") as out:
                out.write("kind\tdue\tgiven\ttaken\tsent\tfirst\tlast\tstatus\tbytes\tage_ms\n")
                out.writelines(f"{r.kind}\t{r.due}\t{r.given}\t{r.taken}\t{r.sent}\t{r.first}\t{r.last}\t{r.status}\t{len(r.body)}\t{r.age}\n" for r in asked)


# ---- the windows

@dataclass
class Here:
    """Where the stores are; `apart`: each service in a control group of its own; `more`: seconds where a dry run takes one."""
    at: load.Plain
    apart: bool
    small: bool
    caddy: Path = Path(__file__).resolve().parents[2] / ".tools/bin/caddy"
    memory: Path = Path("/dev/shm")
    known: dict[str, Line] = field(default_factory=dict)

    def state(self, window: str) -> Path:
        return state_of(self.at.copy("strain", "S", window))

    def drop(self, state: Path) -> None:
        """The copy that a state is of."""
        if isinstance(self.at, load.Zfs):
            self.at.drop(state / "store")
        else:
            shutil.rmtree(state)

    def scaled(self, full_: float, dry: float) -> float:
        return dry if self.small else full_


Window = Iterator[tuple[str, Line]]


def over(service: Service) -> list[str]:
    """It ends as it was asked to, with nothing on record that should not be there."""
    service.send(signal.SIGTERM)
    code, events = service.ended(), service.events()
    odd = sorted({event["event"] for event in events} & {"reply", "trouble", "failed", "stalled", "keys"})
    return [] if (code, odd, events[-1].get("cut")) == (0, [], 0) else [f"its end: {code} {odd} {events[-1]}"]


def steadies(here: Here) -> Window:
    """W1."""
    seconds = here.scaled(300, 6)
    for pair, arms in enumerate([("plain", "held"), ("held", "plain"), ("plain", "held")][: 1 if here.small else 3], 1):
        for arm in arms:
            state = here.state(f"steady{pair}{arm}")
            service = Service(state, apart=here.apart)
            said = steady(service, Mix(library(service.port), f"steady.{pair}"), seconds, arm == "held", here.scaled(10, 0.5))
            said["looks"] = [service.look()]
            said["wrong"] += over(service)
            here.drop(state)
            yield f"steady-{pair}-{arm}", said


def fulls(here: Here) -> Window:
    """W2."""
    state = here.state("full")
    service = Service(state, apart=here.apart)
    entries = library(service.port)
    yield "newcomer", newcomer(service, here.scaled(5, 0.5))
    said = full(service, entries, here.scaled(60, 4))
    after = steady(service, Mix(entries, "after"), here.scaled(300, 4), False, 0)
    after["first_minute"] = figures([row for row in after["asked"] if row.due < after["asked"][0].due + 60e9])
    after["wrong"] += over(service)
    here.drop(state)
    yield "full", said
    yield "full-after", after


def proxies(here: Here) -> Window:
    """W3."""
    source = here.state("proxied")
    for name, bound in (("open", ""), ("bound", "max_conns_per_host 64")):
        with tempfile.TemporaryDirectory(dir=here.memory) as base:
            state = Path(base) / "state"
            shutil.copytree(source, state)
            service = Service(state, apart=here.apart)
            said = proxied(service, library(service.port), here.caddy, here.scaled(30, 3), int(here.scaled(256, 96)), bound)
            said["wrong"] += over(service)
            yield f"proxied-{name}", said
    here.drop(source)


def place(here: Here) -> Window:
    """W4."""
    state = here.state("places")
    service = Service(state, apart=here.apart)
    bodies = shapes()
    if here.small:
        bodies = {name: bodies[name] for name in ("names", "legal")}
    said = places(service, Mix(library(service.port), "places"), bodies, int(here.scaled(4000, 64)), here.scaled(60, 1), here.scaled(301, 0))
    said["wrong"] += over(service)
    here.drop(state)
    yield "places", said


def ends(here: Here) -> Window:
    """W6."""
    source = here.state("ends")
    with tempfile.TemporaryDirectory(dir=here.memory) as base:
        state = Path(base) / "state"
        shutil.copytree(source, state)
        service = Service(state)
        entries = library(service.port)
        yield "ends-start", {"wrong": over(service)}
        early = os.environ.get("FVAPI_EARLY")
        for behind in (False, True):
            yield f"held-{'behind' if behind else 'before'}", held(state, entries, behind, live.FVAPI)
        if early:
            said = held(state, entries, False, Path(early))
            yield "held-early", {"wrong": [] if any("nothing on record" in why for why in said["wrong"]) else ["an answer before its commit went unseen"], "seen": said["wrong"]}
        pick, count = random.Random("ends"), int(here.scaled(120, 6))
        for n in range(count):
            number = signal.SIGTERM if n % 6 == 5 else signal.SIGKILL
            yield f"end-{n + 1}", ended(state, entries, number, pick.uniform(0.1, 1.5), here.known, live.FVAPI)
    here.drop(source)


def days(here: Here) -> Window:
    """W5."""
    source, programs = here.state("day"), {"loaded": live.FVAPI, "alone": live.FVAPI}
    if leaking := os.environ.get("FVAPI_LEAKING"):
        programs["leaking"] = Path(leaking)
    with tempfile.TemporaryDirectory(dir=here.memory) as base:
        services, entries = dict[str, Service](), dict[str, str]()
        for name, program in programs.items():
            shutil.copytree(source, Path(base) / name / "state")
            services[name] = Service(Path(base) / name / "state", program=program)
            entries = library(services[name].port)
        here.drop(source)
        said = day(services, Mix(entries, "day"), int(here.scaled(24 * 12, 2)), here.scaled(297, 2), 20)
        for service in services.values():
            said["wrong"] += over(service)
        yield "day", said


WINDOWS: dict[str, Callable[[Here], Window]] = {"ends": ends, "proxied": proxies, "places": place, "steady": steadies, "full": fulls, "day": days}


# ---- the grades

def judge(steps: dict[str, Line], pooled: Callable[[str], list[tuple[str, float]]]) -> tuple[list[str], list[str]]:
    """The missed bars, the windows without a grade."""
    missed, ungraded = list[str](), list[str]()

    def bar(name: str, value: float, most: float, unit: str) -> None:
        if value > most:
            missed.append(name)
        print(f"{'PASS' if value <= most else 'MISS'} {name}: {value:.4g} {unit}, at most {most:.4g}")

    def graded(name: str) -> Line | None:
        said = steps.get(name)
        if not said:
            return None
        client = said.get("client", {})
        why = [text for text, holds in [("not exposed", not said.get("exposed", True)), (f"the client was late: {client}", client.get("late_p99", 0) > 5 or client.get("late_most", 0) > 100),
               (f"company: {said.get('others')} load {said.get('load')}", said.get("others") or said.get("load", 0) >= 2)] if holds]
        if why:
            ungraded.append(f"{name}: {'; '.join(why)}")
            return None
        return said

    for name, said in steps.items():
        if said.get("wrong"):
            missed.append(f"{name}: {len(said['wrong'])} wrong, the first: {said['wrong'][0]}")

    def times(names: list[str], label: str) -> None:
        for kinds, most in (("reads", 50), ("lookups", 1000)):
            for name in names:
                if name in steps:
                    bar(f"{label} {name} {kinds} p99 of {steps[name]['figures'][kinds]['count']}", steps[name]["figures"][kinds]["p99"], most, "ms")
        every = [pair for name in names for pair in pooled(name)]
        for kinds, group, most in (("reads", READS, 50), ("lookups", LOOKUPS, 1000)):
            mine = [value for kind, value in every if kind in group]
            if len(names) > 1 and mine:
                bar(f"{label} pooled {kinds} p99 of {len(mine)}", rank(mine, 0.99), most, "ms")
        for name in names:
            if name in steps:
                asked = [each for kind, each in steps[name]["figures"].items() if kind not in ("reads", "lookups", "me")]
                bar(f"{label} {name} busy", sum(each["busy"] for each in asked) / sum(each["count"] for each in asked), 0.01 if name.endswith("held") else 0, "of all")

    for arm in ("plain", "held"):
        times([name for n in (1, 2, 3) if graded(name := f"steady-{n}-{arm}")], f"B1 B2 {arm}")
    if said := graded("newcomer"):
        bar("B4 a 65th connection behind a free thread", said["newcomer_behind_ms"], 1000, "ms")
    if said := graded("full"):
        bar("B3 lookups a second, below 15 by", 15 - said["lookups_a_second"], 0, "")
        bar("B3 unanswered 10 s behind the end", said["unanswered_10s"], 0, "")
        print(f"     the longest reply {max(each['most'] for each in said['figures'].values())} ms")
        if graded("full-after"):
            times(["full-after"], "B3 behind it")
    if said := graded("proxied-bound"):
        bar("B5 the longest wait of a read behind the proxy, bound", said["figures"]["reads"]["most"], 2000, "ms")
        print(f"     without the bound: {steps['proxied-open']['figures']['reads']['most']} ms, {steps['proxied-open']['count']} replies against {said['count']}")
    if said := graded("places"):
        for name, rise in said["rise"].items():
            bar(f"B6 {name}", rise / 2**20, 768, "MiB over rest")
        for key in ("files", "threads"):
            bar(f"B7 {key} left behind", said["behind"][key] - said["rest"][key], 0, "")
        if "expired" in said:
            bar("B7 memory behind the cursors' end", (said["expired"]["anon"] - said["rest"]["anon"]) / 2**20, 64, "MiB over rest")
    if said := graded("day"):
        bar("B8 loaded", slope(said["loaded"]) / 2**20, 4, "MiB")
        for key in ("files", "threads"):
            bar(f"B8 {key}", abs(slope(said["loaded"], key)), 0, "")
        if "leaking" in said:
            print(f"     leaking {slope(said['leaking']) / 2**20:.2f} MiB, alone {slope(said['alone']) / 2**20:.2f} MiB")
            if slope(said["leaking"]) <= 4 * 2**20:
                ungraded.append("day: the leak went unseen")
    for why in ungraded:
        print(f"NO GRADE {why}")
    return missed, ungraded


def machine() -> Line:
    said = load.machine(str(live.FVAPI))
    return {**said, "allocator": {key: value for key, value in live.ENV.items() if key.startswith("MIMALLOC")}}


def dry(builder: str, names: list[str]) -> int:
    """Every window but the day's length: replies, exposures, effects; then the judge over records that a defect was put in."""
    begin, steps = time.monotonic(), dict[str, Line]()
    with tempfile.TemporaryDirectory(dir=os.environ.get("FVAPI_NATIVE_DIR", "/dev/shm")) as base:
        here = Here(load.Plain(Path(base)), apart=False, small=True)
        built(builder, here.at, "strain", 60, 1)
        print(f"a store in {time.monotonic() - begin:.1f} s", flush=True)
        for window in names or WINDOWS:
            for name, said in WINDOWS[window](here):
                written(None, name, said)
                steps[name] = said
        failed = sum(bool(said["wrong"]) or not said.get("exposed", True) for said in steps.values())
        if not names:
            failed += planted(here, builder)
    print(f"strain dry: steps={len(steps)} failed={failed} seconds={time.monotonic() - begin:.1f}")
    return 1 if failed else 0


def planted(here: Here, builder: str) -> int:
    """The judge + the ledger, each over what it is there to find."""
    silent = 0

    def seen(name: str, holds: bool) -> None:
        nonlocal silent
        silent += not holds
        print(f"plant {name} {'fired' if holds else 'SILENT'}")

    # Two lookups on record; one that was told without a record, one that nobody has sent, one that is there twice.
    state = here.state("planted")
    before = Shelf(store_in(state))
    service = Service(state)
    mix = Mix({"a.stock.1.000": "a.stock.1"}, "planted")
    asked = [Peer(service.port).ask(mix.draw((kind,)), again=False) for kind in (("hit", 1), ("new", 1))]
    silent += len(over(service))
    after = Shelf(store_in(state))
    seen("none", not effects(before, after, asked))
    forged = Row("hit", mix.draw((("hit", 1),)).data, status=200, body=asked[0].body)
    seen("told, not on record", any("nothing on record" in why for why in effects(before, after, [*asked, forged])))
    seen("never sent", any("never sent" in why for why in effects(before, after, asked[1:])))

    class Twice(Shelf):
        def items(self, stream: str) -> list[Line]:
            return super().items(stream) + (super().items(stream)[-1:] if stream in ("requests", "answers") else [])
    seen("twice", any("2 requests" in why for why in effects(before, Twice(store_in(state)), asked)))
    other = Row("hit", asked[0].data, status=200, body=asked[0].body.replace(b'"revision":1', b'"revision":2'))
    seen("another entry told", any("on record {" in why for why in effects(before, after, [other, asked[1]])))
    here.drop(state)

    # The judge alone.
    good: Line = {"wrong": [], "client": {"late_p99": 1, "late_most": 2}, "figures": {
        name: {"count": 100, "busy": 0, "p50": 1, "p95": 1, "p99": 20, "most": 30} for name in ("reads", "lookups", "hit", "me")}}
    def verdict(change: Line, name: str = "steady-1-plain") -> tuple[list[str], list[str]]:
        return judge({name: {**good, **change}}, lambda _: [])
    seen("no defect", verdict({}) == ([], []))
    slow = {**good["figures"], "reads": {**good["figures"]["reads"], "p99": 60}}
    seen("slow reads", len(verdict({"figures": slow})[0]) == 1)
    seen("late client", len(verdict({"client": {"late_p99": 6}})[1]) == 1)
    seen("no exposure", len(verdict({"exposed": False})[1]) == 1)
    flat = [{"anon": 30 * 2**20, "files": 9, "threads": 70} for _ in range(288)]
    steep = [{**look, "anon": look["anon"] + n * 20000} for n, look in enumerate(flat)]
    looks_ = {"wrong": [], "alone": flat, "leaking": steep}
    seen("a leak", len(verdict({**looks_, "loaded": steep}, "day")[0]) == 1 and verdict({**looks_, "loaded": flat}, "day") == ([], []))
    return silent


def campaign(builder: str, record: Path, names: list[str]) -> int:
    done = {said["step"]: said for said in map(json.loads, record.read_text().splitlines())} if record.exists() else {}
    if not done:
        record.write_text(json.dumps({"step": "machine", **machine()}) + "\n")
    here = Here(load.Zfs(), apart=True, small=False)
    if subprocess.run(["zfs", "list", f"{load.POOL}/strain@S"], capture_output=True, check=False).returncode:
        here.at.back("strain", None)
        built(builder, here.at, "strain", 2000, 40)
    for window in names or [name for name in WINDOWS if name != "day"]:
        steps = WINDOWS[window](here)
        while True:
            with load.Quiet() as quiet:
                step = next(steps, None)
            if step is None:
                break
            name, said = step
            said["others"] = sorted(unit for unit in quiet.others if not unit.startswith(f"fvapi-strain-{os.getpid()}-")) if window in ("steady", "full", "places") else []
            said["load"] = quiet.load if window in ("steady", "full") else 0
            written(record, name, said)
    return graded(record)


def graded(record: Path) -> int:
    steps = {said["step"]: said for said in map(json.loads, record.read_text().splitlines())}

    def pooled(name: str) -> list[tuple[str, float]]:
        with gzip.open(record.with_name(f"{record.name}.{name}.tsv.gz"), "rt") as rows:
            fields = [line.split("\t") for line in rows][1:]
        return [(each[0], (int(each[6]) - int(each[1])) / ms) for each in fields if int(each[6]) and each[7] != "503"]
    missed, ungraded = judge(steps, pooled)
    print(f"strain: steps={len(steps)} missed={len(missed)} ungraded={len(ungraded)}")
    for why in missed:
        print(f"  {why}")
    return 1 if missed or ungraded else 0


def main(argv: list[str]) -> int:
    match argv:
        case [_, builder, "dry", *names]:
            return dry(builder, names)
        case [_, builder, "run", record, *names]:
            return campaign(builder, Path(record), names)
        case [_, _, "judge", record]:
            return graded(Path(record))
    print(__doc__)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
