#!/usr/bin/env python3
"""The running service from outside (contract docs/contracts/U7-server.md A3, C, D, F): commands,
replies, places, events, every end of C9's table.

usage: live.py FVAPI [CASE ...]
"""

import json
import os
import re
import shutil
import signal
import socket
import subprocess
import sys
import tempfile
import time
from collections.abc import Callable
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

FVAPI = Path(sys.argv[1]).resolve()
KEY = re.compile(r"fvapi_[0-9a-f]{12}_[0-9a-f]{64}")
ENV = {
    **os.environ,
    "MIMALLOC_PURGE_DELAY": "0",
    "MIMALLOC_PAGE_RECLAIM_ON_FREE": "-1",
    "MIMALLOC_ALLOW_THP": "0",
}
problems: list[str] = []


def check(name: str, holds: object, more: object = "") -> None:
    if not holds:
        problems.append(name)
        print(f"FAIL {name} {more}", flush=True)


def fvapi(*args: str | Path, code: int = 0, **kw: object) -> subprocess.CompletedProcess[str]:
    done = subprocess.run([FVAPI, *args], capture_output=True, text=True, timeout=60, env=ENV)
    if done.returncode != code:
        problems.append(f"exit {done.returncode} of {args}")
        print(f"FAIL exit {done.returncode}, want {code}: {args} {done.stdout} {done.stderr}")
    return done


def still[T](read: Callable[[], T]) -> T:
    """What is read, once it has stayed the same for a second: what others write behind a reply is out."""
    last, since = read(), time.monotonic()
    while time.monotonic() < since + 1:
        time.sleep(0.05)
        if (now := read()) != last:
            last, since = now, time.monotonic()
    return last


class Reply:
    def __init__(self, status: int, fields: dict[str, str], body: bytes) -> None:
        self.status, self.fields, self.body = status, fields, body

    @property
    def value(self) -> dict:
        return json.loads(self.body)


class Line:
    """One connection."""

    def __init__(self, port: int, timeout: float = 20) -> None:
        self.socket = socket.create_connection(("127.0.0.1", port), timeout=timeout)
        self.held = b""

    def send(self, data: bytes) -> None:
        self.socket.sendall(data)

    def ask(
        self,
        method: str,
        target: str,
        key: str | None = None,
        body: bytes = b"",
        more: str = "",
    ) -> Reply:
        self.send(request(method, target, key, body, more))
        return self.reply(method)

    def reply(self, method: str = "GET") -> Reply:
        while b"\r\n\r\n" not in self.held:
            piece = self.socket.recv(65536)
            if not piece:
                raise EOFError(self.held)
            self.held += piece
        head, self.held = self.held.split(b"\r\n\r\n", 1)
        first, *lines = head.decode().split("\r\n")
        fields = {name.lower(): value for name, value in (line.split(": ", 1) for line in lines)}
        length = 0 if method == "HEAD" else int(fields.get("content-length", "0"))
        while len(self.held) < length:
            piece = self.socket.recv(65536)
            if not piece:
                raise EOFError(self.held)
            self.held += piece
        body, self.held = self.held[:length], self.held[length:]
        return Reply(int(first.split(" ")[1]), fields, body)

    def ended(self) -> bool:
        """The service ends the connection + says nothing more."""
        try:
            return self.held == b"" and self.socket.recv(1) == b""
        except ConnectionResetError:
            return True

    def close(self) -> None:
        self.socket.close()


def request(
    method: str, target: str, key: str | None = None, body: bytes = b"", more: str = ""
) -> bytes:
    head = f"{method} {target} HTTP/1.1\r\nhost: 127.0.0.1\r\n{more}"
    if key:
        head += f"authorization: Bearer {key}\r\n"
    if body:
        head += f"content-length: {len(body)}\r\n"
    return head.encode() + b"\r\n" + body


class Service:
    """`home`: where its ready file + its events lie; `wrap`: what starts it; `opens`: s until it is
    ready."""

    def __init__(
        self,
        state: Path,
        *args: str,
        wrap: list[str] | None = None,
        home: Path | None = None,
        program: Path = FVAPI,
        opens: float = 30,
    ) -> None:
        self.ready = (home or state.parent) / "ready.json"
        self.log = (home or state.parent) / "events.jsonl"
        self.process = subprocess.Popen(
            [*(wrap or []), program, "serve", "--state", state, "--ready-file", self.ready]
            + ["--events", self.log, *args],
            env=ENV,
            stderr=subprocess.PIPE,
            text=True,
        )
        end = time.monotonic() + opens
        while not self.ready.exists() and self.process.poll() is None and time.monotonic() < end:
            time.sleep(0.01)
        self.port = 0
        if self.ready.exists():
            self.port = int(json.loads(self.ready.read_text())["url"].rsplit(":", 1)[1])

    def events(self, name: str | None = None) -> list[dict]:
        text = self.log.read_text()  # its last line may still be on its way
        lines = [json.loads(line) for line in text[: text.rfind("\n") + 1].splitlines()]
        return [line for line in lines if name in (None, line["event"])]

    def ask(self, *args: object, **kw: object) -> Reply:
        line = Line(self.port)
        try:
            return line.ask(*args, **kw)  # type: ignore[arg-type]
        finally:
            line.close()

    def stop(self, number: int = signal.SIGTERM, timeout: float = 40) -> int:
        self.process.send_signal(number)
        return self.process.wait(timeout)

    def kill(self) -> None:
        self.process.kill()
        self.process.wait()


def made(work: Path) -> tuple[Path, str]:
    state = work / "state"
    return state, fvapi("admin", "init", "--state", state).stdout.strip()


def commands(work: Path) -> None:
    """A3 without a fault."""
    state, key = made(work)
    check("the key", KEY.fullmatch(key), key)
    file = state / "keys.json"
    keys = json.loads(file.read_bytes())
    check("the key file's mode", file.stat().st_mode & 0o777 == 0o600)
    check("the state's mode", state.stat().st_mode & 0o777 == 0o700)
    check("the key's id", keys["id"] == key.split("_")[1])
    check("the store", (state / keys["store_id"] / "CURRENT").is_file())
    before = file.read_bytes()
    again = fvapi("admin", "init", "--state", state, code=5)
    check("a second init", "nothing has changed" in again.stderr and file.read_bytes() == before)
    file.rename(work / "aside")
    lost = fvapi("admin", "init", "--state", state, code=5)
    check("a store without its key file", "lost" in lost.stderr, lost.stderr)
    fvapi("admin", "key", "replace", "--state", state, code=5)
    (work / "aside").rename(file)
    told = json.loads(fvapi("--json", "admin", "key", "replace", "--state", state).stdout)
    check("a replaced key", KEY.fullmatch(told["key"]) and told["id"] == told["key"].split("_")[1])
    after = json.loads(file.read_bytes())
    check(
        "the same caller + store",
        (after["caller_id"], after["store_id"]) == (keys["caller_id"], keys["store_id"]),
    )
    check("another key", after["key_sha256"] != keys["key_sha256"])
    output = work / "key"
    told = json.loads(
        fvapi("--json", "admin", "key", "replace", "--state", state, "--output", output).stdout
    )
    text = output.read_text()
    check("a key in a file", KEY.fullmatch(text.strip()) and set(told) == {"id"})
    check("its mode", output.stat().st_mode & 0o777 == 0o600)
    fvapi("admin", "key", "replace", "--state", state, "--output", output, code=2)
    check("an output that is there", output.read_text() == text)
    for args in [["init"], ["init", "--state"], ["key", "--state", "x"], []]:
        fvapi("admin", *args, code=2)
    check("no leavings", sorted(p.name for p in state.iterdir()) == ["keys.json", keys["store_id"]]
        or sorted(p.name for p in state.iterdir()) == sorted(["keys.json", keys["store_id"]]))


def replies(work: Path) -> None:
    """Every route, with + without the key."""
    state, key = made(work)
    service = Service(state)
    health = service.ask("GET", "/v1/health")
    check("health", health.status == 200 and health.value["status"] == "ok", health.body)
    check("health with a query", service.ask("GET", "/v1/health?x=%").status == 400)
    me = service.ask("GET", "/v1/me", key)
    check("me", me.status == 200, me.body)
    for target in ["/v1/me", "/v1/catalog", "/v1/nowhere", "/"]:
        for other in [None, "fvapi_" + "0" * 12 + "_" + "0" * 64, key[:-1] + "x", key.upper()]:
            reply = service.ask("GET", target, other)
            check(f"{target} for {other}", reply.status == 401, reply.body)
            check("its challenge", reply.fields["www-authenticate"] == 'Bearer realm="fvapi"')
    catalog = service.ask("GET", "/v1/catalog", key)
    check("catalog", catalog.value == {"catalog_revision": 0, "entries": []}, catalog.body)
    check("no route", service.ask("GET", "/v1/nowhere", key).value["error"] == "unknown_route")
    check("no entry", service.ask("GET", "/v1/entries/x.y", key).value["error"] == "unknown_entry")
    ask = json.dumps({"spec_id": "x.y"}).encode()
    miss = service.ask("POST", "/v1/lookup", key, ask)
    check("a miss", miss.status == 404 and miss.value["error"] == "miss", miss.body)
    again = service.ask("POST", "/v1/lookup", key, ask)
    check("the same row", again.value["row"]["id"] == miss.value["row"]["id"], again.body)
    cursor = service.ask("GET", "/v1/lookup/matches?cursor=abc", key)
    check("a cursor of nobody", cursor.status == 400, cursor.body)
    check("no key", service.ask("POST", "/v1/lookup", key, b"{}").value["error"] == "empty_query")
    check("no JSON", service.ask("POST", "/v1/lookup", key, b"{").value["error"] == "malformed")
    new = fvapi("admin", "key", "replace", "--state", state).stdout.strip()
    check("the old key", service.ask("GET", "/v1/me", key).status == 401)
    check("the new key", service.ask("GET", "/v1/me", new).status == 200)
    check("the end", service.stop() == 0)
    check("no ready file", not service.ready.exists())
    # A worker's word comes when it comes.
    names = [event["event"] for event in service.events() if event["event"] not in ("request", "certificates")]
    check("the events", names == ["start", "listening", "ready", "stopping", "stopped"], names)
    text = service.log.read_text()
    check("events without content", "x.y" not in text and key.split("_")[2] not in text)
    found = [event for event in service.events("request") if event.get("code") == "miss"]
    check("two misses", len(found) == 2 and all(e["credential_id"] == key[6:18] for e in found))


def constant(work: Path) -> None:
    """500 connections of every kind leave no descriptor, thread or place behind."""
    state, key = made(work)
    service = Service(state)
    process = Path(f"/proc/{service.process.pid}")
    ask = json.dumps({"spec_id": "x.y"}).encode()
    long = request("POST", "/v1/lookup", key, more="content-length: 100000\r\n")

    def held() -> list[int]:
        return [len(list((process / name).iterdir())) for name in ["fd", "task"]]

    def turn() -> None:
        service.ask("GET", "/v1/health")
        service.ask("GET", "/v1/me", key)
        service.ask("POST", "/v1/lookup", key, ask)
        for text in [b"no request\r\n\r\n", long + b" "]:
            line = Line(service.port)
            line.send(text)
            line.close()

    turn()
    before = still(held)
    for _ in range(100):
        turn()
    check("descriptors + threads", still(held) == before, f"{before} {held()}")
    lines = [Line(service.port) for _ in range(5)]
    for line in lines:
        line.send(long[:-2] + b"expect: 100-continue\r\n\r\n")
    told = sorted(line.reply().status for line in lines)
    check("places for long bodies", told == [100] * 4 + [503], told)
    for line in lines:
        line.close()
    check("its end", service.stop() == 0)


def owner(work: Path) -> None:
    """The store's owner hangs in a commit while the key file still reads: the service ends itself."""
    state, key = made(work)
    hold = ["strace", "-qq", "-f", "-o", "/dev/null", "-P", "CURRENT", "-e", "trace=renameat"]
    service = Service(state, wrap=[*hold, "-e", "inject=renameat:delay_enter=135s:when=1"])
    check("a service", service.port)
    line = Line(service.port, timeout=200)
    line.send(request("POST", "/v1/lookup", key, json.dumps({"spec_id": "x.y"}).encode()))
    sent = time.time() * 1000
    check("the end of a stalled service", service.process.wait(180) == 70)
    ends = service.events("stalled")
    check("its event", len(ends) == 1, service.events()[-1])
    # The last full round of the pulse lies up to 10 s before the request. By the service's clock:
    # the tracer can outlive it.
    waited = (ends[0]["at_ms"] - sent) / 1000 if ends else 0
    check("its time", 105 <= waited <= 125, waited)
    line.close()


def hung(work: Path) -> None:
    """The key file hangs when the service stops: its pulse is no connection that was cut."""
    state, _ = made(work)
    hold = ["strace", "-qq", "-f", "-o", "/dev/null", "-P", "keys.json", "-e", "trace=openat"]
    # Counted by thread: the pulse's second round, 20 s from the start.
    service = Service(state, wrap=[*hold, "-e", "inject=openat:delay_enter=30s:when=2"])
    check("a service", service.port)
    time.sleep(22)
    tracer = service.process.pid
    child = Path(f"/proc/{tracer}/task/{tracer}/children").read_text().split()[0]
    os.kill(int(child), signal.SIGTERM)
    check("the end behind a hung pulse", service.process.wait(60) == 0)
    last = service.events()[-1]
    check("nothing cut", (last["event"], last.get("cut")) == ("stopped", 0), last)


CASES = {
    "commands": commands,
    "replies": replies,
    "constant": constant,
    "owner": owner,
    "hung": hung,
}
# Run by name alone (the gate runs them beside the blind suite's deadlines): minutes of waiting.
SLOW = {"owner", "hung"}


def one(name: str) -> None:
    work = Path(tempfile.mkdtemp(prefix=f"fvapi-live-{name}-", dir=os.environ.get("TMPDIR")))
    start = time.monotonic()
    try:
        CASES[name](work)
    except Exception as error:  # noqa: BLE001 - a case that breaks is a red one
        problems.append(name)
        print(f"FAIL {name}: {type(error).__name__} {error}")
    finally:
        shutil.rmtree(work, ignore_errors=True)
    print(f"{name} {time.monotonic() - start:.1f} s", flush=True)


def main() -> int:
    names = sys.argv[2:] or [name for name in CASES if name not in SLOW]
    # Each has a service of its own: those that wait wait together.
    with ThreadPoolExecutor(len(names)) as pool:
        list(pool.map(one, names))
    print(f"live cases={len(names)} failed={len(problems)}")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
