#!/usr/bin/env python3
"""The service's reader of HTTP/1.1 beside Go's (Caddy, pinned), then the service behind that Caddy
as its proxy (contract docs/contracts/U7-server.md B, F; docs/api.md).

usage: proxy.py FVAPI CADDY [--seed N] [--count N]

A request that the machine takes + Go refuses, or reads otherwise, = a finding; what the machine
refuses + Go takes = one of the departures that B11 + B1, B2 name, told apart by reason.
"""

import argparse
import hashlib
import json
import os
import random
import re
import shutil
import socket
import subprocess
import sys
import tempfile
import time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import live

ECHO = """{
	admin off
	persist_config off
	auto_https off
}
http://:PORT {
	bind 127.0.0.1
	route {
		header Content-Type application/json
		templates {
			mime application/json
		}
		respond "{\\"method\\":{{.Req.Method|toJson}},\\"target\\":{{.Req.RequestURI|toJson}},\\"host\\":{{.Req.Host|toJson}},\\"fields\\":{{.Req.Header|toJson}},\\"body\\":{{placeholder \\"http.request.body\\"|sha256sum|toJson}},\\"length\\":{{.Req.ContentLength}}}"
	}
}
"""
PROXY = """{
	admin off
	persist_config off
	auto_https off
}
http://:PORT {
	bind 127.0.0.1
	log {
		output file LOG
		format json
	}
	reverse_proxy 127.0.0.1:ORIGIN {
		request_buffers 2MiB
		transport http {
			versions 1.1
			compression off
			keepalive 2m
		}
	}
}
"""
problems: list[str] = []


def check(name: str, holds: object, more: object = "") -> None:
    if not holds:
        problems.append(name)
        print(f"FAIL {name} {more}", flush=True)


def free_port() -> int:
    with socket.socket() as probe:
        probe.bind(("127.0.0.1", 0))
        return probe.getsockname()[1]


class Caddy:
    def __init__(self, program: Path, work: Path, config: str, name: str) -> None:
        self.port = free_port()
        file = work / f"{name}.caddyfile"
        file.write_text(config.replace("PORT", str(self.port)))
        self.log = work / f"{name}.log"
        env = {"HOME": str(work), "XDG_DATA_HOME": str(work), "XDG_CONFIG_HOME": str(work)}
        self.process = subprocess.Popen(
            [program, "run", "--config", file, "--adapter", "caddyfile"],
            env=env,
            stderr=self.log.open("wb"),
        )
        end = time.monotonic() + 20
        while time.monotonic() < end and self.process.poll() is None:
            try:
                socket.create_connection(("127.0.0.1", self.port), timeout=1).close()
                return
            except OSError:
                time.sleep(0.05)
        raise RuntimeError(self.log.read_text()[-2000:])

    def stop(self) -> None:
        self.process.terminate()
        self.process.wait(20)


def spoken(port: int, data: bytes) -> list[tuple[int, dict[str, str], bytes]]:
    """All replies to one stream; the peer shuts its side behind it."""
    with socket.create_connection(("127.0.0.1", port), timeout=10) as line:
        held = b""
        try:
            line.sendall(data)
            line.shutdown(socket.SHUT_WR)
            while piece := line.recv(65536):
                held += piece
        except OSError:  # the other tears the connection down
            pass
    replies = []
    while held:
        head, found, held = held.partition(b"\r\n\r\n")
        if not found:
            break
        first, *lines = head.decode("latin-1").split("\r\n")
        fields = {n.lower(): v.strip() for n, _, v in (line.partition(":") for line in lines)}
        status = int(first.split(" ")[1])
        if status == 100:
            continue
        size = int(fields.get("content-length", "0"))
        if fields.get("transfer-encoding") == "chunked":
            body = b""
            while True:
                count, _, held = held.partition(b"\r\n")
                piece, held = held[: int(count, 16)], held[int(count, 16) + 2 :]
                if not piece:
                    break
                body += piece
        else:
            body, held = held[:size], held[size:]
        replies.append((status, fields, body))
    return replies


def machine(fvapi: Path, stream: bytes) -> list[dict]:
    """The requests that the machine hands on, with the body where it is there."""
    commands, taken = [b"received %d\n" % len(stream) + stream], []
    with subprocess.Popen(
        [fvapi, "dev", "http"], stdin=subprocess.PIPE, stdout=subprocess.PIPE
    ) as driver:
        assert driver.stdin and driver.stdout
        driver.stdout.readline()
        while True:
            for command in commands:
                driver.stdin.write(command)
            driver.stdin.flush()
            want = json.loads(driver.stdout.readline())["want"]
            if "judge" in want:
                taken.append({**want["judge"], "length": want["length"]})
                commands = [b"take\n"]
            elif "run" in want:
                taken[-1]["body"] = want["body"]
                commands = [b"reply 200 on 2\n{}"]
            else:
                driver.stdin.close()
                return taken


def text(value: str) -> str:
    return bytes.fromhex(value).decode("latin-1")


TOKENS = [b"GET", b"POST", b"PUT", b"x-y", b"M!#$%&'*+.^_`|~9"]
TARGETS = [b"/", b"/v1/me", b"/a/b?c=d&e=f", b"//x", b"/%41", b"/~u?q=1;2", b"/a[1]", b"/x|y"]
VALUES = [b"", b"1", b"a b", b"a\tb", b"x, y", b"\"q\"", b"caf\xc3\xa9", b"\xff", b"a:b"]
HOSTS = [b"a", b"127.0.0.1:80", b"[::1]:80", b"a-b.c"]


def made(pick: random.Random) -> bytes:
    """A request that both should take."""
    method, target = pick.choice(TOKENS), pick.choice(TARGETS)
    fields = [(b"Host", pick.choice(HOSTS))]
    for _ in range(pick.randrange(4)):
        name = pick.choice([b"X-A", b"x-a", b"Accept", b"Cookie", b"X_b", b"Authorization", b"!z"])
        fields.append((name, pick.choice(VALUES)))
    body = b""
    if pick.random() < 0.5:
        body = pick.choice([b"", b"{}", b"a" * 300, b"GET / HTTP/1.1\r\n\r\n"])
        fields.append((pick.choice([b"Content-Length", b"content-length"]), b"%d" % len(body)))
    if pick.random() < 0.2:
        fields.append((b"Connection", pick.choice([b"close", b"keep-alive", b"x, Close"])))
    pick.shuffle(fields)
    blank = [b"", b" ", b"\t", b"  "]
    lines = b"".join(n + b":" + pick.choice(blank) + v + pick.choice(blank) + b"\r\n" for n, v in fields)
    return method + b" " + target + b" HTTP/1.1\r\n" + lines + b"\r\n" + body


SPOIL = [
    b" ", b"\t", b"\r", b"\n", b"\r\n", b"\0", b":", b",", b"/", b"#", b"\x7f", b"\x80", b"HTTP/1.0", b"+",
    b"0x1", b"-1", b"%", b"\"",
]
LINES = [
    b"Transfer-Encoding: chunked", b"transfer-encoding:chunked", b"Transfer-Encoding: x, chunked",
    b"Transfer-Encoding: chunked ", b"Transfer-Encoding\t: chunked", b"Transfer-Encoding: identity",
    b"Transfer-Encoding: xchunked", b"X: x\nTransfer-Encoding: chunked", b"Transfer-Encoding\r\n: chunked",
    b'Transfer-Encoding: "chunked"', b"Transfer-Encoding:\x0bchunked", b" Transfer-Encoding: chunked",
    b"Transfer-Encoding: chunked\r\nTransfer-Encoding: x", b"Content-Length: 2\r\nContent-Length: 2",
    b"Transfer-Encoding:", b"Content-Length: 1", b"Content-Length: 0", b"Content-Length: 5, 5",
    b"Content-Length : 1", b"Content-Length: +4", b"Content-Length: 0x4", b"Content-Length: 1 1",
    b"Content-Length:", b"Host: b", b"Host:", b" x: y", b"\tx: y", b"Expect: 100-continue", b"Expect: x",
    b"Upgrade: h2c", b"Connection: upgrade", b"Trailer: x", b": y", b"x", b"x\0: y", b"x: \ry", b"x: y\n",
]


def spoiled(pick: random.Random, stream: bytes) -> bytes:
    for _ in range(pick.choice([1, 1, 1, 2, 3])):
        end = stream.find(b"\r\n\r\n") + 4
        at = pick.randrange(max(1, end))
        kind = pick.randrange(6)
        if kind == 0:
            stream = stream[:at] + pick.choice(SPOIL) + stream[at:]
        elif kind == 1:
            stream = stream[:at] + stream[at + 1 :]
        elif kind == 2:
            stream = stream[:at] + bytes([pick.randrange(256)]) + stream[at + 1 :]
        else:
            lines, body = stream[:end].split(b"\r\n"), stream[end:]
            line = pick.choice((lines[1:-2] if kind == 3 else LINES) or [b"A: b"])
            lines.insert(pick.randrange(1, max(2, len(lines) - 1)), line)
            if b"chunked" in line and pick.random() < 0.5:
                body = chunked(body or b"{}", 7)
            stream = b"\r\n".join(lines) + body
    return stream


def beside(fvapi: Path, echo: int, stream: bytes) -> tuple[int, str]:
    """How many requests the machine takes, why the other reads one of them otherwise."""
    ours = [one for one in machine(fvapi, stream) if "body" in one]
    return len(ours), differs(ours, spoken(echo, stream)) if ours else ""


def as_go(value: str) -> str:
    """Go's JSON has one U+FFFD for each byte that belongs to no character."""
    found = value.encode("latin-1").decode("utf-8", "surrogateescape")
    return re.sub("[\udc80-\udcff]", "\ufffd", found)


def differs(ours: list[dict], theirs: list[tuple[int, dict[str, str], bytes]]) -> str:
    for i, request in enumerate(ours):
        if i >= len(theirs):
            return f"request {i} is none for the other"
        status, _, body = theirs[i]
        if status == 400 and re.search("%(?![0-9A-Fa-f]{2})", text(request["target"])):
            return ""  # B1: a target wider than RFC 3986 has it
        if status == 417:
            return ""  # B2: another expectation is passed over
        if status != 200:
            return f"request {i}: the other says {status}"
        other = json.loads(body)
        fields: dict[str, list[str]] = {}
        for name, value in request["fields"]:
            if not re.search("[._]", text(name)):  # Caddy keeps none of these
                fields.setdefault(text(name).lower(), []).append(text(value))
        host = fields.pop("host")
        told = {n.lower(): v for n, v in other["fields"].items()}
        fields = {n: [as_go(v) for v in vs] for n, vs in fields.items()}
        if (text(request["method"]), text(request["target"]), host) != (
            other["method"], other["target"], [other["host"]],
        ):
            return f"request {i}: {other['method']} {other['target']} {other['host']}"
        if fields != told:
            return f"request {i}: fields {told}, ours {fields}"
        if hashlib.sha256(bytes.fromhex(request["body"])).hexdigest() != other["body"]:
            return f"request {i}: another body"
    return ""


def readers(fvapi: Path, caddy: Path, work: Path, seed: int, count: int) -> None:
    echo = Caddy(caddy, work, ECHO, "echo")
    pick = random.Random(seed)
    streams = [made(pick) for _ in range(count // 4)]
    streams += [spoiled(pick, made(pick)) for _ in range(count - len(streams))]
    try:
        with ThreadPoolExecutor(8) as pool:
            found = list(pool.map(lambda stream: beside(fvapi, echo.port, stream), streams))
    finally:
        echo.stop()
    reasons: dict[str, tuple[int, bytes]] = {}
    for stream, (_, why) in zip(streams, found, strict=True):
        if why:
            key = re.sub(r"\d+", "N", why)[:60]
            reasons[key] = (reasons.get(key, (0, b""))[0] + 1, stream)
    for why, (times, stream) in list(reasons.items())[:8]:
        check(f"two readings ({times} times): {why}", False, repr(stream[:200]))
    differ = sum(times for times, _ in reasons.values())
    print(f"readers streams={len(streams)} taken={sum(n for n, _ in found)} differ={differ}")


KEPT = ["content-type", "cache-control", "www-authenticate", "retry-after"]
LAST = b"GET /v1/health HTTP/1.1\r\nHost: last\r\nConnection: close\r\n\r\n"


def shown(reply: live.Reply) -> tuple[int, bytes, list[str | None]]:
    return reply.status, reply.body, [reply.fields.get(name) for name in KEPT]


def chunked(body: bytes, size: int) -> bytes:
    pieces = [body[at : at + size] for at in range(0, len(body), size)]
    return b"".join(b"%x\r\n%s\r\n" % (len(piece), piece) for piece in pieces) + b"0\r\n\r\n"


def thrown(port: int, stream: bytes) -> None:
    line = live.Line(port, timeout=3)
    try:
        line.send(stream + LAST)
        while line.socket.recv(65536):
            pass
    except OSError:  # it waits for more of a body, or tears the connection down
        pass
    finally:
        line.close()


def waited(line: live.Line) -> live.Reply:
    """Caddy says 100 for itself + hands the origin's on."""
    while (reply := line.reply()).status == 100:
        pass
    return reply


def behind(caddy: Path, work: Path, seed: int, count: int) -> None:
    """The service behind the proxy: the same replies, one request for each that a client made."""
    state, key = live.made(work)
    service = live.Service(state)
    access = work / "access.json"
    config = PROXY.replace("ORIGIN", str(service.port)).replace("LOG", str(access))
    proxy = Caddy(caddy, work, config, "proxy")
    try:
        line = live.Line(proxy.port)
        ask = json.dumps({"spec_id": "x.y"}).encode()
        for method, target, own, body in [
            ("GET", "/v1/health", None, b""), ("GET", "/v1/health?x=%", None, b""),
            ("HEAD", "/v1/me", key, b""), ("GET", "/v1/me", key, b""), ("GET", "/v1/me", None, b""),
            ("GET", "/v1/nowhere", key, b""), ("GET", "/v1/entries/a%2Fb", key, b""),
            ("POST", "/v1/lookup", key, b"{}"), ("POST", "/v1/lookup?limit=0", key, ask),
            ("POST", "/v1/lookup", key, b"{}" + b" " * 1048575),
        ]:
            direct = service.ask(method, target, own, body)
            through = live.Line(proxy.port).ask(method, target, own, body)
            check(f"{method} {target} {len(body)}", shown(through) == shown(direct),
                f"{shown(through)} {shown(direct)}")
        first = line.ask("POST", "/v1/lookup", key, ask)
        check("a miss behind the proxy", first.value["error"] == "miss", first.body)
        row = first.value["row"]["id"]
        for name, body in [("short", ask), ("long", ask + b" " * 200000)]:
            head = live.request("POST", "/v1/lookup", key, more="transfer-encoding: chunked\r\n")
            # Caddy has read it whole + hands it on as chunks all the same (B11).
            line.send(head + chunked(body, 777))
            reply = line.reply()
            check(f"a {name} chunked body", reply.value["error"] == "malformed", shown(reply))
            line.send(live.request("POST", "/v1/lookup", key, body, "expect: 100-continue\r\n"))
            reply = waited(line)
            check(f"a {name} body that waits", row in reply.body.decode(), shown(reply))

        def judged(what: bytes, length: int) -> list[dict]:
            """What the origin tells of the one request with a body of this length."""
            one = live.Line(proxy.port)
            one.send(what)
            one.close()
            events = live.still(lambda: service.events("request"))
            return [event for event in events if event["body_bytes"] == length]

        head = live.request("POST", "/v1/lookup", key, more="content-length: 1000\r\n")
        events = judged(head + ask, 1000)
        check("a client that goes in its body", len(events) < 2 and "status" not in str(events), events)
        events = judged(live.request("POST", "/v1/lookup", key, ask + b" " * 77), len(ask) + 77)
        check("a client that goes behind its message", len(events) < 2, events)
        port = service.port
        check("a stop behind the proxy", service.stop() == 0)
        service = live.Service(state, "--listen", f"127.0.0.1:{port}")
        check("the next service", line.ask("GET", "/v1/me", key).status == 200)
        # A request that the origin alone sees = one that was smuggled past the proxy.
        old = len(live.still(lambda: service.events("request")))
        before = len(live.still(lambda: access.read_text().splitlines()))
        pick = random.Random(seed)
        streams = [spoiled(pick, made(pick)) for _ in range(count)]
        with ThreadPoolExecutor(8) as pool:
            list(pool.map(lambda stream: thrown(proxy.port, stream), streams))
        events = live.still(lambda: service.events("request"))[old:]
        lines = [json.loads(one) for one in live.still(lambda: access.read_text().splitlines())[before:]]
        told = Counter(one["status"] for one in lines
            if one["resp_headers"].get("Cache-Control") == ["no-store"])
        # Where chunks break off behind a head Caddy says 502 for itself; the origin has refused that head (B2) by then.
        lost = sum(one["status"] == 502 for one in lines)
        seen = Counter(one["status"] for one in events if "status" in one)
        refused = sum(one.get("code") == "malformed" and "route" not in one for one in events)
        more = seen - told
        check("one request each", not told - seen and set(more) <= {400} and more[400] <= min(lost, refused),
            f"{told} {seen} lost={lost} refused={refused}")
        print(f"behind the proxy streams={count} requests={seen.total()}")
        check("the end behind the proxy", service.stop() == 0)
    finally:
        proxy.stop()
        service.kill()


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("fvapi", type=Path)
    parser.add_argument("caddy", type=Path)
    parser.add_argument("--seed", type=int, default=7)
    parser.add_argument("--count", type=int, default=2000)
    args = parser.parse_args()
    work = Path(tempfile.mkdtemp(prefix="fvapi-proxy-", dir=os.environ.get("TMPDIR")))
    try:
        readers(args.fvapi.resolve(), args.caddy.resolve(), work, args.seed, args.count)
        behind(args.caddy.resolve(), work, args.seed, args.count // 4)
    finally:
        shutil.rmtree(work, ignore_errors=True)
    print(f"proxy failed={len(problems)}")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
