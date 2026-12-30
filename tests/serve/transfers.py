#!/usr/bin/env python3
"""Bundles over the running service (contract docs/contracts/U8-bundles.md C): the archives on record,
the pieces that their manifests name, every way in which a piece can be wrong, the places, readers
that stop; behind the proxy a slow reader keeps no place.

usage: transfers.py FVAPI CADDY [--seed N]
"""

import argparse
import json
import os
import random
import socket
import sys
import tempfile
import time
from collections.abc import Callable
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "bundle"))
sys.path.insert(0, str(Path(__file__).resolve().parent))
import bundles
import live
import proxy

from TestsU4.candidates import Candidates
from TestsU4.oracle import target
from TestsU4N.binding import Trial
from TestsU7.reference import keyfile
from TestsU7.store import CALLER, STORE, TOKEN, Founder

check = live.check
KEY = TOKEN.decode()
PLACES = 8
MIB = 1 << 20


class Shelf(Founder):
    """The seed's synthetic archives stand for those in `given`."""

    given: dict[bytes, bytes] = {}

    def stage_blob(self, data: bytes) -> dict:
        return super().stage_blob(self.given.get(data, data))


def stocked(work: Path, archives: list[bytes]) -> Path:
    """A state whose store has an entry for each archive."""
    state = work / "state"
    state.mkdir(mode=0o700)
    trial = Trial(live.FVAPI, work, work / "unused", work, timeout=60)
    with trial.session(state / STORE, record=False) as session:
        world = Shelf(session, store_id=STORE, founder=CALLER)
        facts = Candidates(world)
        refs = facts.descriptors()
        world.batch([{"type": "provision", "caller_id": CALLER, "record": ref} for ref in refs])
        for place, held in enumerate(archives):
            name = f"e{place}"
            world.given[f"synthetic public archive {name} revision 1\n".encode()] = held
            world.batch([facts.admit(facts.draft(name, 1, targets=[target(name, 1)]))])
        world.close()
    keys = state / "keys.json"
    keys.write_bytes(keyfile(TOKEN, CALLER, STORE))
    keys.chmod(0o600)
    return state


def put(state: Path, held: bytes) -> Path:
    name = bundles.sha256(held)
    file = state / "pieces" / name[:2] / name[2:]
    file.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
    file.write_bytes(held)
    return file


def way(archive: bytes, piece: bytes | None = None) -> str:
    behind = "" if piece is None else f"/pieces/{bundles.sha256(piece)}"
    return f"/v1/bundles/{bundles.sha256(archive)}{behind}"


class Stuck:
    """A reader that takes its reply's first bytes, then nothing."""

    def __init__(self, port: int, target: str) -> None:
        self.socket = socket.socket()
        self.socket.setsockopt(socket.SOL_SOCKET, socket.SO_RCVBUF, 4096)
        self.socket.settimeout(20)
        self.socket.connect(("127.0.0.1", port))
        self.socket.sendall(live.request("GET", target, KEY))
        self.held = self.socket.recv(64)
        self.status = int(self.held.split(b" ")[1])

    def rest(self) -> bytes:
        """The body, read to its end."""
        while b"\r\n\r\n" not in self.held:
            self.held += self.socket.recv(65536)
        head, body = self.held.split(b"\r\n\r\n", 1)
        length = int(head.lower().split(b"content-length: ")[1].split(b"\r\n")[0])
        while len(body) < length:
            body += self.socket.recv(65536)
        return body

    def close(self) -> None:
        self.socket.close()


def gone(file: Path) -> None:
    file.unlink()


def folder(file: Path) -> None:
    file.unlink()
    file.mkdir()


def link(file: Path) -> None:
    file.rename(file.with_name("aside"))
    file.symlink_to("aside")


def pipe(file: Path) -> None:
    file.unlink()
    os.mkfifo(file)


def cut(file: Path) -> None:
    os.truncate(file, file.stat().st_size - 1)


def longer(file: Path) -> None:
    with file.open("ab") as held:
        held.write(b"x")


def other(file: Path) -> None:
    held = bytearray(file.read_bytes())
    held[len(held) // 2] ^= 1
    file.write_bytes(held)


# What stands where the piece should + the word that the event has for it.
WRONG: list[tuple[Callable[[Path], None], str]] = [
    (gone, "missing"), (folder, "kind"), (link, "kind"), (pipe, "kind"),
    (lambda file: file.chmod(0), "io"), (cut, "size"), (longer, "size"), (other, "digest"),
]


def named(service: live.Service, rng: random.Random, state: Path, held: list[bytes],
          pieces: list[list[bytes]], blob: str) -> None:
    """Each archive + piece as it is; no other name has anything."""
    for archive, own in zip(held, pieces, strict=True):
        for piece in [None, *own]:
            reply = service.ask("GET", way(archive, piece), KEY)
            wanted = archive if piece is None else piece
            check("the bytes of the name", reply.status == 200 and reply.body == wanted, reply.status)
            check("what they are", reply.fields["content-type"] == "application/octet-stream")
    first, name = held[0], bundles.sha256(held[0])
    lone = rng.randbytes(700)
    put(state, lone)
    foreign = bundles.sha256(pieces[1][-1])
    for target_ in [f"/v1/bundles/{'0' * 64}", f"/v1/bundles/{name.upper()}", f"/v1/bundles/{name[1:]}",
                    f"/v1/bundles/{name}0", f"/v1/bundles/{name[:-1]}%61", f"/v1/bundles/{blob}",
                    way(first, lone), way(lone), f"{way(first)}/pieces/{name}", f"{way(first)}/pieces/{foreign}",
                    f"{way(first)}/pieces/x", f"/v1/bundles/x/pieces/{foreign}"]:
        reply = service.ask("GET", target_, KEY)
        check(f"{target_[:40]} names nothing", (reply.status, reply.value.get("error")) == (404, "unknown_bundle"),
              reply.body)
        check("an error is JSON", reply.fields["content-type"] == "application/json")
    check("without a key", service.ask("GET", way(first)).status == 401)
    check("a query", service.ask("GET", way(first) + "?x=1", KEY).status == 400)
    check("a slash behind it", service.ask("GET", way(first) + "/", KEY).value["error"] == "unknown_route")
    line = live.Line(service.port)
    kept = [line.ask("GET", way(first, piece), KEY).body for piece in [None, *pieces[0]]]
    check("one connection for all", kept == [first, *pieces[0]])
    line.close()


def wrong(service: live.Service, state: Path, archive: bytes, piece: bytes, odd: bytes) -> None:
    """A piece that is not what its name says: the service's own failure + a word for the founder."""
    said = 0
    for change, why in WRONG:
        file = put(state, piece)
        change(file)
        reply = service.ask("GET", way(archive, piece), KEY)
        said += 1
        told = live.still(lambda: service.events("damaged"))
        check(f"{why}: a failure", reply.status == 500 and reply.value["error"] == "internal", reply.body[:200])
        check(f"{why}: told", len(told) == said and (told[-1]["what"], told[-1]["why"]) == ("piece", why), told[-1:])
        if file.is_dir():
            file.rmdir()
        elif file.exists() or file.is_symlink():
            file.unlink()
        file.with_name("aside").unlink(missing_ok=True)
    put(state, piece)
    check("whole again", service.ask("GET", way(archive, piece), KEY).body == piece)
    reply = service.ask("GET", way(odd, piece), KEY)
    told = live.still(lambda: service.events("damaged"))
    check("a piece of what is no bundle", reply.status == 500, reply.body[:200])
    check("its word", (told[-1]["what"], told[-1]["why"]) == ("archive", "form"), told[-1:])
    check("nothing else in the word", set(told[-1]) == {"event", "at_ms", "what", "why"}, told[-1:])


def resident(service: live.Service) -> int:
    status = Path(f"/proc/{service.process.pid}/status").read_text()
    return int(status.split("VmRSS:")[1].split()[0]) * 1024


def places(service: live.Service, archive: bytes, piece: bytes) -> None:
    """Eight at a time, whatever their readers do; others go on beside them."""
    for _ in range(12):  # what the reading itself leaves behind is no part of the measure
        service.ask("GET", way(archive, piece), KEY)
    rest = resident(service)
    readers = [Stuck(service.port, way(archive, piece)) for _ in range(PLACES)]
    check("eight at a time", [reader.status for reader in readers] == [200] * PLACES)
    grown = resident(service) - rest
    check("eight stuck readers' memory", grown <= 128 * MIB, grown)
    ninth = service.ask("GET", way(archive, piece), KEY)
    check("the ninth", (ninth.status, ninth.value["error"]) == (503, "busy"), ninth.body)
    check("the ninth archive", service.ask("GET", way(archive), KEY).status == 503)
    ask = json.dumps({"spec_id": "e0"}).encode()
    check("a lookup beside them", service.ask("POST", "/v1/lookup", KEY, ask).status == 200)
    check("health beside them", service.ask("GET", "/v1/health").status == 200)
    check("read to its end", readers[0].rest() == piece)
    for reader in readers:
        reader.close()
    end = time.monotonic() + 20
    while service.ask("GET", way(archive), KEY).status != 200 and time.monotonic() < end:
        time.sleep(0.05)
    again = [Stuck(service.port, way(archive, piece)) for _ in range(PLACES)]
    check("eight again", [reader.status for reader in again] == [200] * PLACES)
    for reader in again:
        reader.close()
    print(f"places: eight stuck readers of 4 MiB +{grown / MIB:.0f} MiB")


def together(service: live.Service, rng: random.Random, held: list[bytes], pieces: list[list[bytes]]) -> None:
    """Several at once, each its own bytes."""
    wanted = [(archive, piece) for archive, own in zip(held, pieces, strict=True) for piece in [None, *own]] * 4
    rng.shuffle(wanted)

    def one(pair: tuple[bytes, bytes | None]) -> bool:
        return service.ask("GET", way(*pair), KEY).body == (pair[0] if pair[1] is None else pair[1])

    with ThreadPoolExecutor(5) as pool:
        check("several at once", all(pool.map(one, wanted)))


def proxied(service: live.Service, caddy: Path, work: Path, archive: bytes, piece: bytes, long: bytes) -> None:
    """The proxy takes a whole piece at once: its slow readers keep no place of ours. An archive longer than its
    room does keep one (this shows that the test can fail)."""
    config = proxy.PROXY.replace("LOG", str(work / "access.log")).replace("ORIGIN", str(service.port))
    room = config.replace("request_buffers 2MiB", "request_buffers 2MiB\n\t\tresponse_buffers 5MiB")
    front = proxy.Caddy(caddy, work, room, "front")
    try:
        line = live.Line(front.port)
        for wanted, target_ in [(archive, way(archive)), (piece, way(archive, piece)), (long, way(long))]:
            reply = line.ask("GET", target_, KEY)
            check("the same bytes behind the proxy", reply.body == wanted)
            check("what they are", reply.fields["content-type"] == "application/octet-stream")
        line.close()
        for target_, all_ in [(way(archive, piece), True), (way(long), False)]:
            readers = [Stuck(front.port, target_) for _ in range(PLACES + 4)]
            said = [reader.status for reader in readers]
            check(f"slow readers behind the proxy: {'each' if all_ else 'eight'}",
                  said == [200] * (PLACES + 4) if all_ else said[:PLACES] == [200] * PLACES and 503 in said, said)
            for reader in readers:
                reader.close()
            time.sleep(0.5)
    finally:
        front.stop()


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("fvapi")
    parser.add_argument("caddy", type=Path)
    parser.add_argument("--seed", type=int, default=5)
    args = parser.parse_args()
    rng = random.Random(args.seed)
    big, small = rng.randbytes(2 * bundles.PIECE + 1234), rng.randbytes(999)
    texts = [[big, small], [big[: bundles.PIECE] + b"another end"]]
    held, pieces = [], []
    for own in texts:
        files = bundles.content(rng)
        exports = [bundles.export(text, ["propext"]) for text in own]
        made = bundles.manifest(bundles.entry(rng, targets=len(own)), files, exports)
        held.append(bundles.bundle(made, files))
        pieces.append([text[at : at + bundles.PIECE] for text in own for at in range(0, len(text), bundles.PIECE)])
    odd = b"no archive at all\n"
    files = [("Long", rng.randbytes(12 * MIB))]
    long = bundles.bundle(bundles.manifest(bundles.entry(rng, 1), files, [bundles.export(b"x", [])]), files)
    with tempfile.TemporaryDirectory(prefix="fvapi-transfers-") as name:
        work = Path(name)
        state = stocked(work, [*held, odd, long])
        for own in pieces:
            for piece in own:
                put(state, piece)
        service = live.Service(state)
        blob = bundles.sha256(b"synthetic independent challenge artifact\x00\xff")
        named(service, rng, state, held, pieces, blob)
        for one in [odd, long]:
            check("what is offered, whatever it is", service.ask("GET", way(one), KEY).body == one)
        wrong(service, state, held[0], pieces[0][0], odd)
        places(service, held[0], pieces[0][0])
        together(service, rng, held, pieces)
        proxied(service, args.caddy, work, held[0], pieces[0][0], long)
        check("the end", service.stop() == 0)
        text = service.log.read_text()
        names = [bundles.sha256(one) for one in [*held, odd, *pieces[0], *pieces[1]]]
        check("events without a name", not any(name in text for name in names))
        check("events of the route", all(e["route"] == "bundle" for e in service.events("request")
                                         if e.get("code") == "unknown_bundle"))
    print(f"transfers: failed={len(live.problems)}")
    return 1 if live.problems else 0


if __name__ == "__main__":
    sys.exit(main())
