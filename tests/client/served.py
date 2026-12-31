#!/usr/bin/env python3
"""The client beside a running service (contract docs/contracts/U9-client.md H2): one call through the pinned proxy with
a certificate authority of its own, then the same again from what the call left here, the service gone.

usage: served.py FVAPI CADDY
"""

from __future__ import annotations

import json
import os
import shutil
import socket
import ssl
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT), str(ROOT / "tests/serve"), str(ROOT / "tests/bundle"), str(Path(__file__).resolve().parent)]
import bundles  # noqa: E402
import live  # noqa: E402
import proxy  # noqa: E402
import real  # noqa: E402

from TestsU4.candidates import Candidates  # noqa: E402
from TestsU4N.binding import Trial  # noqa: E402
from TestsU7.reference import keyfile  # noqa: E402
from TestsU7.store import CALLER, STORE, TOKEN, Founder  # noqa: E402

check = live.check
FRONT = """{
	admin off
	persist_config off
	skip_install_trust
	auto_https disable_redirects
}
https://localhost:PORT {
	bind 127.0.0.1
	tls internal
	log {
		output file LOG
		format json
	}
	reverse_proxy 127.0.0.1:ORIGIN {
		request_buffers 2MiB
		response_buffers 5MiB
		transport http {
			versions 1.1
			compression off
			keepalive 2m
		}
	}
}
"""


class Shelf(Founder):
    """The seed's synthetic entry stands for this bundle's own."""

    made: real.Made

    def stage_blob(self, data: bytes) -> dict[str, Any]:
        return super().stage_blob(self.made.archive if data.startswith(b"synthetic public archive ") else data)

    def stage_record(self, kind: str, p: dict[str, Any]) -> dict[str, Any]:
        own = self.made.own
        if kind == "admission-receipt":
            unpacked = sum(len(text) for _, text in self.made.files)
            p["binding"].update(subject=own["subject"], unpacked_bytes=unpacked)
        if kind == "entry-revision":
            p.update({name: own[name] for name in ("title", "claim", "toolchain", "licence_spdx", "terms")})
        return super().stage_record(kind, p)


def stocked(work: Path, made: real.Made) -> Path:
    """A service's state whose store has this bundle's entry, + its pieces."""
    state = work / "state"
    state.mkdir(mode=0o700)
    with Trial(live.FVAPI, work, work / "unused", work, timeout=60).session(state / STORE, record=False) as session:
        world = Shelf(session, store_id=STORE, founder=CALLER)
        world.made = made
        facts = Candidates(world)
        world.batch([{"type": "provision", "caller_id": CALLER, "record": ref} for ref in facts.descriptors()])
        world.batch([facts.admit(facts.draft(made.own["id"], 1, checker=False, targets=made.own["targets"]))])
        world.close()
    keys = state / "keys.json"
    keys.write_bytes(keyfile(TOKEN, CALLER, STORE))
    keys.chmod(0o600)
    for piece in made.pieces:
        name = bundles.sha256(piece)
        file = state / "pieces" / name[:2] / name[2:]
        file.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
        file.write_bytes(piece)
    return state


def trusted(work: Path, port: int) -> Path:
    """The proxy's own root, once it stands behind the name."""
    root, end = work / "caddy/pki/authorities/local/root.crt", time.monotonic() + 30
    while True:
        try:
            context = ssl.create_default_context(cafile=str(root))
            with socket.create_connection(("127.0.0.1", port), timeout=5) as line:
                with context.wrap_socket(line, server_hostname="localhost"):
                    return root
        except OSError:
            if time.monotonic() > end:
                raise
            time.sleep(0.1)


def openssl(*args: str) -> str:
    return subprocess.run(["openssl", *args], check=True, capture_output=True, text=True).stdout.strip()


def stranger(work: Path) -> Path:
    """An authority that has signed nothing here."""
    file = work / "stranger.pem"
    openssl("req", "-x509", "-newkey", "ec", "-pkeyopt", "ec_paramgen_curve:P-256", "-nodes", "-days", "2",
            "-subj", "/CN=stranger", "-keyout", str(work / "stranger.key"), "-out", str(file))
    return file


def believing(work: Path, root: Path) -> list[str]:
    """In front of a command: this machine's own store of certificates has that root alone."""
    store = work / "store"
    store.mkdir()
    for name in (openssl("x509", "-noout", "-subject_hash", "-in", str(root)) + ".0", "ca-certificates.crt"):
        shutil.copy(root, store / name)
    return ["bwrap", "--dev-bind", "/", "/", "--ro-bind", str(store), "/etc/ssl/certs"]


def authorities(bench: real.Bench, work: Path, log: Path, setting: dict[str, str]) -> None:
    """FVAPI_CA stands in place of the machine's store, not beside it (Debian's curl has a directory of its own)."""
    bench.before = believing(work, Path(setting["FVAPI_CA"]))
    told = bench.ask("lookup", "--spec", "nobody.knows", **{**setting, "FVAPI_CA": ""})
    check("the machine's own store counts without a setting", told.code == 3, told)
    many = len(calls(log))
    told = bench.ask("lookup", "--spec", "nobody.knows", **{**setting, "FVAPI_CA": str(stranger(work))})
    check("his authority alone", (told.code, told.value.get("error")) == (5, "unreachable"), told)
    check("curl's reason, not its advice", told.value.get("detail", "").startswith("curl: (60) "), told.value)
    check("nothing went out to it", len(calls(log)) == many, calls(log)[many:])
    bench.before = []


def places(bench: real.Bench, work: Path, log: Path, setting: dict[str, str]) -> None:
    """The cache's directory is the client's alone."""
    loose, victim = work / "loose", work / "victim"
    folders = [loose, loose / "objects", loose / "run"]
    for folder in folders:
        folder.mkdir()
        folder.chmod(0o777)
    # What somebody else could have put there: a link out of it under a run's name, a directory of his own.
    old, long_ago = loose / "run" / "old", time.time() - 7200
    for folder in (victim, old):
        folder.mkdir()
        (folder / "letter").write_text("mine")
        os.utime(folder, (long_ago, long_ago))
    (loose / "run" / ("0" * 32)).symlink_to(victim)
    told = bench.ask("lookup", "--spec", "nobody.knows", **{**setting, "FVAPI_CACHE": str(loose)})
    modes = [oct(folder.stat().st_mode & 0o7777) for folder in folders]
    check("a cache that anybody could write into", (told.code, modes) == (3, ["0o700"] * 3), (told, modes))
    check("what is no run's stays", (victim / "letter").exists() and (old / "letter").exists(), list(loose.rglob("*")))
    linked, hoard = work / "linked", work / "hoard"
    linked.mkdir()
    kept = hoard / ("a" * 32)
    kept.mkdir(parents=True)
    (kept / "letter").write_text("mine")
    os.utime(kept, (long_ago, long_ago))
    hoard.chmod(0o755)
    (linked / "run").symlink_to(hoard)
    told = bench.ask("lookup", "--spec", "nobody.knows", **{**setting, "FVAPI_CACHE": str(linked)})
    left = (told.code, told.value.get("error"), (kept / "letter").exists(), oct(hoard.stat().st_mode & 0o7777))
    check("a link in place of the cache's own directory", left == (2, "usage", True, "0o755"), left)
    full, many = work / "full", len(calls(log))
    full.mkdir(mode=0o755)
    (full / "run" / "old").mkdir(parents=True)
    (full / "letter").write_text("mine")
    told = bench.ask("lookup", "--spec", "nobody.knows", **{**setting, "FVAPI_CACHE": str(full)})
    check("a directory with other things", (told.code, told.value.get("error")) == (2, "usage"), told)
    left = (sorted(one.name for one in full.iterdir()), oct(full.stat().st_mode & 0o7777), len(calls(log)))
    check("it stays as it was, nobody was asked", left == (["letter", "run"], "0o755", many), left)


# Unicode 17's Default_Ignorable_Code_Point (as perl's \p{…} lists it), then the ends of lines + the marks of annotation.
UNSEEN = [0xAD, 0x34F, 0x61C, 0x115F, 0x1160, 0x17B4, 0x17B5, 0x180B, 0x180F, 0x200B, 0x200F, 0x202A, 0x202E, 0x2060, 0x206F,
          0x3164, 0xFE00, 0xFE0F, 0xFEFF, 0xFFA0, 0xFFF0, 0xFFF8, 0x1BCA0, 0x1BCA3, 0x1D173, 0x1D17A, 0xE0000, 0xE0041, 0xE0FFF,
          0x2028, 0x2029, 0xFFF9, 0xFFFB]


def person(bench: real.Bench, setting: dict[str, str]) -> None:
    """What is printed without --json."""
    shown = bench.run("lookup", "--spec", "lib.doubled", **setting).stdout
    before, _, behind = shown.partition("says of itself, unchecked:\n")
    check("the entry's words are told as its own", "claim" not in before and "It holds Lib.doubled" in behind, shown)
    check("what nobody sees is shown", "".join(f"<U+{one:04X}>" for one in UNSEEN) in behind and
          not any(chr(one) in shown for one in UNSEEN), shown)


def calls(log: Path) -> list[str]:
    """What the proxy was asked for, in its order."""
    lines = live.still(lambda: log.read_text() if log.exists() else "").splitlines()
    asked = [json.loads(line)["request"] for line in lines]
    return [f"{one['method']} {one['uri']}" for one in asked]


def passed(told: dict[str, Any], made: real.Made, label: str) -> None:
    check(f"{label}: a pass", (told.get("verdict"), told.get("causes")) == ("pass", []), json.dumps(told)[:1500])
    check(f"{label}: every kernel", told.get("accepted_by") == real.KERNELS, told.get("kernels"))
    check(f"{label}: this export", told["export"]["sha256"] == bundles.sha256(made.export), told["export"])


def main() -> int:
    with tempfile.TemporaryDirectory(prefix="client-served-") as name:
        work = Path(name)
        bench = real.Bench(work / "bench", live.FVAPI)
        made = bench.bundle("Lib.doubled", real.AXIOMS, "It holds Lib.doubled." + "".join(map(chr, UNSEEN)))
        sha256, entry = bundles.sha256(made.archive), made.own["id"]
        service = live.Service(stocked(work, made))
        check("the service is ready", service.port > 0, service.events("failed"))
        log = work / "access.log"
        front = proxy.Caddy(Path(sys.argv[2]).resolve(), work,
                            FRONT.replace("LOG", str(log)).replace("ORIGIN", str(service.port)), "front")
        key = work / "key"
        key.write_bytes(TOKEN + b"\n")
        setting = {"FVAPI_URL": f"https://localhost:{front.port}", "FVAPI_KEY_FILE": str(key),
                   "FVAPI_CA": str(trusted(work, front.port))}
        before = calls(log)
        check("nothing was asked yet", before == [], before)
        text = real.OWN + "theorem wanted (n : Nat) : Mine.twice n = 2 * n := by sorry\n"
        statement = bench.statement("wanted", text)

        told = bench.ask("lookup", "--challenge", statement, **setting)
        check("one call: its exit", told.code == 0, (told.code, told.words[-600:]))
        check("one call: this entry", (told.value.get("entry"), told.value.get("revision")) == (entry, 1), told.value)
        passed(told.value.get("verification", {}), made, "one call")
        kept = Path(told.value["bundle"]["local_path"])
        check("one call: the archive is here", kept.read_bytes() == made.archive, kept)
        check("one call: the entry's words", told.value["claim"] == made.own["claim"], told.value)
        wanted = ["POST /v1/lookup", f"GET /v1/bundles/{sha256}"]
        wanted += [f"GET /v1/bundles/{sha256}/pieces/{bundles.sha256(piece)}" for piece in made.pieces]
        asked = calls(log)
        check("one call: each once", asked[:2] == wanted[:2] and sorted(asked[2:]) == sorted(wanted[2:]), asked)
        print(f"one call: {told.took:.1f} s, {len(asked)} requests, {len(made.export)} bytes of export", flush=True)

        told = bench.ask("lookup", "--spec", "nobody.knows", **setting)
        check("a miss", (told.code, told.value.get("error"), told.value["row"]["state"]) == (3, "miss", "queued"), told)
        folder = work / "folder"
        told = bench.ask("fetch", entry, "--revision", "1", "-o", folder, **setting)
        check("unpacked", told.code == 0 and told.value["directory"] == str(folder), told)
        held = sorted((str(file.relative_to(folder)), file.read_bytes()) for file in folder.rglob("*") if file.is_file())
        check("the bundle's files alone", held == sorted(made.files), [path for path, _ in held])
        told = bench.ask("fetch", entry, "--revision", "2", "-o", work / "second", **setting)
        check("no such revision", (told.code, told.value.get("error")) == (5, "unknown_entry"), told)
        many = len(calls(log))
        told = bench.ask("fetch", sha256, "-o", work / "third", **setting)
        check("what is here is not asked for", told.code == 0 and len(calls(log)) == many, told)

        strange = work / "strange"
        strange.write_bytes(b"fvapi_" + b"0" * 12 + b"_" + b"0" * 64)
        told = bench.ask("lookup", "--spec", "lib.doubled", **{**setting, "FVAPI_KEY_FILE": str(strange)})
        check("another key", (told.code, told.value.get("error")) == (5, "unauthorized"), told)
        many = len(calls(log))
        told = bench.ask("lookup", "--spec", "lib.doubled", **{**setting, "FVAPI_CA": ""})
        check("an unknown authority", (told.code, told.value.get("error")) == (5, "unreachable"), told)
        check("it is told nothing", len(calls(log)) == many, calls(log)[many:])
        authorities(bench, work, log, setting)
        places(bench, work, log, setting)
        person(bench, setting)

        check("the service's end", service.stop() == 0)
        told = bench.ask("lookup", "--spec", "lib.doubled", **setting)
        check("no service behind the proxy", (told.code, told.value.get("error")) == (5, "unreachable"), told)
        front.stop()
        told = bench.ask("verify", folder, "--challenge", statement)
        check("without a service: its exit", told.code == 0, (told.code, told.words[-600:]))
        passed(told.value, made, "without a service")
        print(f"without a service: {told.took:.1f} s", flush=True)
    print(f"client served: failed={len(live.problems)}")
    return 1 if live.problems else 0


if __name__ == "__main__":
    sys.exit(main())
