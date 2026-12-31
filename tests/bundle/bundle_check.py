"""Stage `bundle` (contract docs/contracts/U8-bundles.md F): archives beside GNU tar's + Python's, ordinary readers over
them, whole bundles, what a hostile manifest costs, unpacking with a fault at each call.

    bundle_check.py PROBE [--seed N] [--count N]     PROBE = exe fvapi-bundle-probe; shim.c is built with cc
"""

from __future__ import annotations

import argparse
import json
import os
import random
import resource
import shutil
import stat
import subprocess
import sys
import tarfile
import tempfile
import time
import warnings
from collections.abc import Callable
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from bundles import (PIECE, Files, archive, bundle, canonical, content, entry, export,  # noqa: E402
                     manifest, sha256, some)

LONG = "Library/" + "a" * 60 + "/" + "b" * 26 + ".lean"
LIMIT = 4194304


class Probe:
    """The program over lines."""

    def __init__(self, program: Path):
        self.program = program
        self.child = subprocess.Popen([program], stdin=subprocess.PIPE, stdout=subprocess.PIPE)

    def ask(self, *words: object) -> Any:
        assert self.child.stdin and self.child.stdout
        self.child.stdin.write(canonical([str(word) for word in words]) + b"\n")
        self.child.stdin.flush()
        line = self.child.stdout.readline()
        if not line:
            raise SystemExit(f"bundle: the probe ended at {[str(word)[:80] for word in words[:4]]}")
        return json.loads(line)


def fail(why: str, *shown: object) -> None:
    raise SystemExit(f"bundle: {why}" + "".join(f"\n  {one!r}"[:600] for one in shown))


def same(got: object, want: object, what: str) -> None:
    if got != want:
        fail(what, got, want)


def tree(root: Path) -> dict[str, bytes]:
    return {str(path.relative_to(root)): path.read_bytes() for path in sorted(root.rglob("*")) if not path.is_dir()}


def laid(root: Path, files: Files) -> None:
    for path, held in files:
        (root / path).parent.mkdir(parents=True, exist_ok=True)
        (root / path).write_bytes(held)


def listed(files: Files) -> list[list[object]]:
    return [[path, len(held), sha256(held)] for path, held in files]


def gnu(root: Path, files: Files, out: Path) -> bytes:
    """The options of the contract's A2."""
    done = subprocess.run(
        ["tar", "--format=ustar", "-b1", "--mtime=@0", "--owner=0", "--group=0", "--numeric-owner", "--mode=u=rw,go=r",
         "--no-recursion", "--hard-dereference", "-C", root, "-cf", out, *(path for path, _ in files)],
        capture_output=True, text=True, check=True)
    same(done.stderr, "", "GNU tar says something")
    return out.read_bytes()


def writers(probe: Probe, rng: random.Random, count: int, where: Path) -> None:
    """The program, GNU tar + Python write the same bytes; the program reads them back."""
    for number in range(count):
        files: Files = [("manifest.json", rng.randbytes(rng.randrange(700))), *content(rng, 40 if number % 8 else 0)]
        if number == 0:
            files = [files[0], ("Empty.lean", b""), (LONG, b"x" * 512), ("deep/er/and/deeper/File.lean", b"y" * 1300)]
        if number == 1:
            files = [files[0], *((f"d{place // 64:02}/f{place:04}", b"") for place in range(4095))]
        root, out = where / f"tree-{number}", where / "made.tar"
        root.mkdir()
        laid(root, files)
        if number == 2:  # two names of one file on the disk are two files of the archive
            os.link(root / "manifest.json", root / "Twice.lean")
            files = sorted([*files, ("Twice.lean", files[0][1])], key=lambda file: (file[0] != "manifest.json", file[0].encode()))
        named = [word for path, _ in files for word in (path, root / path)]
        same(probe.ask("pack", out, *named), {"bytes": len(archive(files))}, f"pack {number}")
        own = out.read_bytes()
        same(sha256(own), sha256(gnu(root, files, where / "gnu.tar")), f"GNU tar writes other bytes: {number}")
        same(sha256(own), sha256(archive(files)), f"Python writes other bytes: {number}")
        same(probe.ask("archive", out), {"files": listed(files)}, f"archive {number}")
        shutil.rmtree(root)
    print(f"bundle writers: contents={count} failed=0")


def readers(where: Path) -> None:
    """Every ordinary reader that is here: same names + bytes, not a word."""
    files: Files = [("manifest.json", b"{}\n"), ("Empty.lean", b""), (LONG, b"x" * 512),
                    ("deep/er/and/deeper/File.lean", bytes(range(256)) * 5)]
    held = where / "read.tar"
    held.write_bytes(archive(files))
    ways: dict[str, Callable[[Path], list[object]]] = {
        "tar": lambda to: ["tar", "--warning=all", "-xf", held, "-C", to],
        "bsdtar": lambda to: ["bsdtar", "-xf", held, "-C", to],
        "busybox": lambda to: ["busybox", "tar", "-xf", held, "-C", to],
        "7z": lambda to: ["7z", "x", "-y", "-bso0", "-bsp0", f"-o{to}", held],
        "cpio": lambda to: ["sh", "-c", 'cd "$1" && cpio --quiet -id -H ustar <"$2"', "sh", to, held],
    }
    seen, absent = ["python"], []
    for name, command in ways.items():
        if not shutil.which(name):
            absent.append(name)
            continue
        to = where / f"by-{name}"
        to.mkdir()
        done = subprocess.run([str(word) for word in command(to)], capture_output=True, text=True, timeout=60)
        same((done.returncode, done.stdout + done.stderr), (0, ""), f"{name} says something")
        same(tree(to), dict(files), f"{name} finds other files")
        seen.append(name)
    with warnings.catch_warnings(), tarfile.open(held) as opened:
        warnings.simplefilter("error")
        opened.extractall(where / "by-python", filter="data")
    same(tree(where / "by-python"), dict(files), "Python finds other files")
    if "tar" not in seen:
        fail("no GNU tar here")
    print(f"bundle readers: {' '.join(sorted(seen))}; not here: {' '.join(absent) or 'none'}")


def alone(probe: Probe, where: Path) -> None:
    """A manifest without its archive: any text is a path in it (the archive has the rules for these); what comes from others is
    named once for each file, in the files' order."""
    own, unit, said = entry(random.Random(2), 1), export(b"x", []), where / "alone.json"
    for files, parts, want in [
            (["a" * 101], [], True), ([""], [], True), (["../a", "\u0001"], ["\u0001"], True), (["b", "a"], ["b", "a"], True),
            (["a", "a"], ["a"], True), (["a", "a"], ["a", "a"], False), (["a"], ["a", "a"], False), (["a", "b"], ["b", "a"], False),
            (["a"], ["b"], False)]:
        said.write_bytes(canonical(manifest(own, [(path, b"") for path in files], [unit], None,
                                            [{"path": path, "licence_spdx": "MIT", "source": "x"} for path in parts])))
        same("cause" not in probe.ask("manifest", said), want, f"a manifest alone, files {files}, of others {parts}")


def wholes(probe: Probe, rng: random.Random, count: int, where: Path) -> None:
    """Whole bundles: taken, sized, pieces found; the client's tests hold for the right objects + for no spoiled one."""
    alone(probe, where)
    held, said = where / "whole.tar", where / "said.json"
    for number in range(count):
        made, files, texts = some(rng)
        packed = bundle(made, files)
        held.write_bytes(packed)
        (where / "manifest.json").write_bytes(canonical(made))
        unpacked = len(canonical(made)) + sum(len(one) for _, one in files)
        sizes = [[[one, len(text[at:at + PIECE])] for one, at in zip(own["pieces"], range(0, len(text), PIECE), strict=True)]
                 for own, text in zip(made["exports"], texts, strict=True)]
        same(probe.ask("bundle", held), {"files": listed(files), "pieces": sizes, "unpacked_bytes": unpacked}, f"bundle {number}")
        same(probe.ask("manifest", where / "manifest.json"), {"pieces": sizes}, f"manifest {number}")
        for place, text in enumerate(texts):
            pieces = []
            for at, (name, size) in enumerate(sizes[place]):
                pieces.append(where / f"piece-{at}")
                pieces[at].write_bytes(text[at * PIECE:][:PIECE])
                same(probe.ask("piece", where / "manifest.json", name), size, "a piece's size")
                same(probe.ask("object", "piece", size, name, pieces[at]), True, "a right piece")
                same(probe.ask("object", "piece", size + 1, name, pieces[at]), False, "a piece of another size")
            asked = ("export", where / "manifest.json", place)
            same(probe.ask(*asked, *pieces), True, "an export of all its pieces")
            same(probe.ask(*asked, *pieces[1:]), False, "an export without its first piece")
            same(probe.ask(*asked, *pieces, pieces[0]), False, "an export with a piece too many")
        same(probe.ask("piece", where / "manifest.json", "0" * 64), None, "a piece that nobody names")
        lying = made | {"exports": [*made["exports"][:-1], made["exports"][-1] | {"sha256": "f" * 64}]}
        (where / "lying.json").write_bytes(canonical(lying))
        same(probe.ask("export", where / "lying.json", len(texts) - 1, *pieces), False, "an export with another sum")
        same(probe.ask("object", "archive", len(packed), sha256(packed), held), True, "a right archive")
        same(probe.ask("object", "archive", len(packed), "0" * 64, held), False, "an archive of another name")
        own = made["entry"]
        reference = {"sha256": sha256(packed), "path": "/v1/bundles/" + sha256(packed), "packed_bytes": len(packed),
                     "unpacked_bytes": unpacked}
        hit = {"outcome": "hit", "entry": own["id"], "revision": own["revision"], "bundle": reference,
               "other_matches": {"count": 0, "items": []}, "later": 1}
        shown = own | {"has_checker": "checker" in own, "bundle": reference | {"later": 1}, "admitted_ms": 7,
                       "subject": own["subject"] | {"later": 1}}  # a member that no client knows yet changes nothing
        wrong: list[tuple[str, dict[str, Any]]] = [
            ("hit", hit | {"entry": "another"}), ("hit", hit | {"revision": own["revision"] + 1}),
            ("hit", hit | {"bundle": reference | {"packed_bytes": len(packed) + 1}}),
            ("hit", hit | {"bundle": reference | {"sha256": "0" * 64, "path": "/v1/bundles/" + "0" * 64}}),
            ("entry", shown | {"bundle": reference | {"sha256": "0" * 64, "path": "/v1/bundles/" + "0" * 64}}),
            ("entry", shown | {"bundle": reference | {"unpacked_bytes": unpacked - 1}}),
            ("entry", {name: value for name, value in shown.items() if name != "terms"})]
        others: dict[str, Any] = {
            "id": "another", "revision": own["revision"] + 1, "title": "another", "kind": "another", "claim": "another",
            "subject": own["subject"] | {"name": "another"}, "toolchain": "another", "licence_spdx": "MIT", "terms": "another",
            "targets": [*own["targets"][:-1], own["targets"][-1] | {"declaration": "Another"}],
            "checker": {"spec_id": "vf.others", "declaration": "Another", "coverage": "full"}}
        wrong += [("entry", shown | {"has_checker": True if name == "checker" else "checker" in own, name: value})
                  for name, value in others.items()]
        for kind, answer, want in [("hit", hit, True), ("entry", shown, True), *((*one, False) for one in wrong)]:
            said.write_bytes(canonical(answer))
            same(probe.ask(kind, held, said), want, f"{kind} against {answer!r}"[:300])
        spoiled, at = bytearray(packed), rng.randrange(len(packed))
        if at >= 512 + len(canonical(made)) or at < 512:  # another word in the manifest can make another bundle
            spoiled[at] ^= 1 << rng.randrange(8)
            held.write_bytes(spoiled)
            if "cause" not in probe.ask("bundle", held):
                fail(f"a bundle with one bit turned is taken: {number} at {at}")
    print(f"bundle wholes: bundles={count} failed=0")


# What a hostile manifest costs: CPU seconds + peak bytes of a process that reads it.

def hostile() -> dict[str, bytes]:
    rng = random.Random(1)
    own, unit = entry(rng, 1), export(b"x", [])
    good = canonical(manifest(own, [], [unit]))
    many = [f"n{place:06}" for place in range(LIMIT // 13)]
    wide = entry(rng, 256)
    pieces = {**unit, "bytes": 256 * PIECE, "pieces": ["a" * 64] * 256}
    names = [f"d{place:04}/" + "s/" * 45 + "x" for place in range(4095)]
    texts = {
        "a good one": good,
        "numbers": b"[" + b"1," * (LIMIT // 2 - 2) + b"1]",
        "empty lists": b"[" + b"[]," * (LIMIT // 3 - 1) + b"[]]",
        "members": b"{" + b",".join(b'"%s":0' % name.encode() for name in many) + b"}",
        "texts": b"[" + b'"",' * (LIMIT // 3 - 1) + b'""]',
        "one text": b'"' + b"a" * (LIMIT - 2) + b'"',
        "escapes": b'"' + b"\\u0001" * ((LIMIT - 2) // 6) + b'"',
        "depth": b"[" * (LIMIT // 2) + b"]" * (LIMIT // 2),
        "files": canonical(manifest(own, [(name, b"") for name in names], [unit])),
        "of others": canonical(manifest(own, [(name, b"") for name in names], [unit], None,
                                        [{"path": name, "licence_spdx": "MIT", "source": "x"} for name in names])),
        "wide": canonical(manifest(wide, [(name, b"") for name in names], [{**pieces, "sha256": f"{place:064x}"} for place in range(140)],
                                   [min(place, 139) for place in range(256)])),
    }
    axioms = canonical([f"a{place:05}" for place in range(256)])
    texts["axioms"] = good.replace(b'"axioms":[]', b'"axioms":' + axioms * 1)
    return texts


def cost(program: Path, line: bytes) -> tuple[str, float, int]:
    child = subprocess.Popen([program], stdin=subprocess.PIPE, stdout=subprocess.PIPE)
    assert child.stdin and child.stdout
    child.stdin.write(line)
    child.stdin.close()
    said = child.stdout.read().decode()
    _, status, used = os.wait4(child.pid, 0)
    child.returncode = os.waitstatus_to_exitcode(status)
    if child.returncode:
        fail(f"the probe ends with {child.returncode}", line, said)
    return said, used.ru_utime + used.ru_stime, used.ru_maxrss * 1024


SECONDS, BYTES = 5.0, 1 << 28  # seen: 0.34 s, 111 MiB (94 of them this process's own, counted until the exec)


def costs(program: Path, where: Path) -> None:
    held = where / "hostile.json"
    worst: list[str] = []
    for name, text in hostile().items():
        if len(text) > LIMIT:
            fail(f"{name}: {len(text)} bytes")
        held.write_bytes(text)
        said, seconds, size = cost(program, canonical(["manifest", str(held)]) + b"\n")
        taken = "cause" not in json.loads(said)
        if taken != (name in ("a good one", "files", "of others", "wide", "axioms")):
            fail(f"{name}: {said[:200]}")
        worst.append(f"{name}: {len(text)} B {seconds:.2f} s {size >> 20} MiB")
        if seconds > SECONDS or size > BYTES:
            fail(f"{worst[-1]}: above {SECONDS} s or {BYTES >> 20} MiB")
    print("bundle costs: " + "; ".join(worst))


# Unpacking.

class Place:
    """A directory with a content's archive, a place beside it to unpack to, + something outside that links lead to."""

    def __init__(self, where: Path, program: Path, shim: Path):
        self.files: Files = [("manifest.json", b"{}\n"), ("Empty.lean", b""), ("a/One.lean", b"1" * 700),
                             ("a/b/Two.lean", b"2" * 70000), ("c/Three.lean", b"3")]
        self.where, self.program, self.shim, self.number = where, program, shim, 0
        self.held = where / "unpack.tar"
        self.held.write_bytes(archive(self.files))

    def run(self, before: Callable[[Path], object] | None = None, at: int = 0, do: str = "",
            old: bool = False) -> tuple[Path, dict[str, Any] | None, list[str]]:
        """The parent directory, the answer (none: the process was killed), the calls. `old`: a system without renameat2."""
        self.number += 1
        base = self.where / f"unpack-{self.number}"
        parent, outside, log = base / "parent", base / "outside", base / "log"
        for each in (base, parent, outside):
            each.mkdir()
        (outside / "kept").write_bytes(b"kept")
        log.touch()
        if before:
            before(parent)
        env = {**os.environ, "LD_PRELOAD": str(self.shim), "FVAPI_SHIM_LOG": str(log), "FVAPI_SHIM_TO": str(outside),
               "FVAPI_SHIM_AT": str(at), "FVAPI_SHIM_DO": do}
        if old:
            env["FVAPI_SHIM_OLD"] = "1"
        done = subprocess.run([self.program], input=canonical(["unpack", str(self.held), str(parent / "new")]) + b"\n",
                              capture_output=True, env=env, timeout=60)
        same(tree(outside), {"kept": b"kept"}, f"something outside has changed: {do} at {at}")
        answer = json.loads(done.stdout) if done.stdout else None
        if answer is None and do != "kill":
            fail(f"the probe ends with {done.returncode}: {do} at {at}", done.stderr)
        return parent, answer, log.read_text().splitlines()

    def whole(self, path: Path) -> bool:
        """Exactly the content, nobody else's to read."""
        modes = {stat.S_IMODE(each.lstat().st_mode) for each in [path, *path.rglob("*")] if each.is_dir()}
        kinds = {stat.S_IMODE(each.lstat().st_mode) for each in path.rglob("*") if not each.is_dir()}
        return tree(path) == dict(self.files) and modes == {0o700} and kinds == {0o600} and \
            sorted(str(each.relative_to(path)) for each in path.rglob("*") if each.is_dir()) == ["a", "a/b", "c"]

    def told(self, parent: Path, answer: dict[str, Any], what: str) -> bool:
        """Done + all there, or why not + nothing at the path, + what stays is named."""
        new, others = parent / "new", sorted(each.name for each in parent.iterdir())
        if answer == {"done": True}:
            if others != ["new"] or not self.whole(new):
                fail(f"done, but not as it should be: {what}", others)
            return True
        why = answer["why"]
        if "new" in others and (not new.is_dir() or any(new.iterdir())):
            fail(f"not done, but something is at the path: {what}", why)
        if [f"{parent}/{name} stays" for name in others] != sorted(why.split("; ")[1:]):
            fail(f"what stays is not what is named: {what}", why, others)
        return False


def unpacking(program: Path, where: Path) -> None:
    shim = where / "shim.so"
    subprocess.run(["cc", "-O1", "-Wall", "-Werror", "-shared", "-fPIC", "-o", shim, HERE / "shim.c", "-ldl"], check=True)
    place = Place(where, program, shim)
    faults(place, program, where)
    deep(place)


def faults(place: Place, program: Path, where: Path) -> None:
    parent, answer, calls = place.run()
    if not answer or not place.told(parent, answer, "plain"):
        fail("the plain run is not done", answer)
    taken: dict[str, Callable[[Path], object]] = {
        "a directory": lambda path: path.mkdir(), "a file": lambda path: path.write_bytes(b"own"),
        "a link to nothing": lambda path: path.symlink_to("nothing"), "a full directory": lambda path: laid(path, [("own", b"own")])}
    for name, make in taken.items():
        for old in (False, True):
            parent, answer, _ = place.run(lambda parent: make(parent / "new"), old=old)  # noqa: B023 -- called at once
            left = [each.name for each in parent.iterdir()]
            if not answer or "is there already" not in answer.get("why", "") or left != ["new"]:
                fail(f"{name} is at the path already", answer, left)
    same("errno 2" in Probe(program).ask("unpack", place.held, where / "absent" / "new").get("why", ""), True, "no parent")
    relative = where / "relative"
    relative.mkdir()
    subprocess.run([program], input=canonical(["unpack", str(place.held), "new"]) + b"\n", cwd=relative, check=True, capture_output=True)
    same(place.whole(relative / "new"), True, "a path of one name")
    runs, done = 0, 0
    for old in (False, True):
        _, _, calls = place.run(old=old)
        ways = ["errno 5", "errno 28", "every 5", "short", "zero", "kill", "link"]
        for at, call in enumerate(calls, start=1):
            for way in ways:
                name = call.partition(" ")[2]
                if way in ("short", "zero") and not call.startswith("write") or way == "link" and not name:
                    continue
                what = f"{way} at {at} {call}"
                parent, answer, _ = place.run(at=at, do=way, old=old)
                runs += 1
                if way == "link":
                    if not answer or "why" not in answer:
                        fail(f"a link is followed: {what}", answer)
                    continue
                if answer is None:
                    there = parent / "new"
                    empty = old and there.is_dir() and not any(there.iterdir())
                    if os.path.lexists(there) and not empty and not place.whole(there):
                        fail(f"half of it is there: {what}")
                    continue
                done += place.told(parent, answer, what)
                if way == "short" and answer != {"done": True}:
                    fail(f"a short write ends it: {what}", answer)
    cut = where / "cut"
    cut.mkdir()

    def small() -> None:
        resource.setrlimit(resource.RLIMIT_FSIZE, (60000, 60000))

    full = subprocess.run([program], input=canonical(["unpack", str(place.held), str(cut / "new")]) + b"\n", capture_output=True,
                          preexec_fn=small, restore_signals=False, timeout=60)
    same(("errno 27" in json.loads(full.stdout).get("why", ""), list(cut.iterdir())), (True, []), "a file longer than allowed")
    print(f"bundle unpacking: calls={len(calls)} faults={runs} done all the same={done} failed=0")


def deep(place: Place) -> None:
    """As many directories as paths of 100 bytes have room for: few calls for each, not one for every name on its way."""
    ways = [f"{number:04}/" + "s/" * 47 for number in range(400)]
    place.files = [("manifest.json", b"{}"), *((way + "x", b"") for way in ways)]
    place.held.write_bytes(archive(place.files))
    begun = time.monotonic()
    parent, answer, calls = place.run()
    steps = 48 * len(ways) + len(place.files)
    same((answer, tree(parent / "new")), ({"done": True}, dict(place.files)), "many directories")
    print(f"bundle deep: steps={steps} calls={len(calls)} seconds={time.monotonic() - begun:.1f}")
    if len(calls) > 6 * steps:
        fail(f"{len(calls)} calls for {steps} files + directories")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("probe", type=Path)
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--count", type=int, default=60)
    parser.add_argument("--part", action="append", choices=["writers", "readers", "wholes", "costs", "unpacking"])
    told = parser.parse_args()
    program = told.probe.resolve()
    parts: dict[str, Callable[[Path], None]] = {
        "writers": lambda where: writers(Probe(program), random.Random(told.seed), told.count, where),
        "readers": readers,
        "wholes": lambda where: wholes(Probe(program), random.Random(told.seed), told.count, where),
        "costs": lambda where: costs(program, where),
        "unpacking": lambda where: unpacking(program, where)}
    for name in told.part or parts:
        with tempfile.TemporaryDirectory(prefix=f"bundle-{name}-") as where:
            parts[name](Path(where))


if __name__ == "__main__":
    main()
