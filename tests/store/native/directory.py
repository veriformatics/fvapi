"""The native test driver on a real directory against the model backend (docs/contracts/U4B-native.md R13): one
session of commands on both, then the directory = the model's exported image; a second process opens it, a third
one is refused while it is held. A directory as a fixture: imported, exported + observed by both, the same answers
(V08, V14, V15, E-A67, E-A72); links that the host or a fixture cannot hold (E-A67b); a store's name that is taken is
left alone.

usage: python3 -I tests/store/native/directory.py DRIVER BLIND [CASE ...]
DRIVER = fvapi-store-native-conform (every call beside the reviewed kernel text) or, without the case "witness", fvapi."""

from __future__ import annotations

import os
import shlex
import sys
import tempfile
from collections.abc import Callable
from pathlib import Path
from typing import Any

if len(sys.argv) < 3:
    print(__doc__, file=sys.stderr)
    sys.exit(2)
sys.path.insert(0, str(Path(sys.argv[2]).resolve()))

from TestsU4.diagnostic import Transfer  # noqa: E402
from TestsU4.image import Image  # noqa: E402
from TestsU4.model import World  # noqa: E402
from TestsU4.oracle import FOUNDER, STORE_ID, canonical, configure, id128  # noqa: E402
from TestsU4.transport import DriverCrash, Failure, Harness, Reply, Session, SetupError  # noqa: E402

EXPORT = {"op": "export", "include_unselected": True}
PIN = id128(620001)


class Native:
    """Sessions of one driver on one root."""

    def __init__(self, driver: Path, root: Path):
        self.root = root
        self.script = root.parent / f"{root.name}.sh"
        words = [str(driver), "dev", "store", "run", "--backend", "native", "--root", str(root)]
        self.script.write_text(f"#!/bin/sh\nexec {shlex.join(words)}\n")
        self.script.chmod(0o755)

    def session(self) -> Session:
        return Harness(self.script).session("native")

    def tree(self) -> dict[str, bytes]:
        return {str(path.relative_to(self.root)): path.read_bytes() for path in self.root.rglob("*") if path.is_file()}


def said(reply: Reply) -> str:
    error = reply.header.get("error")
    return reply.header["decision"] if error is None else "/".join(str(value) for value in error.values())


def commands(s: Session) -> World:
    world = World(s)
    for number, statement in enumerate(("first", "second"), start=1):
        s.send({"op": "enqueue", "ticket": id128(620100 + number), "command": world.request(statement=statement)})
    settled = s.send({"op": "drain"}).ok()["settled"]
    if [set(item["result"]) for item in settled] != [{"result"}, {"result"}]:
        raise AssertionError(f"drain settled {settled}")
    s.send({"op": "batch", "commands": [world.request(statement="third")]}).ok()
    return world


def image(driver: Path, root: Path) -> str:
    native = Native(driver, root)
    with Harness(driver).session() as model, native.session() as s:
        commands(model)
        commands(s)
        wanted = Image.from_export(model.send(EXPORT)).files
        s.send({"op": "close"}).ok()
    tree = native.tree()
    paths = sorted(path for path in {*tree, *wanted} if tree.get(path) != wanted.get(path))
    return f"other bytes under {paths[:4]}" if paths else "same image"


def reopened(driver: Path, root: Path) -> str:
    native = Native(driver, root)
    with native.session() as s:
        commands(s)
        before = s.send({"op": "pin", "pin": PIN}).ok()["snapshot"]
        s.send({"op": "close"}).ok()
    with native.session() as s, native.session() as other:
        s.send(configure()).ok()
        opened = s.send({"op": "open"}).ok()
        other.send(configure()).ok()
        held = said(other.send({"op": "open"}))
        again = said(other.send({"op": "init", "store_id": STORE_ID, "founder": FOUNDER}))
        s.send({"op": "close"}).ok()
    return f"{'same state' if opened == before else 'other state'}, held {held}, init {again}"


def loose(driver: Path) -> Image:
    """A store's image + a blob, a temporary + a link that no generation selects."""
    with Harness(driver).session() as model:
        commands(model)
        image = Image.from_export(model.send(EXPORT))
    image.put_blob(b"in no generation")
    image.files[f"tmp/.fvapi-tmp-{id128(620201)}"] = b"half a rec"
    image.special[f"tmp/.fvapi-tmp-{id128(620202)}"] = {"kind": "symlink", "target": "leads/nowhere"}
    return image


def fixture(driver: Path, root: Path) -> str:
    """Every form of an export after the same import, page by page; what it read of the store shows in the counts."""
    image = loose(driver)

    def answers(s: Session) -> list[Any]:
        s.send(configure()).ok()
        image.import_into(s)
        told: list[Any] = [s.send({"op": "open"}).header]
        for unselected in (False, True):
            reply = s.send({**EXPORT, "include_unselected": unselected})
            told += [reply.header, reply.bodies]
        request = {**EXPORT, "paged": True}
        transfer = Transfer.from_reply(s.send(request), s)
        transfer.collect()
        told += [transfer.start, s.send(request).header, {key: (page.header, page.bodies) for key, page in transfer.pages.items()}]
        told.append(s.send({"op": "diagnostic-release", "transfer_id": transfer.ident, "ack": True}).header)
        return [*told, s.send({"op": "observe"}).ok()["counts"], said(s.send({"op": "close"}))]

    with Harness(driver).session() as model, Native(driver, root).session() as s:
        wanted, got = answers(model), answers(s)
    other = [number for number, pair in enumerate(zip(wanted, got, strict=True)) if pair[0] != pair[1]]
    return f"other answers {other}" if other else "same answers"


def ended(native: Native, act: Callable[[Session], str]) -> str:
    """What `act` says, or how the run ended on it: rc, the diagnostic."""
    s = native.session()
    try:
        with s:
            return act(s)
    except (DriverCrash, Failure, SetupError):
        last = s.harness.evidence.invocations[-1]
        return f"rc {last['rc']} {str(last['stderr']).split()[-1]}"


def links(driver: Path, root: Path) -> str:
    """E-A67b: a target that no link here can hold ends the import before anything is made; one that no fixture can
    spell ends an export that covers it, no other."""
    root.mkdir()
    image = loose(driver)
    names = [f"tmp/.fvapi-tmp-{id128(620203 + number)}" for number in range(3)]

    def imported(name: str, target: str) -> str:
        native = Native(driver, root / name)
        image.special[names[0]] = {"kind": "symlink", "target": target}
        nodes, bodies = image.nodes()

        def act(s: Session) -> str:
            s.send(configure()).ok()
            return said(s.send({"op": "import", "nodes": nodes, "acknowledgments": []}, bodies))

        word = ended(native, act)
        if not native.root.exists():
            return f"{word} + nothing made"
        return f"{word} + {'exact' if os.readlink(native.root / names[0]) == target else 'other target'}"

    def exported(place: str, unselected: bool) -> str:
        # Behind the run's back, which the witness would not stand.
        native = Native(driver.with_name("fvapi"), root / "longest")

        def act(s: Session) -> str:
            s.send(configure()).ok()
            s.send({"op": "open"}).ok()
            before = s.send({"op": "export"}).header
            if (native.root / place).exists():
                (native.root / place).rename(native.root / "aside")
            os.symlink(b"no text \xff", native.root / place)
            after = s.send({"op": "export", "include_unselected": unselected}).header
            return "same nodes" if after == before else "other nodes"

        return ended(native, act)

    return ", ".join([imported("zero", "zero\0byte"), imported("long", "x" * 4096), imported("longest", "x" * 4095),
                      exported(names[1], False), exported(names[2], True), exported("tmp", False)])


def taken(driver: Path, root: Path) -> str:
    """The name of the root taken by a directory, a file, a link to nothing."""
    nodes, bodies = loose(driver).nodes()
    root.mkdir()
    places = [root / "directory", root / "file", root / "link"]
    places[0].mkdir()
    places[1].write_bytes(b"kept")
    places[2].symlink_to("nowhere")
    words = []
    for place in places:
        with Native(driver, place).session() as s:
            s.send(configure()).ok()
            words.append(said(s.send({"op": "import", "nodes": nodes, "acknowledgments": []}, bodies)))
    kept = not any(places[0].iterdir()) and places[1].read_bytes() == b"kept" and not places[2].exists()
    return f"{' '.join(words)}, {'left alone' if kept else 'changed'}"


NUMBERS = ("description", "fd", "inode", "parent", "source_parent", "target_parent")
SHARED = ("counts", "events", "acknowledgments", "accepted")


def plain(event: dict[str, Any]) -> dict[str, Any]:
    """An event but for the numbers that the kernel or the run gave its files."""
    event = {**event, "operands": {key: value for key, value in event.get("operands", {}).items() if key not in NUMBERS}}
    if event.get("call", "").startswith(("open_", "create_file", "read_file")) and event["kind"] == "call_after":
        event["result"] = {key: value for key, value in event["result"].items() if key != "value"}
    return event


def seeing(size: int) -> dict[str, Any]:
    return {**configure(), "observation_limits": {"events": 65536, "bytes": size, "windows": 65536}}


def observed(driver: Path, root: Path) -> str:
    """V15 of the same commands: the model's calls + events, no image; whole up to its own size, paged one byte below."""
    root.mkdir()
    with Harness(driver).session() as model, Native(driver, root / "store").session() as s:
        for session in (model, s):
            commands(session)
            session.send({"op": "close"}).ok()
        wanted, got = model.send({"op": "observe"}).ok(), s.send({"op": "observe"}).ok()
        same = set(got) == {"sequence", "counts", "events", "attachments"} and got["attachments"] == []
        same = same and all(got[key] == wanted[key] for key in ("sequence", "counts"))
        same = same and [plain(event) for event in got["events"]] == [plain(event) for event in wanted["events"]]
        size = len(canonical(got))
        s.send(seeing(size)).ok()
        whole = s.send({"op": "observe"}).ok() == got
        s.send(seeing(size - 1)).ok()
        transfer = Transfer.from_reply(s.send({"op": "observe"}), s, byte_limit=size - 1)
        reference = Transfer.from_reply(model.send({"op": "observe", "paged": True}), model)
        transfer.collect()
        reference.collect()
        paged = transfer.start["model"] is False and all(transfer.items[key] == got[key] for key in ("counts", "events"))
        paged = paged and transfer.items["acknowledgments"] == reference.items["acknowledgments"] != []
        paged = paged and not any(total for key, total in transfer.totals.items() if key not in SHARED)
    s = Native(driver, root / "small").session()
    try:
        with s:
            commands(s)
            s.send({"op": "close"}).ok()
            s.send(seeing(sum(len(canonical(event)) for event in got["events"]))).ok()
            small = said(s.send({"op": "observe"}))
    except (DriverCrash, Failure, SetupError):
        small = f"rc {s.process.wait(10)}"
    return f"{'same run' if same else 'other run'}, {'whole' if whole else 'cut'}, {'same pages' if paged else 'other pages'}, {small}"


def split(driver: Path, root: Path) -> str:
    """E-A66b: 45 tickets whose answers could each hold a row; a native drain settles as many as fit one frame at worst."""
    with Native(driver, root).session() as s:
        world, sizes = World(s), []
        for number in range(45):
            s.send({"op": "enqueue", "ticket": id128(620301 + number), "command": world.request(statement=f"goal {number}")})
        while settled := s.send({"op": "drain"}).ok()["settled"]:
            if any(set(item["result"]) != {"result"} for item in settled):
                raise AssertionError(f"drain settled {settled}")
            sizes.append([item["ticket"] for item in settled])
        order = [ticket for tickets in sizes for ticket in tickets] == [id128(620301 + number) for number in range(45)]
    return f"{'+'.join(str(len(tickets)) for tickets in sizes)}{'' if order else ' out of order'}"


PLANTS = (1, 2, 40, 400)


def witness(driver: Path, root: Path) -> str:
    """A wrong answer told to the witness at one call ends the driver there."""
    codes = []
    for number in PLANTS:
        os.environ["FVAPI_CONFORM_PLANT"] = str(number)
        s = Native(driver, root.parent / f"{root.name}-{number}").session()
        del os.environ["FVAPI_CONFORM_PLANT"]
        try:
            with s:
                commands(s)
            codes.append("unseen")
        except (Failure, DriverCrash):
            codes.append(str(s.process.wait(10)))
    return " ".join(codes)


CASES: dict[str, tuple[Callable[[Path, Path], str], str]] = {
    "image": (image, "same image"),
    "reopened": (reopened, "same state, held store_locked, init exists"),
    "fixture": (fixture, "same answers"),
    "links": (links, "rc 70 fixture_unrepresentable + nothing made, rc 70 fixture_unrepresentable + nothing made, ok + exact, "
              "same nodes, rc 70 fixture_unrepresentable, rc 70 fixture_unrepresentable"),
    "taken": (taken, "exists exists exists, left alone"),
    "observed": (observed, "same run, whole, same pages, rc 70"),
    "split": (split, "39+6"),
    "witness": (witness, " ".join("99" for _ in PLANTS)),
}


def main(driver: Path, names: list[str]) -> int:
    failed = 0
    with tempfile.TemporaryDirectory(prefix="fvapi-native-", dir=os.environ.get("FVAPI_NATIVE_DIR")) as work:
        for name in names or CASES:
            play, want = CASES[name]
            try:
                got = play(driver, Path(work, name))
            except Exception as problem:
                got = f"{type(problem).__name__}: {problem}"[:400]
            failed += got != want
            print(f"{'PASS' if got == want else 'FAIL'} {name}: {got}{'' if got == want else ' | wanted ' + want}", flush=True)
    print(f"directory: cases={len(names or CASES)} failed={failed}")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main(Path(sys.argv[1]).resolve(), sys.argv[3:]))
