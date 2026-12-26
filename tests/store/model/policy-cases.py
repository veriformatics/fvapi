"""What the tables fix for the storage policy beyond the healthy path (U4-tables E-A65, E-A68, E-A72 ... E-A75; model
backend): captures read to the size their stat gave, one meaning per errno, an export that stops + fails like any
operation, a close whose last drain fails, an import inside a run, an init after a lost root.

usage: python3 -I tests/store/model/policy-cases.py DRIVER BLIND [CASE ...]"""

from __future__ import annotations

import sys
from collections.abc import Callable
from pathlib import Path
from typing import Any

if len(sys.argv) < 3:
    print(__doc__, file=sys.stderr)
    sys.exit(2)
sys.path.insert(0, str(Path(sys.argv[2]).resolve()))

from TestsU4.crash_oracle import choose, count  # noqa: E402
from TestsU4.image import Image, genesis_image  # noqa: E402
from TestsU4.model import World  # noqa: E402
from TestsU4.oracle import FOUNDER, STORE_ID, configure, id128  # noqa: E402
from TestsU4.transport import Harness, Reply, Session  # noqa: E402

BODY = b"orphan body"
TICKETS = (id128(610001), id128(610002))


def said(reply: Reply) -> str:
    header = reply.header
    if header["decision"] == "ok":
        nested = header["result"].get("response") if isinstance(header["result"], dict) else None
        return said(Reply(nested, reply.bodies)) if isinstance(nested, dict) and "decision" in nested else "ok"
    if "stopped" in header:
        return "stopped " + header["stopped"]["pending"]["op"]
    if header["decision"] == "pending":
        return "pending"
    error = header["error"]
    second = error.get("secondary")
    return "/".join(str(error[key]) for key in ("tag", "stage", "resource", "operation", "errno") if key in error) + (
        f" then {second['operation']}/{second['errno']}" if second else "")


def faults(s: Session, *rows: tuple[str, str, int, dict[str, Any]]) -> None:
    s.send({"op": "faults", "script": [{"call": call, "role": role, "occurrence": occurrence, "result": result}
                                       for call, role, occurrence, result in rows]}).ok()


def seen(s: Session) -> dict[str, Any]:
    return s.send({"op": "observe"}).ok()


def cut(s: Session, hook: str, role: str | None, occurrence: int) -> None:
    s.send({"op": "cut", "hook": hook, "occurrence": occurrence, **({"role": role} if role else {})}).ok()


def resumed(s: Session, reply: Reply) -> Reply:
    return s.send({"op": "continue", "stop_id": reply.header["stopped"]["stop_id"]})


def started(s: Session, image: Image) -> None:
    s.send(configure()).ok()
    image.import_into(s)


def with_orphans(s: Session) -> Image:
    """An open store beside objects no root names."""
    image = genesis_image()
    image.put_blob(BODY)
    started(s, image)
    s.send({"op": "open"}).ok()
    return image


EXPORT = {"op": "export", "include_unselected": True}


def orphan_read(s: Session, later: int = 1) -> int:
    return count(seen(s), "read", "object_final") + later


def early_current(s: Session) -> str:
    image = genesis_image()
    good = image.files["CURRENT"]
    image.files["CURRENT"] = good + b"\n"
    started(s, image)
    faults(s, ("read", "current", 1, {"short": len(good)}), ("read", "current", 2, {"zero": True}))
    return said(s.send({"op": "open"}))


def early_object(s: Session) -> str:
    image = genesis_image()
    path = next(path for path in image.files if path.startswith("records/"))
    good = image.files[path]
    image.files[path] = good + b"\n"
    started(s, image)
    faults(s, ("read", "object_final", 1, {"short": len(good)}), ("read", "object_final", 2, {"zero": True}))
    return said(s.send({"op": "open"}))


def early_export(s: Session) -> str:
    with_orphans(s)
    at = orphan_read(s)
    faults(s, ("read", "object_final", at, {"short": 4}), ("read", "object_final", at + 1, {"zero": True}))
    return said(s.send(EXPORT))


def refused_open(call: str, role: str, errno: int) -> Callable[[Session], str]:
    def play(s: Session) -> str:
        started(s, genesis_image())
        faults(s, (call, role, 1, {"errno": errno}))
        return said(s.send({"op": "open"}))
    return play


def root_exists(s: Session) -> str:
    s.send(configure()).ok()
    faults(s, ("mkdir", "root", 1, {"errno": 17}))
    return said(s.send({"op": "init", "store_id": STORE_ID, "founder": FOUNDER}))


def export_stopped(s: Session) -> str:
    image = with_orphans(s)
    cut(s, "before.read", "object_final", orphan_read(s))
    first = s.send(EXPORT)
    if "stopped" not in first.header:
        return said(first)
    second = resumed(s, first)
    nested = second.ok()["response"]
    paths = {node["path"]: second.bodies.get(node.get("data", "")) for node in nested["result"]["fixture"]["nodes"]}
    whole = all(paths.get(path) == data for path, data in image.files.items())
    return f"{said(first)}, {said(second)}, {'whole' if whole else 'torn'}, {said(s.send({'op': 'pin', 'pin': TICKETS[0]}))}"


def export_failed_stopped(s: Session) -> str:
    with_orphans(s)
    at = orphan_read(s)
    faults(s, ("read", "object_final", at, {"errno": 5}))
    cut(s, "before.close", "object_final", count(seen(s), "close", "object_final") + 1)
    first = s.send(EXPORT)
    if "stopped" not in first.header:
        return said(first)
    return f"{said(first)}, {said(resumed(s, first))}, {said(s.send({'op': 'pin', 'pin': TICKETS[0]}))}"


def export_secondary(s: Session) -> str:
    with_orphans(s)
    state = seen(s)
    faults(s, ("read", "object_final", count(state, "read", "object_final") + 1, {"errno": 5}),
           ("close", "object_final", count(state, "close", "object_final") + 1, {"errno": 9}))
    return said(s.send(EXPORT))


def export_alive(s: Session) -> str:
    """A failed export is no failure of the store: a batch commits after it."""
    w = World(s)
    image = Image.from_export(s.send(EXPORT))
    s.send({"op": "close"}).ok()
    s.finish()
    orphan = Image(files={**image.files}, special={**image.special})
    orphan.put_blob(BODY)
    with s.harness.session() as t:
        started(t, orphan)
        t.send({"op": "open"}).ok()
        faults(t, ("read", "object_final", orphan_read(t), {"errno": 5}))
        failed = said(t.send(EXPORT))
        w.session = t
        w.scope, w.policy = w.stage_blob(b"synthetic scope snapshot"), w.stage_blob(b"synthetic policy snapshot")
        reply = t.send({"op": "batch", "commands": [w.request(statement="after")]})
        return f"{failed}, {said(reply)}, {said(t.send(EXPORT))}"


def export_order(s: Session) -> str:
    """Depth first, siblings by the bytes of their names."""
    image = genesis_image()
    for body in (b"one", b"two", b"three", b"four"):
        image.put_blob(body)
    image.files[".fvapi-tmp-" + "a" * 32] = b"root temp"
    image.files["tmp/.fvapi-tmp-" + "b" * 32] = b"tmp temp"
    started(s, image)
    s.send({"op": "open"}).ok()
    before = seen(s)["sequence"]
    s.send(EXPORT).ok()
    events = [event for event in seen(s)["events"] if event["seq"] > before]
    names = [event["operands"]["name"] for event in events if event["kind"] == "call_before" and event["call"] == "read_file"]
    closure = {image.path({"sha256": digest, **({"kind": kind} if kind != "blob" else {})}) for kind, digest in image.closure()}
    scope = [path for path in image.files if path != "CURRENT" and path not in closure]
    wanted = [path.split("/")[-1] for path in sorted(scope, key=lambda path: [part.encode() for part in path.split("/")])]
    return "in order" if names == wanted else f"read {names}, wanted {wanted}"


def close_failed_drain(s: Session) -> str:
    """close's own drain fails: the store's descriptors stay until close.quiescent, the waiting suffix settles, close answers ok."""
    w = World(s, configuration=configure(batch_commands=1))
    for ticket, statement in zip(TICKETS, ("first", "second"), strict=True):
        s.send({"op": "enqueue", "ticket": ticket, "command": w.request(statement=statement)})
    state = seen(s)
    faults(s, ("write", "object_temp", count(state, "write", "object_temp") + 1, {"errno": 5}))
    reply = s.send({"op": "close"})
    events = [event for event in seen(s)["events"] if event["seq"] > state["sequence"]]
    quiet = [event["seq"] for event in events if event["kind"] == "phase" and event["hook"] == "close.quiescent"]
    held = [(event["role"], event["seq"]) for event in events if event["kind"] == "call_before" and event["call"] == "close"
            and event["role"] in {"root_parent", "root", "lock"}]
    order = "quiescent first" if len(quiet) == 1 and all(at > quiet[0] for _, at in held) else "torn down before quiescent"
    return f"{said(reply)}, {order}, {' '.join(role for role, _ in held)}"


def import_run(s: Session) -> str:
    """An import installs an image; the run's observer goes on."""
    s.send(configure()).ok()
    first = said(s.send({"op": "open"}))
    before = seen(s)
    genesis_image().import_into(s)
    after = seen(s)
    kept = after["sequence"] == before["sequence"] and after["counts"] == before["counts"] and after["events"] == before["events"]
    return f"{first}, {'kept' if kept else 'lost'}, {said(s.send({'op': 'open'}))}"


def import_faults(s: Session) -> str:
    s.send(configure()).ok()
    faults(s, ("read", "current", 1, {"errno": 5}))
    genesis_image().import_into(s)
    return said(s.send({"op": "open"}))


def import_cut(s: Session) -> str:
    s.send(configure()).ok()
    cut(s, "before.read", "current", 1)
    genesis_image().import_into(s)
    return said(s.send({"op": "open"}))


def lost_root(s: Session) -> dict[str, Any]:
    """An unacknowledged init whose root binding a crash loses; the observation at the cut."""
    s.send(configure()).ok()
    cut(s, "init.locked", None, 1)
    stop = s.send({"op": "init", "store_id": STORE_ID, "founder": FOUNDER})
    choice = choose(stop)
    s.send({"op": "crash", "stop_id": stop.header["stopped"]["stop_id"], "persistence": choice.persistence},
           choice.attachments).ok()
    return stop.header["observation"]


def roots(state: dict[str, Any], after: int = 0) -> set[int]:
    return {event["operands"]["inode"] for event in state["events"] if event["seq"] > after and event["kind"] == "call_before"
            and event["call"] == "stat" and event["role"] == "root"}


def init_again(s: Session) -> str:
    """The destination is absent: a fresh init binds a fresh root everywhere."""
    old = lost_root(s)
    absent = said(s.send({"op": "recover"}))
    reply = s.send({"op": "init", "store_id": STORE_ID, "founder": FOUNDER})
    if said(reply) != "ok":
        return f"{absent}, {said(reply)}"
    state = seen(s)
    fresh = roots(state, old["sequence"])
    parents = {event["operands"]["parent"] for event in state["events"] if event["seq"] > old["sequence"]
               and event["kind"] == "call_before" and event["call"] in {"create_file", "mkdir"} and event["role"] in {"lock", "records"}}
    s.send({"op": "close"}).ok()
    again = said(s.send({"op": "open"}))
    whole = Image.from_export(s.send(EXPORT)).validate()["generation"]["number"]
    return f"{absent}, ok, {'fresh root' if len(fresh) == 1 and not fresh & roots(old) and parents == fresh else 'old root'}, {again}, generation {whole}"


def import_again(s: Session) -> str:
    """An image imported where a root was lost takes no identity of the run's."""
    old = lost_root(s)
    genesis_image().import_into(s)
    reply = said(s.send({"op": "open"}))
    fresh = roots(seen(s), old["sequence"])
    return f"{reply}, {'fresh root' if fresh and not fresh & roots(old) else 'old root'}"


CASES: dict[str, tuple[Callable[[Session], str], str]] = {
    "capture/current": (early_current, "corrupt/current"),
    "capture/object": (early_object, "corrupt/length"),
    "capture/export": (early_export, "corrupt/length"),
    "errno/object-directory": (refused_open("read_file", "object_final", 21), "corrupt/node"),
    "errno/current-directory": (refused_open("read_file", "current", 21), "corrupt/current"),
    "errno/lock-held": (refused_open("lock", "lock", 11), "store_locked"),
    "errno/root-exists": (root_exists, "exists"),
    "export/stopped": (export_stopped, "stopped export, ok, whole, ok"),
    "export/failed-stopped": (export_failed_stopped, "stopped export, io/read/5, ok"),
    "export/secondary": (export_secondary, "io/read/5 then close/9"),
    "export/alive": (export_alive, "io/read/5, ok, ok"),
    "export/order": (export_order, "in order"),
    "close/failed-drain": (close_failed_drain, "ok, quiescent first, root_parent root lock"),
    "import/run": (import_run, "corrupt/node, kept, ok"),
    "import/faults": (import_faults, "io/read/5"),
    "import/cut": (import_cut, "stopped open"),
    "root/init-again": (init_again, "corrupt/node, ok, fresh root, ok, generation 0"),
    "root/import-again": (import_again, "ok, fresh root"),
}


def main(driver: Path, names: list[str]) -> int:
    failed = 0
    for name in names or CASES:
        play, want = CASES[name]
        try:
            with Harness(driver).session() as s:
                got = play(s)
        except Exception as problem:
            got = f"{type(problem).__name__}: {problem}"[:300]
        failed += got != want
        print(f"{'PASS' if got == want else 'FAIL'} {name}: {got}{'' if got == want else ' | wanted ' + want}", flush=True)
    print(f"policy-cases: cases={len(names or CASES)} failed={failed}")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main(Path(sys.argv[1]).resolve(), sys.argv[3:]))
