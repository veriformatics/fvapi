"""Path/identity cases on real nodes, setup vs store scopes, immutable reuse and teardown."""
from __future__ import annotations

import os
from copy import deepcopy
from functools import partial
from pathlib import Path

from TestsU4.diagnostic import Transfer
from TestsU4.image import Image
from TestsU4.model import summary
from TestsU4.oracle import canonical, current, envelope, error, id128
from TestsU4.transport import check, equal
from TestsU4N.binding import INIT, LINK, NOOP, RENAME, Case, Native, Trial, config, disk, materialize
from TestsU4N.observe import observe
from TestsU4N.power import reopen
from TestsU4N.reference import Book

DIRS = {"root", "records", "blobs", "tmp", "shard"}


def seed() -> Book:
    b = Book()
    b.commit([b.descriptor(88)])
    return b


def fixture(b: Book) -> Image:
    return Image(files={"CURRENT": b.selector(), "LOCK": b"", **b.selected()})


def target(b: Book, component: str) -> str:
    generation = b.image.path(b.gref)
    return {"root": "", "generation": generation, "shard": generation.rsplit("/", 1)[0],
            "blob": next(p for p in b.selected() if p.startswith("blobs/"))}.get(component, component)


def existing(s: Native, root: Path) -> None:
    start = s.count()
    s.send(INIT).err("exists")
    prefix = s.trace()[start:]
    equal([c.row for c in prefix], [16, 1, 5, 2, 9], "E-A76 entropy then exclusive mkdir only")
    equal((prefix[-2].path, prefix[-2].err), ("", 17), "EEXIST on actual root")
    check(os.path.lexists(root), "existing binding kept")
    s.fds(closed=True)


def node(t: Trial, component: str, kind: str) -> None:
    b = seed()
    root = t.root()
    materialize(root, fixture(b))
    relative = target(b, component)
    p = root/relative
    saved = root.parent/"previous"
    p.rename(saved)
    if kind == "file":
        p.write_bytes(b"wrong")
    elif kind == "directory":
        p.mkdir()
    elif kind == "fifo":
        os.mkfifo(p, 0o600)
    elif kind == "symlink":
        p.symlink_to(saved)  # Following would find a real, complete object.
    elif kind == "missing":
        pass
    else:
        raw = saved.read_bytes()
        p.write_bytes({"longer": raw+b"\x00"*70000, "shorter": raw[:-1],
                       "altered": bytes([raw[0]^1])+raw[1:]}[kind])
    if t.plant == "restore_blob":
        p.write_bytes(saved.read_bytes())
    stage = ("current" if component == "CURRENT" else "length" if kind in {"longer", "shorter"}
             else "digest" if kind == "altered" else "node")
    before = disk(root)
    with t.session(root) as s:
        s.send(config()).ok()
        existing(s, root)
        reply = s.send(dict(op="open"))
        equal(reply.header["decision"], "error", "damaged selected path must refuse")
        reply.err("corrupt", stage=stage)
        s.fds(closed=True)
        calls, _, phases = observe(s)
        check(not any(name == "open.adopted" for name, _ in phases), "no adoption of damaged image")
        if kind in ("longer", "shorter", "altered"):
            reads = [c for c in calls if c.row == 6 and c.path == relative]
            equal([sum(c.rc for c in reads), reads[-1].rc], [p.stat().st_size, 0], "E-A65 drain to EOF on mismatch")
        if kind in ("fifo", "directory", "symlink", "file"):
            check(not any(c.row == 6 and c.path == relative for c in calls), "node check before data")
        equal(disk(root), before, "refusal leaves damaged directory intact")
    if p.is_dir() and not p.is_symlink():
        p.rmdir()
    else:
        p.unlink(missing_ok=True)
    saved.rename(p)
    reopen(t, root, b, RENAME, deep=True)


def lifecycle(t: Trial) -> None:
    root = t.root()
    root.mkdir(); (root/"foreign").write_bytes(b"not a store")
    with t.session(root) as s:
        s.send(config()).ok(); existing(s, root)
        s.send(dict(op="open")).err("corrupt", stage="node")
        s.fds(closed=True)
        observe(s)
        equal((root/"foreign").read_bytes(), b"not a store", "foreign directory unchanged")
    with t.session(root) as s:
        s.send(config(instances=[])).ok(); s.send(INIT).err("entropy_unavailable")
        check(all(c.row == 16 for c in s.trace()), "exhausted instance tape precedes mkdir")
    path = t.root()
    with t.session(path) as s:
        b = Book()
        s.send(config()).ok(); s.send(INIT).ok()
        before = s.count()
        s.send(INIT).err("exists")
        equal(s.count(), before, "known destination no allocator or filesystem")
        cmd = b.descriptor(7)
        b.stage_in(s)
        equal(s.send(dict(op="batch", commands=[cmd])).ok(), b.commit([cmd]))
        s.send(dict(op="close")).ok(); observe(s)
        b.proves(disk(path))


def unsupported(t: Trial) -> None:
    root = t.root(); b = seed()
    image = fixture(b)
    data = canonical(envelope("generation", b.g, version=2))
    ref = dict(image.put_blob(data), kind="generation")
    image.files[image.path(ref)] = data
    image.files["CURRENT"] = canonical(current(ref, 1))
    materialize(root, image)
    before = disk(root)
    with t.session(root) as s:
        s.send(config()).ok()
        s.send(dict(op="open")).err("unsupported", declaration={"class": "version", "value": 2})
        s.fds(closed=True); observe(s)
    equal(disk(root), before, "no orphan fallback")


def mismatch(t: Trial) -> None:
    injection = ""
    for fault in (False, True):
        root = t.root(); b = seed()
        image = fixture(b)
        p = target(b, "blob")
        image.files[p] += bytes(131090)
        materialize(root, image)
        with t.session(root, injection if fault else "") as s:
            s.send(config()).ok()
            reply = s.send(dict(op="open"))
            calls, _, _ = observe(s)
            reads = [c for c in calls if c.row == 6 and c.path == p]
            if not fault:
                reply.err("corrupt", stage="length")
                check(len(reads) >= 4 and all(c.asked <= 65536 for c in reads), "mismatch uses bounded discard")
                injection = f"{reads[1].step}:e:5:1"
            else:
                reply.err("io", operation="read", cause="errno", errno=5)
                equal((reads[0].rc, reads[1].err), (65536, 5), "late error before EOF outranks known mismatch")


def reuse(t: Trial, profile: str, fault: str) -> None:
    b = Book()
    root = t.root()
    cmd = b.descriptor(55, size=131075)
    candidate = deepcopy(b)
    expected = candidate.commit([cmd])
    relative = target(candidate, "blob")
    data = candidate.selected()[relative]
    initial = fixture(b)
    initial.files[relative] = {"equal": data, "altered": b"!"+data[1:], "short": data[:-1]}[fault]
    materialize(root, initial)
    path = root/relative; inode = path.stat().st_ino
    with t.session(root) as s:
        s.send(config(profile)).ok(); s.send(dict(op="open")).ok(); b.stage_in(s)
        start = s.count()
        got = s.send(dict(op="batch", commands=[cmd])).ok()
        if fault == "equal":
            equal(got, expected, "equal orphan becomes authoritative")
        else:
            equal(got, dict(snapshot=summary(b.state), effects=[], results=[dict(error=error("stopped", status="known_not_committed"))]),
                  "different orphan poisons without replacement")
            s.send(dict(op="batch", commands=[NOOP])).err("busy", resource="poisoned")
        s.send(dict(op="close")).ok()
        calls, _, _ = observe(s)
        batch = calls[start:]
        attempts = [c for c in batch if c.target == relative]
        equal([c.err for c in attempts], [17], "native no-hint EEXIST publication")
        job = [c for c in batch if c.path == relative]
        reads = [c for c in job if c.row == 6]
        equal(len([c for c in job if c.row == 4]), 1, "one reused description")
        equal((sum(c.rc for c in reads), reads[-1].rc), (len(initial.files[relative]), 0), "E-A64 full comparison")
        check(all(c.asked <= 65536 for c in reads), "reuse read cap")
        if fault == "equal":
            equal([c.row for c in job[-2:]], [8, 9], "reuse same-description sync then close")
            equal(job[-2].fd, job[0].rc, "same file barrier")
            removed = [c for c in batch if c.row == 12 and c.path == attempts[0].path]
            equal(len(removed), 1, "both profiles unlink owned temp once")
            publish = next(c.step for c in batch if c.target == candidate.image.path(candidate.gref))
            check(any(c.row == 14 and c.path == relative.rsplit("/", 1)[0] and job[-1].step < c.step < publish for c in batch),
                  "equal reuse still requires directory barrier")
        equal((path.stat().st_ino, path.read_bytes()), (inode, initial.files[relative]), "never replace an existing object")
    reopen(t, root, candidate if fault == "equal" else b, profile, deep=True)


def import_fixture(t: Trial, *, large: bool = False) -> None:
    root = t.root()
    b = Book()
    image = fixture(b)
    loose = "tmp/.fvapi-tmp-"+id128(45)
    source = b"synthetic orphan\x00\xff" + bytes(17<<20 if large else 17)
    image.files[loose] = source
    image.files[".fvapi-tmp-"+id128(44)] = b""
    image.special["tmp/.fvapi-tmp-"+id128(46)] = {"kind": "symlink", "target": "../CURRENT"}
    image.acknowledgments = [dict(ticket=id128(98), generation=0)]
    with t.session(root) as s:
        cfg = config()
        cfg["observation_limits"]["bytes"] = 524288
        s.send(cfg).ok(); s.send(dict(op="open")).err("corrupt", stage="node")
        pre = s.send(dict(op="observe")).ok()
        image.import_into(s)
        equal(s.send(dict(op="observe")).ok(), pre, "E-A74 import preserves ledger and spends no attempt")
        equal(s.send(dict(op="open")).ok(), summary(b.state))
        selected = Image.from_export(s.send(dict(op="export")))
        b.proves(selected)
        equal(selected.files, fixture(b).files, "default export omits loose files")
        request = dict(op="export", paged=True, include_unselected=True)
        begin = s.count()
        transfer = Transfer.from_reply(s.send(request), s)
        frozen = s.count()
        equal(s.send(request).ok(), transfer.start, "retry descriptor")
        s.send(dict(op="batch", commands=[NOOP])).err("busy", resource="diagnostic_active")
        transfer.collect()
        if t.plant == "truncated_part":
            key = max(transfer.parts, key=lambda i: len(transfer.parts[i]))
            transfer.parts[key] = transfer.parts[key][:-1]
        got = transfer.image(); transfer.release()
        equal(s.count(), frozen, "E-A79 page, retry and release never re-read a store source")
        expected = disk(root); expected.acknowledgments = image.acknowledgments
        equal(got, expected, "complete imported namespace, aliases, bytes and history")
        equal(got.files[loose], source, "uncapped spool backing")
        s.send(dict(op="close")).ok()
        calls, obs, _ = observe(s)
        equal(obs["events"][:pre["sequence"]], pre["events"], "dense run-wide prefix across import")
        reads = [c.path for c in calls[begin:frozen] if c.row == 4]
        equal(reads, sorted(["LOCK", loose, ".fvapi-tmp-"+id128(44)], key=lambda p: p.split("/")),
              "DFS, cached selection skipped; imported LOCK not own-created")


def failed_export(t: Trial) -> None:
    plan = ""
    for injected in (False, True):
        path = t.root()
        b = Book(); image = fixture(b)
        loose = "tmp/.fvapi-tmp-"+id128(7)
        image.files[loose] = b"private fixture only"
        materialize(path, image)
        with t.session(path, plan) as s:
            s.send(config()).ok(); s.send(dict(op="open")).ok()
            held = s.fds()
            cmd = b.descriptor(701); b.stage_in(s)
            ticket = id128(1)
            equal(s.send(dict(op="enqueue", ticket=ticket, command=cmd)).header["decision"], "pending")
            request = dict(op="export", include_unselected=True)
            first = s.send(request)
            if not injected:
                equal(Image.from_export(first), disk(path), "healthy export")
                target_call = next(c for c in s.trace() if c.row == 6 and c.path == loose)
                plan = f"{target_call.step}:e:5:1,{target_call.step+1}:e:9:1,{target_call.step+2}:e:28:1"
            else:
                first.err("io", operation="read", cause="errno", errno=5, secondary=dict(operation="close", errno=9))
                equal(s.fds(), held, "export failure releases only its own fds")
                equal(Image.from_export(s.send(request)), disk(path), "retry after failed export")
            answer = b.commit([cmd])["results"][0]
            equal(s.send(dict(op="drain")).ok(), dict(settled=[dict(ticket=ticket, result=answer)], snapshot=summary(b.state)),
                  "export failure leaves queue, root, and staged sources usable")
            s.send(dict(op="close")).ok(); observe(s); b.proves(disk(path))


def close_drain(t: Trial) -> None:
    replace = sync = 0
    plan = ""
    for mode in ("pilot", "write", "replace", "sync"):
        root = t.root()
        with t.session(root, plan) as s:
            b = Book()
            s.send(config(batch_commands=2)).ok(); s.send(INIT).ok()
            good = b.descriptor(201); extra = b.descriptor(202); bad = dict(good, caller_id="other")
            b.stage_in(s)
            s.send(dict(op="pin", pin=id128(20))).ok()
            for i, c in enumerate((good, bad, extra)):
                equal(s.send(dict(op="enqueue", ticket=id128(1+i), command=c)).header["decision"], "pending")
            first = s.count()
            s.send(dict(op="close")).ok(); s.fds(closed=True)
            s.send(dict(op="close")).err("closed")
            calls, obs, phases = observe(s)
            cut = [n for p, n in phases if p == "close.quiescent"]
            equal(len(cut), 1, "one quiescence event")
            equal([c.path for c in calls[cut[0]:]], ["records", "blobs", "tmp", "$parent", "", "LOCK"],
                  "E-A73 stable cleanup after job cleanup")
            if mode == "pilot":
                write = next(c.step for c in calls[first:] if c.row == 7)
                replace = next(c.step for c in calls[first:] if c.row == 13)
                sync = next(c.step for c in calls[replace:] if c.row == 14 and not c.path)
                plan = f"{write}:e:5:1"
                b.commit([good]); b.commit([extra])
            else:
                equal([e for e in obs["events"] if e.get("status") == "ok"], [], "no success acknowledgment")
                equal(sum(p == "batch.staged" for p, _ in phases), 1, "suffix never evaluated after failure")
                equal(sum(c.fault == "e" for c in calls), 1, "close fault reached")
                if mode == "write":
                    plan = f"{replace}:e:5:1"
                elif mode == "replace":
                    plan = f"{sync}:e:5:1"
                else:
                    b.commit([good])
        reopen(t, root, b, RENAME, deep=True)


def cases() -> list[Case]:
    out = []
    for part in [*sorted(DIRS), "LOCK", "CURRENT", "generation", "blob"]:
        kinds = ["symlink", "fifo", "file" if part in DIRS else "directory"]
        if part != "root":
            kinds.append("missing")
        if part in {"CURRENT", "generation", "blob"}:
            kinds.extend(("shorter", "longer", "altered"))
        for kind in kinds:
            out.append(Case(f"files/{part}/{kind}", "P04,S04,E-A65,E-A68,E-A76", "wrong-kind or damaged path accepted, hung or repaired",
                            partial(node, component=part, kind=kind)))
    for profile in (RENAME, LINK):
        for fault in ("equal", "short", "altered"):
            out.append(Case(f"files/reuse/{profile}/{fault}", "E-A64,E-A65,K05", "overwrite, prefix equality or omitted reuse barrier",
                            partial(reuse, profile=profile, fault=fault)))
    out.extend([
        Case("files/foreign", "E-A76,K09", "speculative existence probe or repeated init", lifecycle),
        Case("files/unsupported", "P04c,K11", "unsupported generation silently adopted", unsupported),
        Case("files/late-mismatch", "E-A65", "known length mismatch masks late IO", mismatch),
        Case("files/close-drain", "E-A73", "suffix publication or lock-first cleanup", close_drain),
        Case("fixture/import", "E-A67,E-A72,E-A74", "reset run, lost source or followed link", import_fixture),
        Case("fixture/large", "E-A78,E-A79", "aggregate export cap or live reread", partial(import_fixture, large=True)),
        Case("fixture/cleanup", "E-A72,S09,S17", "export masks first failure, leaks or poisons", failed_export),
    ])
    return out
