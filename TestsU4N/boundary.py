"""Admission and response boundaries independent of both the actor and the hook stream."""
from __future__ import annotations

import select
import time
from concurrent.futures import ThreadPoolExecutor
from functools import partial
from pathlib import Path

from TestsU4.diagnostic import Transfer
from TestsU4.model import summary
from TestsU4.oracle import canonical, id128
from TestsU4.transport import check, equal, frame
from TestsU4N.binding import INIT, RENAME, Case, Trial, config, disk, materialize
from TestsU4N.faults import exercise, settlement, start
from TestsU4N.observe import observe, validate
from TestsU4N.reference import Book


def barrier(t: Trial, op: str) -> None:
    # Stop inside (not after) the final required call. No external assumption
    # that a process delay lasts longer than an unlucky test scheduling delay.
    pilot = exercise(t, op, RENAME, False)
    end = next(c for c in reversed(pilot) if c.row == (9 if op == "close" else 14))
    equal(end.path, {"init": "$parent", "close": "LOCK"}.get(op, ""), "terminal description")
    b = Book()
    root = t.root()
    if op != "init":
        materialize(root, b.image)
    with t.session(root, f"{end.step}:p:0:1") as s:
        commands, request = start(s, op, RENAME, b)
        with ThreadPoolExecutor(max_workers=1) as pool:
            reply = pool.submit(s.send, request)
            deadline = time.monotonic() + t.timeout
            pid = s.process.pid
            gate = s.stem.with_suffix(".wait")
            try:
                while not gate.exists():
                    check(not reply.done() and time.monotonic() < deadline, "terminal call not reached")
                    time.sleep(.002)
                equal(s.count(), end.step-1, "stopped immediately before required syscall")
                if op == "close":
                    lock_fd = next(c.rc for c in s.trace() if c.row == 4 and c.path == "LOCK")
                    equal((Path(f"/proc/{pid}/fd")/str(lock_fd)).readlink(), root/"LOCK", "LOCK retained")
                else:
                    s.fds()
                assert s.process.stdout
                check(not reply.done() and not s.buffer and not select.select([s.process.stdout], [], [], 0)[0],
                      "no reply or frame prefix before required barrier")
            finally:
                gate.unlink(missing_ok=True)
            got = reply.result(timeout=t.timeout)
        if commands:
            settlement(s, op, got.ok(), b.commit(commands), Book(), None)
        else:
            equal(got.ok(), {} if op == "close" else summary(b.state))
        if op != "close":
            s.send(dict(op="close")).ok()
        calls, _, _ = observe(s)
        equal(calls[end.step-1].fault, "p", "the target really stopped")
        b.proves(disk(root))


def ceiling(t: Trial) -> None:
    # R11 publishes a lower bound of 420,393 B per possible row outcome,
    # including replay, regardless of the much smaller H actually reached.
    b = Book()
    cmd = b.request("queued once", idempotency_key="one")
    with t.session(t.root()) as s:
        s.send(config(queue_retained_bytes=1<<31, batch_retained_bytes=1<<31)).ok()
        s.send(INIT).ok(); b.stage_in(s)
        before = s.count()
        s.send(dict(op="batch", commands=[cmd]*40)).err("busy", resource="driver_reply")
        equal(s.count(), before, "E-A66 over frame before any physical demand")
        actual = s.send(dict(op="batch", commands=[cmd]*39)).ok()
        equal(actual, b.commit([cmd]*39), "under frame: first candidate still unused")
        s.send(dict(op="close")).ok(); observe(s)
        b.proves(disk(s.root))


def threshold(t: Trial) -> None:
    # The tables require a fixed schema-derived ceiling, not a particular
    # minimal one. Locate it on fresh roots and demand the same boundary with
    # entropy success and terminal failure. H comes only from the serial oracle.
    def sample(limit: int, failed: bool) -> bool:
        b = Book(ids=[{"error": "entropy_unavailable"}] if failed else None)
        q = b.request("sized")
        root = t.root()
        with t.session(root) as s:
            cfg = config(reply_bytes=limit)
            if failed:
                cfg["entropy"]["ids"] = [{"error": "entropy_unavailable"}]
            s.send(cfg).ok(); s.send(INIT).ok(); b.stage_in(s)
            pre = s.count()
            got = s.send(dict(op="batch", commands=[q]))
            ok = got.header["decision"] == "ok"
            if ok:
                equal(got.ok(), b.commit([q]), "exact successful or failed reservation outcome")
            else:
                got.err("busy", resource="driver_reply")
                equal(s.count(), pre, "no allocation or writer demand before admission")
            s.send(dict(op="close")).ok(); b.proves(disk(root))
        return ok
    b = Book()
    predicted = b.commit([b.request("sized")])
    actual = len(canonical(dict(op="batch", decision="ok", blobs=[], result=predicted)))
    lo, hi = actual, 1<<24
    while lo < hi:
        mid = (lo+hi)//2
        if sample(mid, False):
            hi = mid
        else:
            lo = mid+1
    t.probes.append(dict(normal=actual, boundary=lo))
    check(lo > actual, "H < U control")
    for failed in (False, True):
        equal([sample(n, failed) for n in (lo-1, lo, lo+1)], [False, True, True], "E-A66 fixed U−1/U/U+1")


def paged(t: Trial) -> None:
    path = t.root()
    with t.session(path) as s:
        b = Book(); s.send(config()).ok()
        s.send(dict(op="open")).err("corrupt", stage="node")
        transfer = Transfer.from_reply(s.send(dict(op="observe", paged=True)), s)
        transfer.collect(); before, _, _ = transfer.observation(); transfer.release()
        equal(transfer.ident, id128(1))
        b.image.import_into(s)
        equal(s.send(dict(op="open")).ok(), summary(b.state))
        s.send(dict(op="close")).ok()
        tr = Transfer.from_reply(s.send(dict(op="observe", paged=True)), s)
        equal(tr.ident, id128(2), "E-A74 transfer id after import")
        tr.collect(); reply, _, _ = tr.observation(); tr.release()
        equal(reply.ok()["events"][:before.ok()["sequence"]], before.ok()["events"], "prior events remain")
        equal(reply.ok(), s.send(dict(op="observe")).ok(), "E-A67c native paged and inline agree")
        validate(s.trace(), reply.ok())


def invalid(t: Trial) -> None:
    b = Book()
    for defect in ("duplicate", "missing-parent", "late-invalid"):
        root = t.root()
        with t.session(root) as s:
            s.send(config()).ok()
            nodes, bodies = b.image.nodes()
            if defect == "duplicate":
                nodes.append(nodes[-1])
            elif defect == "missing-parent":
                nodes = [n for n in nodes if n["path"] != "records"]
            else:
                nodes[-1]["unknown"] = True
            s.misuse(frame(dict(op="import", nodes=nodes, acknowledgments=[]), bodies))
            s.finish(assert_rc=False)
            check(not root.exists(), "complete import validation before fixture construction")


def cases() -> list[Case]:
    return [Case(f"order/held-{op}", "S09,S14,K06,K08", "response before required syscall returned",
                 partial(barrier, op=op)) for op in ("init", "open", "batch", "drain", "close")] + [
        Case("order/batch-frame", "R11,E-A66", "batch sized at H rather than all-outcome ceiling", ceiling),
        Case("order/batch-boundary", "R11,E-A41b,E-A66", "threshold depends on later entropy", threshold),
        Case("fixture/paged-ledger", "E-A67c,E-A74", "transfer or event identity reset across import", paged),
        Case("fixture/invalid", "V08a,E-A67", "partial fixture written before import validation", invalid),
    ]
