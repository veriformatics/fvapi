"""S matrix. Locate an insertion by actual successful calls, never derive its verdict from them."""
from __future__ import annotations

import errno
from copy import deepcopy
from functools import partial

from TestsU4.model import summary
from TestsU4.oracle import error, id128
from TestsU4.transport import Failure, check, equal
from TestsU4N.binding import (
    INIT, LINK, NOOP, RENAME, Call, Case, J, Native, Trial, config, disk, materialize,
)
from TestsU4N.observe import observe
from TestsU4N.power import Root, Windows, reopen
from TestsU4N.reference import Book

# S row numbers; S00/01/04 include E-A68's acquisition-specific errnos.
STRUCTURAL = (errno.ENOENT, errno.ENOTDIR, errno.ELOOP, errno.EISDIR, errno.EXDEV)
UNSUPPORTED = (errno.ENOSYS, errno.EINVAL, errno.EOPNOTSUPP)
RETRY = {0, 1, 3, 4, 5, 6, 7, 8, 14, 15, 16}
NAMED = {0: STRUCTURAL, 1: STRUCTURAL, 2: (errno.EEXIST,), 3: (errno.EEXIST,), 4: STRUCTURAL,
         10: (errno.EEXIST, errno.EXDEV, *UNSUPPORTED), 11: (errno.EEXIST, errno.EXDEV, *UNSUPPORTED),
         15: (errno.EAGAIN,)}
MUTATE = (1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16)
SITES = {"init": (0, 1, 2, 3, 5, 7, 8, 9, 10, 11, 12, 14, 15, 16),
         "open": (0, 1, 4, 5, 6, 9, 14, 15, 16), "batch": MUTATE, "drain": MUTATE, "close": (9,)}
TICKETS = [id128(i) for i in range(310, 313)]
PIN = id128(702)


def policy(c: Call, action: str, profile: str) -> J | None:
    """None = recover; E-A68 is scoped by operation, not a global errno map."""
    if action in {"ok", "short", "reset", "eintr64", "delay"}:
        return None
    if action in {"zero", "stat-long", "stat-short", "stat-huge"}:
        if c.row == 6 and c.rc == 0:
            return None
        if c.row in {5, 6}:
            return error("corrupt", stage="current" if c.path == "CURRENT" else "length")
        return error("entropy_unavailable") if c.row == 16 else error("io", operation=c.tag, cause="noProgress")
    if action == "device":
        return error("corrupt", stage="current" if c.path == "CURRENT" else "node")
    if c.row == 16:
        return error("entropy_unavailable")
    if action == "eintr65":
        return error("io", operation=c.tag, cause="retryExhausted")
    code = errno.EIO if action in {"secondary", "ambiguous"} else getattr(errno, action)
    if code == errno.EAGAIN and c.row == 15:
        return error("store_locked")
    if code == errno.EEXIST:
        if c.row == 2:
            if c.path == "":
                return error("exists")
            # The interposition leaves a missing shard missing. Permitted EEXIST
            # requires an actual open, whose ENOENT must then decide.
            return None if c.err == code else error("corrupt", stage="node")
        if c.row == 3 and c.path != "LOCK":
            return None
        if c.row in (10, 11) and c.target != "CURRENT":
            return None if c.err == code else error("corrupt", stage="node")
    if c.row in {0, 1, 4} and code in STRUCTURAL:
        return error("corrupt", stage="current" if c.path == "CURRENT" else "node")
    if c.row in {10, 11} and code in UNSUPPORTED:
        return error("unsupported_filesystem", profile=profile)
    e = error("io", operation=c.tag, cause="errno", errno=code)
    if action == "secondary":
        e.update(secondary={"operation": "close", "errno": errno.EBADF})
    return e


def injection(c: Call, action: str) -> str:
    k = c.step
    plan = {"short": "s:1:1", "zero": "z:0:1", "delay": "d:2500:1", "ambiguous": "k:5:1",
            "eintr64": "e:4:64", "eintr65": "e:4:65", "device": "v:0:1", "stat-long": "u:1:1", "stat-short": "u:-1:1",
            "stat-huge": "h:0:1",
            "reset": f"e:4:64,{k+64}:s:1:1,{k+65}:e:4:64",
            "secondary": f"e:5:1,{k+1}:e:9:1,{k+2}:e:28:1"}
    return f"{k}:" + (plan[action] if action in plan else f"e:{getattr(errno, action)}:1")


def exercised(c: Call, action: str, calls: list[Call]) -> None:
    hit = [x for x in calls if x.fault != "-"]
    equal(len(hit), {"eintr64": 64, "eintr65": 65, "reset": 129, "secondary": 3}.get(action, 1),
          "positive fault hit count")
    equal((hit[0].step, hit[0].row, hit[0].path), (c.step, c.row, c.path), "positive physical target control")
    if action in ("eintr64", "eintr65", "reset"):
        for x in hit:
            equal((x.row, x.path), (c.row, c.path), "retry same operation and object")
            if x.fault == "e":
                equal(x.err, errno.EINTR, "interrupted attempt")
        if action != "eintr65":
            equal(calls[hit[-1].step].row, c.row, "same operation after 64 EINTR")
            if action == "reset":
                equal(hit[64].rc, 1, "real progress between retry budgets")
    if action == "secondary":
        equal([(x.row, x.err) for x in hit[1:]], [(9, errno.EBADF), (9, errno.ENOSPC)], "two cleanup failures")
    if action == "EEXIST" and c.row == 2 and c.path not in {"", "records", "blobs", "tmp"}:
        equal((calls[c.step].row, calls[c.step].path), (1, c.path), "verify existing child by open")
    if action == "EEXIST" and c.row in (10, 11) and c.target != "CURRENT":
        equal((calls[c.step].row, calls[c.step].path), (4, c.target), "check existing immutable target")
    if action == "EEXIST" and c.row == 3 and c.path != "LOCK":
        equal(calls[c.step].row, 16, "EEXIST temp consumes next candidate")
        check(calls[c.step+1].path != c.path, "resampled name differs")


def poisoned(s: Native, old: Book) -> None:
    before = s.count()
    s.send(dict(op="batch", commands=[NOOP])).err("busy", resource="poisoned")
    s.send(dict(op="enqueue", ticket=id128(998), command=NOOP)).err("busy", resource="poisoned")
    s.send(dict(op="pin", pin=id128(999))).err("unavailable")
    page = s.send(dict(op="read", pin=PIN, collection="requests", caller="founder", filter={})).ok()
    equal(page["snapshot"], summary(old.state), "old pin survives poison")
    equal(page["items"], old.audits, "no leaked candidate")
    s.send(dict(op="release", pin=PIN)).ok()
    equal(s.count(), before, "no publication or IO from poisoned admissions")
    s.fds()


def start(s: Native, op: str, profile: str, book: Book) -> tuple[list[J], J]:
    s.send(config(profile)).ok()
    if op in ("init", "open"):
        return [], INIT if op == "init" else dict(op=op)
    equal(s.send(dict(op="open")).ok(), summary(book.state), "matrix adopted base")
    s.fds()
    if op == "close":
        return [], dict(op=op)
    s.send(dict(op="pin", pin=PIN)).ok()
    good = book.descriptor(44)
    commands = [good, dict(good, caller_id="foreign"), NOOP]
    book.stage_in(s)
    if op == "drain":
        for ticket, cmd in zip(TICKETS, commands, strict=True):
            equal(s.send(dict(op="enqueue", command=cmd, ticket=ticket)).header,
                  dict(op="enqueue", decision="pending", ticket=ticket, blobs=[]), "accepted prefix")
        return commands, dict(op="drain")
    return commands, dict(op="batch", commands=commands)


def settlement(s: Native, op: str, result: J, wanted: J, old: Book, status: str | None) -> None:
    if status:
        wanted = dict(results=[v if "error" in v else {"error": error("stopped", status=status)}
                               for v in wanted["results"]], effects=[], snapshot=summary(old.state))
    if op == "batch":
        equal(result, wanted, "batch serial and failure results")
    else:
        rows = [dict(ticket=t, result=r) for t, r in zip(TICKETS, wanted["results"], strict=True)]
        equal(result, dict(settled=rows, snapshot=wanted["snapshot"]), "E-A11 exact FIFO settlement")
        for row in rows:
            equal(s.send(dict(op="completion", ticket=row["ticket"])).ok(), row, "retained completion")
            s.send({"op": "release-completion", "ticket": row["ticket"]}).ok()
    if status:
        poisoned(s, old)


def exercise(t: Trial, op: str, profile: str, reuse: bool,
             target: Call | None = None, action: str = "ok") -> list[Call]:
    root = t.root()
    book = Book()
    old = deepcopy(book)
    initial = None
    if op != "init":
        materialize(root, old.image)
        if reuse:
            book.descriptor(44)
            candidate = deepcopy(book)
            candidate.commit([candidate.descriptor(44)])
            for name, value in candidate.selected().items():
                p = root/name
                p.parent.mkdir(mode=0o700, exist_ok=True)
                p.write_bytes(value); p.chmod(0o600)
        initial = disk(root)
    problem = policy(target, action, profile) if target else None
    plan = injection(target, action) if target else ""
    t.probes.append(dict(op=op, target=target.step if target else None, action=action, profile=profile, reuse=reuse))
    with t.session(root, plan) as s:
        commands, request = start(s, op, profile, book)
        begin = s.count()
        reply = s.send(request)
        end = s.count()
        events = s.trace()
        scope = events[begin:end]
        if target:
            exercised(target, action, events)
        if commands:
            wanted = book.commit(commands)
            status = None
            if problem:
                status = "indeterminate" if any(c.row == 13 for c in scope) else "known_not_committed"
            settlement(s, op, reply.ok(), wanted, old, status)
        elif problem:
            equal(reply.header, dict(op=op, decision="error", error=problem, blobs=[]), "S17 primary and secondary")
        else:
            equal(reply.ok(), {} if op == "close" else summary(book.state), "successful required calls")
        if commands or (op != "close" and not problem):
            s.fds(); s.send(dict(op="close")).ok()
        s.fds(closed=True)
        n = s.count()
        if op == "close" or commands or not problem:
            s.send(dict(op="close")).err("closed")
            equal(s.count(), n, "postclose never retries")
        calls, obs, phases = observe(s, plant=t.plant)
        if problem and commands:
            equal([h for h, _ in phases if h in ("completion.released", "snapshot.installed")], [],
                  "no success or install on failed publication")
            check(not any(e.get("status") == "ok" for e in obs["events"]), "no successful diagnostics on poison")
            assert target
            check(not any(c.row in {10, 11, 13} for c in calls[target.step:]), "stop at publication failure")
        if action == "ok" and commands:
            equal([p for p, _ in phases].count("completion.released"), 2, "two successes, not the validation error")
        if op == "close":
            equal([c.path for c in scope], ["records", "blobs", "tmp", "$parent", "", "LOCK"], "quiescent close order")
        if problem and op == "open":
            check(not any(h == "open.adopted" for h, _ in phases), "failed open never adopted")
        if not problem and op == "open":
            compare_startup(scope, phases, book)
    # Compare the actual directory with what the successful calls alone can produce.
    w = Windows(initial, [Root.of(old), Root.of(book)])
    for c in calls:
        w.step(c)
    w.matches(root)
    if not problem and (commands or op == "init"):
        w.selected(book.selector())
    installed = any(c.row == 13 and (c.ok or c.fault == "k") for c in scope)
    if op == "init" and not (root/"CURRENT").is_file():
        before = disk(root)
        with t.session(root, record=False) as s:
            s.send(config(profile)).ok()
            e = s.send(dict(op="open"))
            check(e.header.get("error", {}).get("tag") == "corrupt", "incomplete init refuses")
            s.fds(closed=True)
        equal(disk(root), before, "no implicit repair")
    else:
        reopen(t, root, book if installed else old, profile)
    return scope


def compare_startup(calls: list[Call], phases: list[tuple[str, int]], book: Book) -> None:
    opened = [c.path for c in calls if c.row == 4 and c.ok]
    equal(opened[:2], ["LOCK", "CURRENT"], "lock before control")
    selected = book.selected()
    equal(sorted(opened[2:]), sorted(selected), "P04 exactly one visit per operational object")
    for path in ["CURRENT", *selected]:
        got = [c for c in calls if c.row == 6 and c.ok and c.path == path]
        equal(sum(c.rc for c in got), len(book.image.files[path]), "every selected byte")
        equal([c.rc for c in got if c.rc == 0], [0], "one real EOF")
    validated = next(step for name, step in phases if name == "open.validated")
    adopted = next(step for name, step in phases if name == "open.adopted")
    check(max(c.step for c in calls if c.row == 6) <= validated, "all reads before validation")
    check(any(c.row == 14 and c.path == "" and c.ok and validated < c.step <= adopted for c in calls),
          "K08 adoption sync between validation and install")


def matrix(t: Trial, op: str, row: int, action: str) -> None:
    profile = LINK if row in (11, 12) else RENAME
    reuse = row in (4, 6) and op in ("batch", "drain")
    pilot = exercise(t, op, profile, reuse)
    sites = [c for c in pilot if c.row == row]
    if action in ("reset", "short"):
        sites = [c for c in sites if c.rc > 1]
    check(sites, f"positive target {op}/S{row:02}")
    positions = list(range(len(sites))) if t.exhaustive else sorted({0, len(sites)//2, len(sites)-1})
    failures = []
    for i in positions:
        c = sites[i]
        try:
            exercise(t, op, profile, reuse, c, action)
        except Failure as e:
            failures.append(f"#{c.step}/{c.path}: {e}")
    check(not failures, " | ".join(failures))


def special(t: Trial, op: str, row: int, path: str, action: str) -> None:
    pilot = exercise(t, op, RENAME, False)
    chosen = [c for c in pilot if c.row == row and c.path == path]
    check(chosen, "positive named target")
    exercise(t, op, RENAME, False, chosen[0], action)


def cases() -> list[Case]:
    out = []
    for op, rows in SITES.items():
        for row in rows:
            actions = [errno.errorcode[n] for n in (*NAMED.get(row, ()), errno.EIO, errno.ENOSPC, errno.EACCES)]
            actions += ["eintr64", "eintr65"] if row in RETRY else ["EINTR"]
            if row in (6, 7, 16):
                actions += ["short", "zero", "reset"]
            for action in actions:
                out.append(Case(f"fault/{op}/S{row:02}/{action}", f"S{row:02},S17,E-A68",
                         "wrong retry, verdict, observation, release or reopen at first/middle/last",
                         partial(matrix, op=op, row=row, action=action)))
    for name, op, row, path, action in (
        ("secondary", "open", 6, "CURRENT", "secondary"), ("device", "open", 5, "LOCK", "device"),
        ("huge", "open", 5, "CURRENT", "stat-huge"),
        ("long", "open", 5, "CURRENT", "stat-long"), ("short", "open", 5, "CURRENT", "stat-short"),
        ("delay", "open", 6, "CURRENT", "delay"), ("close-secondary", "close", 9, "records", "secondary"),
    ):
        out.append(Case("fault/target/"+name, "S05,S06,S09,S17,E-A65", "wrong guard, capture or cleanup precedence",
                        partial(special, op=op, row=row, path=path, action=action)))
    out.append(Case("fault/replace-after-effect", "S13,K11", "rename returning errno after effect treated as rollback",
                    partial(matrix, op="drain", row=13, action="ambiguous")))
    return out
