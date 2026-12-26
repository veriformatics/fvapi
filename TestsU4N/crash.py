"""Crash-v1 call cuts and independent power images. SIGKILL is process-only."""
from __future__ import annotations

import random
import shutil
import signal
from copy import deepcopy
from functools import partial
from pathlib import Path

from TestsU4.model import summary
from TestsU4.oracle import id128
from TestsU4.transport import DriverCrash, check, equal
from TestsU4N.binding import INIT, LINK, NOOP, RENAME, SEED, Call, Case, J, Native, Trial, config, disk, tape
from TestsU4N.faults import compare_startup
from TestsU4N.observe import observe
from TestsU4N.power import Root, Windows, reopen, terminals
from TestsU4N.reference import Book


def writes(t: Trial, profile: str) -> tuple[list[Book], list[Call], list[Call]]:
    path = t.root()
    b = Book()
    versions = [deepcopy(b)]
    with t.session(path) as s:
        s.send(config(profile)).ok()
        equal(s.send(INIT).ok(), b.summaries[0])
        first = [b.descriptor(1), NOOP]
        b.stage_in(s)
        equal(s.send(dict(op="batch", commands=first)).ok(), b.commit(first), "K06 immediate response")
        versions.append(deepcopy(b))
        tickets = [id128(1201), id128(1202)]
        commands = [b.descriptor(i) for i in (2, 3)]
        b.stage_in(s)
        for ticket, c in zip(tickets, commands, strict=True):
            equal(s.send(dict(op="enqueue", command=c, ticket=ticket)).header["decision"], "pending")
        result = b.commit(commands)
        got = s.send(dict(op="drain")).ok()
        equal(got, dict(settled=[dict(ticket=k, result=v) for k, v in zip(tickets, result["results"], strict=True)],
                        snapshot=summary(b.state)), "single atomic queued generation")
        versions.append(deepcopy(b))
        s.send(dict(op="close")).ok()
        calls, obs, phases = observe(s, plant=t.plant)
        equal([e["ticket"] for e in obs["events"] if e["kind"] == "completion" and e["status"] == "ok"], tickets,
              "queued completion identities FIFO")
        equal(sum(name == "completion.released" for name, _ in phases), 4, "K06 one release per success")
        check(not any(c.row == (10 if profile == LINK else 11) for c in calls), "no profile fallback")
        if t.plant == "missing_sync":
            pos = max(c.step for c in calls if c.row == 14 and c.path == "")
            calls[pos-1].rc = -1
        roots = [Root.of(x) for x in versions]
        terminals(calls, phases, roots)
        b.proves(disk(path))
    with t.session(path) as r:
        r.send(config(profile)).ok()
        equal(r.send(dict(op="open")).ok(), summary(b.state), "adopt acknowledged generation")
        r.send(dict(op="close")).ok()
        recovery, _, phases = observe(r)
        compare_startup(recovery, phases, b)
    return versions, calls, recovery


def incomplete(t: Trial, path: Path, profile: str) -> None:
    before = disk(path)
    with t.session(path, record=False) as s:
        s.send(config(profile)).ok()
        refusal = s.send(dict(op="open"))
        check(refusal.header.get("error", {}).get("tag") == "corrupt", "K09 no implicit setup")
        equal(disk(path), before, "failed recovery preserves incomplete binding")
        if path.exists():
            s.send(INIT).err("exists")
            equal(disk(path), before, "incomplete survivor never overwritten")
        else:
            b = Book()
            equal(s.send(INIT).ok(), summary(b.state), "E-A75 fresh exclusive init at actually lost root")
            s.send(dict(op="close")).ok(); b.proves(disk(path))


def power(t: Trial, profile: str) -> None:
    versions, calls, recovery = writes(t, profile)
    roots = [Root.of(b) for b in versions]
    w = Windows(None, roots)
    rng = random.Random(SEED)
    durable = -1
    current = -1
    sampled = torn = 0
    # Includes both sides of each call: zero, then each after-cut is the
    # next before-cut. An old/new branch every time the selector is open.
    for step in range(len(calls)+len(recovery)+1):
        if step:
            c = (calls+recovery)[step-1]
            w.step(c)
            if c.target == "CURRENT" and c.ok:
                current += 1
            if c.row == 14 and c.ok:
                if current > 0 and not c.path:
                    durable = current
                if current == 0 and c.path == "$parent" and w.barrier:
                    durable = 0
        methods = {"mixed"}
        if t.exhaustive or durable != current:
            methods.update(("old", "live"))
        if t.exhaustive or (step and (calls+recovery)[step-1].row == 7):
            methods.add("torn")
        for how in sorted(methods):
            sampled += 1
            root = t.root()
            torn += w.lose(root, how, rng)
            if t.plant == "rewind" and durable == 1:
                (root/"CURRENT").write_bytes(roots[0].current)
            selected = disk(root).files.get("CURRENT")
            valid = list(range(max(0, durable), current+1))
            if selected is None:
                check(durable == -1, f"K04 lost selector at {step}/{how}")
                incomplete(t, root, profile)
            else:
                check(selected in [roots[k].current for k in valid], f"K10 selector at {step}/{how}")
                index = next(k for k in valid if roots[k].current == selected)
                expected = versions[index]
                # The image itself must contain every byte the independent
                # authority reaches; equal generation numbers are insufficient.
                actual = disk(root)
                for path, data in roots[index].files.items():
                    equal(actual.files.get(path), data, f"K10 selected closure at {step}/{how}")
                reopen(t, root, expected, profile, deep=(durable != current))
            shutil.rmtree(root.parent)
    equal(durable, 2, "both groups reached root barriers")
    check(torn > 0, "torn suffix plant reachable")
    t.probes.append(dict(seed=SEED, writing=len(calls), recovery=len(recovery), images=sampled, torn=torn))


def adoption(t: Trial, profile: str) -> None:
    """Restart with unsealed CURRENT, then lose power amid the next open.

    R18 changes the durable floor even before the adopter gets a reply. The
    validated live tree read by the pilot is the same one as at replacement:
    closing and the final barrier change no name, length or payload byte.
    """
    versions, calls, recovery = writes(t, profile)
    roots = [Root.of(b) for b in versions]
    disk_state = Windows(None, roots)
    last = max(c.step for c in calls if c.row == 13)
    for c in calls[:last]:
        disk_state.step(c)
    check("CURRENT" in disk_state.options, "unsealed process restart precondition")
    choices = {c.step for c in recovery if c.row in (14, 15)}
    choices.update({1, len(recovery), min(c.step for c in recovery if c.row == 6),
                    max(c.step for c in recovery if c.row == 6)})
    rng = random.Random(SEED)
    adopted = False
    for c in recovery:
        check(c.row not in (2, 3, 7, 10, 11, 12, 13), "opening makes no namespace or content change")
        disk_state.step(c)
        if c.row == 14 and not c.path and c.ok:
            adopted = True
        if not t.exhaustive and c.step not in choices:
            continue
        for how, k in (("old", 2 if adopted else 1), ("live", 2)):
            root = t.root()
            disk_state.lose(root, how, rng)
            reopen(t, root, versions[k], profile, deep=True)
            shutil.rmtree(root.parent)
    check(adopted, "adoption barrier reached")
    t.probes.append(dict(seed=SEED, cuts=len(recovery) if t.exhaustive else len(choices)))


def die(s: Native, request: J) -> None:
    try:
        s.send(request)
    except DriverCrash:
        equal(s.process.wait(timeout=2), -signal.SIGKILL, "real process kill at cut")
        s.finish(assert_rc=False)
        return
    raise AssertionError("cut did not kill the driver before the reply")


def repeat(t: Trial) -> None:
    path = t.root()
    b = Book()
    # Live replacement without root sync; restart twice before adoption,
    # once after its barrier but before its reply. Never infer an Ack from open.
    with t.session(path, cut="after.replace_current:1") as s:
        s.send(config()).ok(); s.send(INIT).ok()
        command = b.descriptor(8)
        b.stage_in(s); b.commit([command]); die(s, dict(op="batch", commands=[command]))
        equal(s.trace()[-1].row, 13, "after hook includes replacement")
    for cut in ("before.read:1:current", "open.validated:1", "after.sync_directory:1:root", "open.adopted:1"):
        prior = disk(path)
        b.proves(prior)
        with t.session(path, cut=cut) as r:
            r.send(config()).ok(); die(r, dict(op="open"))
        equal(disk(path), prior, "interrupted adoption did not roll back or repair")
    with t.session(path, cut="completion.released:1") as w:
        w.send(config()).ok(); equal(w.send(dict(op="open")).ok(), summary(b.state))
        group = [b.descriptor(9), b.descriptor(10)]
        b.stage_in(w)
        for i, cmd in enumerate(group):
            equal(w.send(dict(op="enqueue", ticket=id128(500+i), command=cmd)).header["decision"], "pending")
        b.commit(group)
        die(w, dict(op="drain"))
        equal(w.trace()[-1].row, 14, "first success is after root barrier")
    reopen(t, path, b, RENAME, deep=True)


def process(t: Trial, profile: str) -> None:
    rng = random.Random(SEED)
    depth = 10
    def history(root: Path, step: int, when: str) -> list[tuple[int, int]]:
        b = Book()
        ranges = []
        with t.session(root, f"{step}:{when}:0:1" if step else "") as s:
            s.send(config(profile, temporaries=tape(1001, 200))).ok(); equal(s.send(INIT).ok(), b.summaries[0])
            for i in range(depth):
                commands = [b.descriptor(i+700)]
                b.stage_in(s)
                request = dict(op="batch", commands=commands)
                start = s.count()
                if step and i == target:
                    die(s, request)
                    calls = s.trace()
                    equal(len(calls), step-int(when == "b"), "record includes precisely completed calls")
                    if any(c.row == 13 and c.ok for c in calls[start:]):
                        b.commit(commands)
                    break
                equal(s.send(request).ok(), b.commit(commands), "acknowledged long-history prefix")
                ranges.append((start+1, s.count()))
            else:
                s.send(dict(op="close")).ok()
        reopen(t, root, b, profile, deep=True)
        return ranges
    target = -1
    pilot = history(t.root(), 0, "")
    for target in rng.sample(range(2, depth), 8 if t.exhaustive else 4):
        for when in ("b", "a"):
            step = rng.randint(*pilot[target])
            t.probes.append(dict(seed=SEED, target=target, step=step, when=when))
            history(t.root(), step, when)


def contention(t: Trial) -> None:
    path = t.root()
    b = Book()
    with t.session(path) as owner:
        owner.send(config()).ok(); owner.send(INIT).ok()
        lock = (path/"LOCK").stat().st_ino
        owner.fds()
        if t.plant == "early_close":
            owner.send(dict(op="close")).ok()
        with t.session(path) as second:
            second.send(config()).ok()
            reply = second.send(dict(op="open"))
            equal(reply.header.get("error"), {"tag": "store_locked"}, "live owner excludes second process")
            second.fds(closed=True)
            check(not any(c.path == "CURRENT" for c in second.trace()), "lock refusal before selector read")
            owner.process.kill(); owner.finish(assert_rc=False)
            equal(owner.process.returncode, -signal.SIGKILL, "killed holder")
            equal(second.send(dict(op="open")).ok(), summary(b.state), "lock returned after holder died")
            second.fds(); second.send(dict(op="close")).ok(); second.fds(closed=True)
            observe(second)
        equal((path/"LOCK").stat().st_ino, lock, "stable inode, not replacement to obtain lock")


def cases() -> list[Case]:
    return [Case("order/"+p, "N4,O2,O5,V14,V15", "missing dependency, directory or final barrier",
                 lambda t, p=p: writes(t, p) and None) for p in (RENAME, LINK)] + [
        Case("power/"+p, "K00-K10,E-A69,E-A75", "refusing complete old root or losing durable/in-flight history",
             partial(power, profile=p)) for p in (RENAME, LINK)] + [
        Case("power/adoption-"+p, "K04,K08,E-A69", "unsealed replacement lost after adoption or required too early",
             partial(adoption, profile=p)) for p in (RENAME, LINK)] + [
        Case("process/"+p, "K06,K07,K10,K12", "SIGKILL loses acknowledged prefix or selects orphan",
             partial(process, profile=p)) for p in (RENAME, LINK)] + [
        Case("process/repeated-adoption", "K04,K08,E-A69", "crashes during adoption erase durable prefix", repeat),
        Case("process/lock", "S15,R1", "lock released early, retained after death or replaced", contention),
    ]
