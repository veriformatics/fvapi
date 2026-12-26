"""S00–S17, V14/V15: compare actual attempts (including failed attempts) with both tables."""
from __future__ import annotations

import errno
import fcntl
import os
import re
import stat
from collections import Counter
from dataclasses import dataclass

from TestsU4.oracle import dense_events
from TestsU4.transport import check, equal
from TestsU4N.binding import Call, J, Native

DIR = ["O_RDONLY", "O_DIRECTORY", "O_CLOEXEC", "O_NOFOLLOW"]
EXCL = ["O_WRONLY", "O_CREAT", "O_EXCL", "O_CLOEXEC", "O_NOFOLLOW"]
FILE = ["O_RDONLY", "O_CLOEXEC", "O_NOFOLLOW", "O_NONBLOCK"]
PHASES = set("""init.root_created init.locked init.dependencies_durable init.current_published init.root_durable
open.validated open.adopted batch.staged dependencies.durable generation.published generation.durable
current.written current.synced current.closed current.replaced root.synced snapshot.installed completion.released
close.quiescent""".split())


@dataclass
class Held:
    role: str
    path: str
    ordinal: int
    description: int = 0
    inode: int = 0
    physical: tuple[int, int] | None = None
    size: int = 0
    offset: int = 0
    directory: bool = False
    valid: bool = False


def flags(c: Call) -> list[str]:
    if c.row in (0, 1, 3, 4):
        labels = DIR if c.row < 2 else EXCL if c.row == 3 else FILE
        if c.row == 4 and c.name == "LOCK":
            labels = ["O_RDWR", *FILE[1:]]
        expected = sum(getattr(os, flag) for flag in labels)
        if c.name == "$parent":  # R3: only the operator-provided parent is resolved by path.
            equal(c.flags | os.O_NOFOLLOW, expected, "trusted parent directory flags")
        else:
            equal(c.flags, expected, f"S{c.row:02} flags for {c.path}")
        return labels
    if c.row == 15:
        equal(c.flags, fcntl.LOCK_EX | fcntl.LOCK_NB, "exclusive nonblocking lock")
        return ["LOCK_EX", "LOCK_NB"]
    equal(c.flags, int(c.row == 10), "RENAME_NOREPLACE or zero")
    return ["RENAME_NOREPLACE"] if c.row == 10 else []


def role_of(c: Call, alias: str, held: dict[int, Held]) -> str:
    if c.row == 16:
        return "store"
    if c.row in (5, 6, 7, 8, 9, 14, 15):
        return held[c.fd].role
    fixed = {"$parent": "root_parent", "": "root", "records": "records", "blobs": "blobs",
             "tmp": "tmp", "LOCK": "lock", "CURRENT": "current"}
    if c.path in fixed:
        return fixed[c.path]
    if re.fullmatch(r"(records|blobs)/[0-9a-f]{2}", c.path):
        return "record_shard" if c.path.startswith("records") else "blob_shard"
    if re.fullmatch(r"(records|blobs)/[0-9a-f]{2}/[0-9a-f]{62}", c.path):
        check(c.row == 4, "ordinary object opened read-only")
        check(alias in ("generation_final", "object_final", "reused_orphan"), "read role")
        return alias
    check(re.fullmatch(r"(?:(?:(?:records|blobs)/[0-9a-f]{2}|tmp)/)?\.fvapi-tmp-[0-9a-f]{32}", c.path),
          f"P03a path: {c.path}")
    if c.row == 4:
        return "object_temp"  # E-A72 exported loose temp
    if "/" not in c.path:
        return "current_temp"
    check(alias in ("object_temp", "generation_temp"), "publication role")
    return alias


class Ledger:
    def __init__(self) -> None:
        self.live: dict[int, Held] = {}
        self.used: set[int] = set()
        self.identified: dict[int, tuple[int, int]] = {}
        self.temp: dict[str, str] = {}
        self.locked = False
        self.lock_fd = -1
        self.device = -1
        self.entropy = 0

    def parent(self, fd: int) -> int:
        h = self.live[fd]
        check(h.directory and h.valid and h.inode > 0, "validated directory before relative use")
        return h.inode

    def attempt(self, c: Call, role: str, actual: J) -> None:
        f = flags(c)
        equal(role_of(c, role, self.live), role, f"S{c.row:02} role #{c.step}")
        equal(c.mode, {2: 0o700, 3: 0o600}.get(c.row, 0), "P1 requested mode")
        if c.row in (0, 1, 2, 3, 4, 12):
            trusted = c.name == "$parent"
            spec: J = dict(parent=0 if trusted else self.parent(c.fd), name="store" if trusted else c.name)
            if c.row != 2:
                spec["flags"] = f
            if c.mode:
                spec["mode"] = c.mode
            if c.row in (2, 3, 4, 12) and c.path not in ("", "LOCK"):
                check(self.locked, "no read or change before lifetime lock")
            if c.row == 3 and c.ok:
                self.temp[c.path] = role
            if c.row == 12:
                equal(self.temp.get(c.path), role, "unlink own temp only")
            if c.row not in (2, 12) and c.ok:
                self.live[c.rc] = Held(role, c.path, c.step, directory=c.row in (0, 1))
        elif c.row in (10, 11, 13):
            check(self.locked, "no publication without LOCK")
            equal(self.temp.get(c.path), role, "publish owned temporary")
            check(c.path not in {h.path for h in self.live.values()}, "close temp before publication")
            if c.target == "CURRENT":
                equal(role, "current_temp", "control temp role")
            else:
                check(c.row != 13 and re.fullmatch(r"(records|blobs)/[0-9a-f]{2}/[0-9a-f]{62}", c.target), "immutable name")
            spec = dict(source_parent=self.parent(c.fd), source=c.name, target_parent=self.parent(c.fd2),
                        target=c.other, flags=f)
        elif c.row == 16:
            equal(c.asked, 16-self.entropy, "exact entropy suffix")
            if c.rc > 0:
                self.entropy = (self.entropy + c.rc) % 16
            elif c.err != errno.EINTR:
                self.entropy = 0
            spec = dict(requested=c.asked, flags=f)
        else:
            h = self.live[c.fd]
            if not h.description:
                desc = actual["description"]
                check(type(desc) is int and desc > 0 and desc not in self.used, "fresh open description id")
                self.used.add(desc); h.description = desc
            spec = dict(description=h.description, fd=c.fd, inode=h.inode)
            if c.row not in (5, 9):
                check(h.valid, f"stat guard before {c.op} on {h.path}")
            if c.row in (6, 7):
                check(1 <= c.asked <= 1 << 30 and c.rc <= c.asked, "bounded transfer and actual count")
                spec.update(requested=c.asked)
                if c.row == 6:
                    remaining = h.size - h.offset
                    if remaining <= 0:
                        equal(c.asked, 1 if remaining == 0 else 65536, "E-A65 probe/discard")
                    else:
                        cap = 65536 if role == "reused_orphan" else 1 << 30
                        check(c.asked in {min(cap, remaining), min(65536, remaining)}, "R4 physical read width")
                h.offset += max(0, c.rc)
            if c.row == 15:
                equal(h.path, "LOCK", "lock stable file")
                spec["flags"] = f
                self.locked = c.ok
                if c.ok:
                    self.lock_fd = c.fd
            if c.row == 9:
                if c.fd == self.lock_fd and self.locked:
                    equal(len(self.live), 1, "LOCK last")
                    self.locked = False
                del self.live[c.fd]
        equal(actual, spec, f"V15 operands #{c.step} {role}")

    def identify(self, c: Call, inode: int) -> None:
        # The first operand after stat exposes the name assigned to (dev,ino).
        h = self.live[c.fd]
        pair = (c.dev, c.ino)
        check(type(inode) is int and inode > 0, "positive identity after successful stat")
        equal(self.identified.setdefault(inode, pair), pair, "one kernel object per inode id")
        for other in self.live.values():
            if other.physical == pair:
                equal(inode, other.inode, "live aliases share run-local identity")
        h.inode, h.physical, h.size = inode, pair, c.size
        if h.path == "":
            self.device = c.dev
        h.valid = ((stat.S_ISDIR(c.kind) if h.directory else stat.S_ISREG(c.kind)) and
                   (h.path == "$parent" or c.dev == self.device))


def validate(calls: list[Call], obs: J, *, closed: bool = True) -> list[tuple[str, int]]:
    equal(set(obs), {"sequence", "counts", "events", "attachments"}, "native observation fields")
    equal(obs["attachments"], [], "no model attachments")
    events = obs["events"]
    check(dense_events(0, obs["sequence"], events), "E-A37 dense inline events")
    before = [e for e in events if e["kind"] == "call_before"]
    equal(len(before), len(calls), "native/observation call count")
    # Even a failed guard must have a subsequent close. Reconstruct each stat's
    # reported identity from its next descriptor operand in linear time.
    next_inode: dict[int, int] = {}
    bound: dict[int, int] = {}
    for c, e in reversed(list(zip(calls, before, strict=True))):
        if c.row == 5 and c.ok:
            check(c.fd in next_inode, "post-stat operand")
            bound[c.step] = next_inode[c.fd]
        if "fd" in e["operands"]:
            next_inode[c.fd] = e["operands"]["inode"]
        if c.row in (0, 1, 3, 4) and c.ok:
            next_inode.pop(c.rc, None)
    l = Ledger()
    attempts: Counter[tuple[str, str]] = Counter()
    passed: Counter[tuple[str, str]] = Counter()
    occurrences: Counter[str] = Counter()
    phases = []
    ids = set()
    i = 0
    for e in events:
        if e["kind"] == "phase":
            hook = e["hook"]
            check(hook in PHASES, "declared V07 phase")
            occurrences[hook] += 1
            equal(e, dict(kind="phase", seq=e["seq"], hook=hook, role="store", occurrence=occurrences[hook]), "phase counter")
            phases.append((hook, i))
        elif e["kind"] == "completion":
            check(e["status"] in {"ok", "known_not_committed", "indeterminate"}, "completion status")
        elif e["kind"] == "call_before":
            c = calls[i]; i += 1
            check(e["call_id"] > 0 and e["call_id"] not in ids, "fresh V15 call id")
            ids.add(e["call_id"])
            role = e["role"]
            pair = c.tag, role
            attempts[pair] += 1
            passed[pair] += int(c.ok)
            key = dict(call=c.tag, role=role, occurrence=attempts[pair], call_id=e["call_id"])
            equal(e, dict(kind="call_before", seq=e["seq"], operands=e["operands"], **key), "native attempt identity")
            l.attempt(c, role, e["operands"])
            result = dict(ok=True, value=c.rc) if c.ok else dict(ok=False, errno=c.err)
            equal(events[e["seq"]], dict(kind="call_after", seq=e["seq"]+1, result=result, **key),
                  f"native attempt result #{c.step} {c.op}")
            if c.step in bound:
                l.identify(c, bound[c.step])
        else:
            equal(e["kind"], "call_after", "V15 event tag")
            equal(events[e["seq"]-2]["kind"], "call_before", "matched call pair")
    equal(obs["counts"], [dict(call=k[0], role=k[1], attempts=n, ok=passed[k], errors=n-passed[k])
                          for k, n in sorted(attempts.items())], "V15 sorted cumulative counts")
    if closed:
        equal(l.live, {}, "one close attempt per successful open")
    return phases


def observe(s: Native, *, plant: str = "") -> tuple[list[Call], J, list[tuple[str, int]]]:
    calls = s.trace()
    obs = s.send(dict(op="observe")).ok()
    equal(len(calls), s.count(), "observing is call-free")
    if plant == "drop_call":
        calls.pop()
    if plant == "wrong_result":
        calls[0].rc -= 1
    return calls, obs, validate(calls, obs)
