"""K00–10 persistence from real calls: independent name windows and inode bytes."""
from __future__ import annotations

import os
import random
from collections import defaultdict
from dataclasses import dataclass
from pathlib import Path

from TestsU4.image import Image
from TestsU4.model import summary
from TestsU4.oracle import sha
from TestsU4.transport import check, equal
from TestsU4N.binding import Call, Trial, config, disk
from TestsU4N.reference import Book


def directory(path: str) -> str:
    return path.rpartition("/")[0] if path else "$parent"


def represented(image: Image) -> dict[str, bytes | None]:
    return {**dict.fromkeys(image.special), **image.files}


@dataclass
class Root:
    current: bytes
    generation: str
    files: dict[str, bytes]

    @staticmethod
    def of(book: Book) -> Root:
        return Root(book.selector(), book.image.path(book.gref), book.selected())


class Windows:
    """Each inode gets a synthetic id: a create's step, negative for the fixture.
    S11 preserves it, S12 removes only its temp alias. K04 forbids dropping CURRENT.
    """
    def __init__(self, initial: Image | None, roots: list[Root]):
        self.names: dict[str, int] = {}
        self.stable: dict[str, int] = {}
        self.options: dict[str, set[int | None]] = defaultdict(set)
        self.files: dict[int, bytes] = {}
        self.synced: set[int] = set()
        self.closed: set[int] = set()
        self.roots = roots
        self.selectors = {r.current: r for r in roots}
        self.generations = {r.generation: r for r in roots}
        self.barrier = False
        if initial is not None:
            for i, (p, data) in enumerate({"": None, **represented(initial)}.items(), 1):
                self.names[p] = self.stable[p] = -i
                if data is not None:
                    self.files[-i] = data
                    self.synced.add(-i)
                    self.closed.add(-i)

    def bind(self, path: str, inode: int | None) -> None:
        self.options[path].update((self.names.get(path), inode))
        if inode is None:
            del self.names[path]
        else:
            self.names[path] = inode

    def durable(self, name: str, data: bytes) -> None:
        check(name in self.stable, "K05 missing binding barrier: " + name)
        i = self.stable[name]
        check(i in self.synced and i in self.closed, "K05 missing file barrier/close: " + name)
        equal(self.files[i], data, "K05 exact durable bytes: " + name)
        parent = directory(name)
        while parent:
            check(parent in self.stable, "K05 missing ancestor barrier: " + parent)
            parent = directory(parent)

    def selected(self, current: bytes) -> None:
        equal(self.stable.get("CURRENT"), self.names.get("CURRENT"), "K06 no success before final root sync")
        self.durable("CURRENT", current)
        check("" in self.stable, "K09 root-parent binding durable")
        for path, data in self.selectors[current].files.items():
            self.durable(path, data)

    def step(self, c: Call) -> None:
        path = c.path
        if c.row == 9 and path in self.names:
            self.closed.add(self.names[path])
        if not c.ok and c.fault != "k":
            return
        if c.row in (2, 3):
            check(path not in self.names, "exclusive creation")
            self.bind(path, c.step)
            if c.row == 3:
                self.files[c.step] = b""
        elif c.row == 7:
            inode = self.names[path]
            check(inode not in self.synced, "no later write to synced file")
            self.files[inode] += c.data
        elif c.row == 8:
            self.synced.add(self.names[path])
        elif c.row == 14:
            for name in list(self.options):
                if directory(name) == path:
                    if name in self.names:
                        self.stable[name] = self.names[name]
                    else:
                        self.stable.pop(name, None)
                    del self.options[name]
            if not path and "CURRENT" in self.stable:
                self.barrier = True
        elif c.row == 12:
            self.bind(path, None)
        elif c.row in (10, 11, 13):
            inode = self.names[path]
            check(inode in self.synced and inode in self.closed, "original file synced and closed before publish")
            target = c.target
            value = self.files[inode]
            if target == "CURRENT":
                check(value in self.selectors, "K04 selector = complete serial root")
                root = self.selectors[value]
                for p, data in root.files.items():
                    self.durable(p, data)
                equal(c.row == 13, "CURRENT" in self.names, "S13 replacement only for installed selector")
                check("CURRENT" not in self.options, "K07 seal prior replacement first")
                self.barrier = False
            else:
                equal(sha(value), target.split("/", 1)[1].replace("/", ""), "address names exact written bytes")
                if target in self.generations:
                    for p, data in self.generations[target].files.items():
                        if p != target:
                            self.durable(p, data)
            if c.row != 13:
                check(target not in self.names, "no clobber")
            self.bind(target, inode)
            if c.row != 11:
                self.bind(path, None)

    def matches(self, root: Path) -> None:
        equal(os.path.lexists(root), "" in self.names, "S02 binding as observed")
        actual = represented(disk(root))
        equal(set(actual), set(self.names)-{""}, "all live names; no hidden deletion/repair")
        aliases: dict[int, tuple[int, int]] = {}
        for path, value in actual.items():
            inode = self.names[path]
            equal(value, self.files.get(inode), "final physical bytes: " + path)
            st = (root/path).stat()
            pair = st.st_dev, st.st_ino
            equal(aliases.setdefault(inode, pair), pair, "S11 hard-link identity")
        equal(len(set(aliases.values())), len(aliases), "distinct created inodes")

    def lose(self, root: Path, how: str, rng: random.Random) -> int:
        choices = dict(self.stable)
        for name, versions in self.options.items():
            if how == "old":
                continue
            if how == "live":
                chosen = self.names.get(name)
            elif how == "torn":
                chosen = self.names.get(name, next((i for i in versions if i), None))
            else:
                chosen = rng.choice(sorted(versions, key=lambda x: x or 0))
            if chosen is None:
                choices.pop(name, None)
            else:
                choices[name] = chosen
        copies: dict[int, Path] = {}
        torn = 0
        for name in sorted(choices, key=lambda s: (len(s), s)):
            p, inode = root/name, choices[name]
            if not p.parent.is_dir():
                continue  # durable descendant without a reachable ancestor
            if inode not in self.files:
                p.mkdir(mode=0o700)
            elif inode in copies:
                os.link(copies[inode], p)
            else:
                data = self.files[inode]
                if inode not in self.synced and data and how != "live":
                    prefix = rng.randrange(len(data))
                    data = data[:prefix] if how == "torn" or rng.randrange(2) else data[:prefix]+bytes(len(data)-prefix)
                    torn += 1
                p.write_bytes(data); p.chmod(0o600)
                copies[inode] = p
        return torn


def reopen(t: Trial, root: Path, book: Book, profile: str, *, deep: bool = False) -> None:
    before = disk(root)
    if deep:
        book.proves(before)
    else:
        equal(before.files["CURRENT"], book.selector(), "exact selector at reopen")
    with t.session(root, record=False) as healthy:
        healthy.send(config(profile)).ok()
        equal(healthy.send(dict(op="open")).ok(), summary(book.state), "healthy adoption cannot refuse a complete root")
        if deep:
            book.served(healthy)
        healthy.send(dict(op="close")).ok()
        healthy.fds(closed=True)
    equal(disk(root), before, "K08 adoption never changes bytes or names")


def terminals(calls: list[Call], phases: list[tuple[str, int]], roots: list[Root]) -> None:
    """Check both sides of the commit: the observed phase AND its physical prerequisites."""
    w = Windows(None, roots)
    by_step: dict[int, list[str]] = defaultdict(list)
    for phase, step in phases:
        by_step[step].append(phase)
    installed = 0
    required = 0
    for c in calls:
        w.step(c)
        if c.target == "CURRENT":
            required += 1
        for event in by_step[c.step]:
            if event in ("init.root_durable", "root.synced", "snapshot.installed", "completion.released"):
                check(required > 0, "no install without a root")
                w.selected(roots[required-1].current)
            if event == "snapshot.installed":
                installed += 1
                equal(required, installed, "one install per selector in writing epoch")
            if event == "completion.released":
                equal(required, installed, "K06 install before any completion")
            if event == "close.quiescent":
                check(all(z.row == 9 for z in calls[c.step:]), "only closes after quiescence")
    equal(installed, len(roots), "phase count and covered root count")
    equal((calls[-1].row, calls[-1].path), (9, "LOCK"), "lock closed last")
