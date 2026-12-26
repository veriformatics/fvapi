"""Driver-v1 session and scoped native recorder. No shell around the child after exec."""
from __future__ import annotations

import os
import shlex
import stat
import tempfile
from collections.abc import Callable, Generator
from contextlib import contextmanager
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from TestsU4.image import Image
from TestsU4.oracle import FOUNDER, STORE_ID, configure, id128
from TestsU4.transport import Evidence, Harness, Session, check, equal

J = dict[str, Any]
INIT = dict(op="init", founder=FOUNDER, store_id=STORE_ID)
NOOP = dict(type="noop", caller_id=FOUNDER)
RENAME = "rename-noreplace"
LINK = "link-unlink"
SEED = 0x4B2026


def tape(first: int, n: int) -> list[J]:
    return [{"bytes": id128(x)} for x in range(first, first + n)]


def config(profile: str = RENAME, **options: Any) -> J:
    # Keep setup cheaper than the histories under test. No exhausted tape on a healthy run.
    kwargs: J = {"ids": tape(1, 16), "temporaries": tape(1001, 64), "cursors": tape(101, 4),
                 "instances": tape(201, 8), **options}
    return configure(filesystem=profile, **kwargs)


@dataclass
class Trial:
    driver: Path
    host: Path
    so: Path
    directory: Path
    timeout: float = 30
    plant: str = ""
    exhaustive: bool = False
    evidence: Evidence = field(default_factory=Evidence)
    probes: list[J] = field(default_factory=list)
    counter: int = 0

    def root(self) -> Path:
        return Path(tempfile.mkdtemp(dir=self.directory)) / "store"

    @contextmanager
    def session(self, root: Path, plan: str = "", *, cut: str = "", record: bool = True,
                fixture: str = "") -> Generator[Native, None, None]:
        # TestsU4.transport.Session takes a program, not argv/env; exec keeps its PID for /proc.
        self.counter += 1
        stem = self.directory / str(self.counter)
        script = self.so.parent / f"{self.directory.name}-{self.counter}"
        env = {"LEAN_NUM_THREADS": "2"}
        if record:
            env.update(LD_PRELOAD=str(self.so), U4N_PARENT=str(root.parent), U4N_TRACE=str(stem)+".tsv",
                       U4N_WRITES=str(stem)+".bin", U4N_GATE=str(stem)+".wait", U4N_PLAN=plan)
        if fixture:
            env.update(U4N_FIXTURE=fixture, U4N_LINKS=str(stem)+".links")
        if cut:
            env.update(FVAPI_STORE_CUT=cut)
        command = [str(self.driver), "dev", "store", "run", "--backend", "native", "--root", str(root)]
        script.write_text('#!/bin/sh\nunset FVAPI_STORE_CUT\nexec env ' +
                          shlex.join([f"{k}={v}" for k, v in env.items()] + command) + '\n')
        script.chmod(0o700)
        try:
            with Native(Harness(script, timeout=self.timeout, evidence=self.evidence), "native") as s:
                s.stem, s.root, s.command = stem, root, command
                s.measurements.update(plan=plan, cut=cut)
                if fixture:
                    s.measurements.update(fixture=fixture)
                yield s
        finally:
            script.unlink()


@dataclass(frozen=True)
class Case:
    ident: str
    row: str
    defect: str
    run: Callable[[Trial], None]


@dataclass
class Call:
    step: int
    op: str
    fd: int
    fd2: int
    name: str
    other: str
    flags: int
    mode: int
    asked: int
    rc: int
    err: int
    dev: int
    ino: int
    size: int
    kind: int
    fault: str
    data: bytes = b""
    path: str = ""
    target: str = ""
    row: int = -1

    @property
    def tag(self) -> str:
        return TAGS[self.row]

    @property
    def ok(self) -> bool:
        return self.rc >= 0


TAGS = ("open_root", "open_directory", "mkdir", "create_file", "read_file", "stat", "read", "write",
        "sync_file", "close", "publish_rename", "publish_link", "unlink_temp", "replace_current",
        "sync_directory", "lock", "entropy")


def child(path: str, name: str) -> str:
    if path == "$parent":
        equal(name, "store", "root basename")
        return ""
    check(name not in {"", ".", ".."} and "/" not in name, "one component")
    return path + "/" + name if path else name


def classify(calls: list[Call]) -> None:
    opened: dict[int, tuple[str, bool]] = {}
    for c in calls:
        c.row = {"mkdirat": 2, "fstat": 5, "read": 6, "write": 7, "close": 9, "renameat2": 10,
                 "linkat": 11, "unlinkat": 12, "renameat": 13, "flock": 15, "getrandom": 16}.get(c.op, -1)
        if c.op == "getrandom":
            continue
        if c.name == "$parent":
            c.path = "$parent"
        else:
            check(c.fd in opened, f"call #{c.step} {c.op}: unowned fd {c.fd}")
            parent, directory = opened[c.fd]
            c.path = child(parent, c.name) if c.name else parent
            if c.other:
                equal(c.fd2, c.fd, "same directory description")
                c.target = child(parent, c.other)
            if c.op == "fsync":
                c.row = 14 if directory else 8
            if c.op == "close":
                del opened[c.fd]
        if c.op == "openat":
            directory = bool(c.flags & os.O_DIRECTORY)
            c.row = (0 if not c.path else 1) if directory else (3 if c.flags & os.O_CREAT else 4)
            if c.ok:
                check(c.rc not in opened, "fd allocated while live")
                opened[c.rc] = c.path, directory
        check(0 <= c.row < len(TAGS), f"known native call {c.op}")


class Native(Session):
    stem: Path
    root: Path

    def count(self) -> int:
        return self.stem.with_suffix(".tsv").read_bytes().count(b"\n")

    def trace(self) -> list[Call]:
        calls = []
        writes = self.stem.with_suffix(".bin").read_bytes()
        offset = 0
        for line in self.stem.with_suffix(".tsv").read_text().splitlines():
            fields = line.split("\t")
            equal(len(fields), 16, "complete native log")
            args: list[Any] = [f if i in (1, 4, 5, 15) else int(f) for i, f in enumerate(fields)]
            c = Call(*args)
            equal(c.step, len(calls) + 1, "native trace density")
            if c.op == "write" and c.rc > 0:
                c.data = writes[offset:offset+c.rc]
                equal(len(c.data), c.rc, "captured actual write")
                offset += c.rc
            calls.append(c)
        equal(offset, len(writes), "no unclaimed writes")
        classify(calls)
        return calls

    def fds(self, *, closed: bool = False) -> dict[int, str]:
        proc = Path(f"/proc/{self.process.pid}")
        result: dict[int, str] = {}
        for f in (proc/"fd").iterdir():
            try:
                p = Path(os.readlink(f))
            except FileNotFoundError:
                continue
            if not p.is_relative_to(self.root.parent):
                continue
            flags = next(x for x in (proc/"fdinfo"/f.name).read_text().splitlines() if x.startswith("flags:"))
            check(int(flags.split()[1], 8) & os.O_CLOEXEC, "every held fd CLOEXEC")
            result[int(f.name)] = str(p.relative_to(self.root.parent))
        if closed:
            equal(result, {}, "no store descriptors remain")
        else:
            check({"store", "store/LOCK"} <= set(result.values()), f"root and LOCK still held: {result}")
            equal(list(result.values()).count("store/LOCK"), 1, "one lock description")
        return result


def materialize(root: Path, image: Image) -> None:
    root.mkdir(mode=0o700)
    nodes, content = image.nodes()
    raw = dict(content)
    for node in nodes:
        p = root/node["path"]
        if node["kind"] == "directory":
            p.mkdir(mode=0o700)
        elif node["kind"] == "symlink":
            p.symlink_to(node["target"])
        else:
            p.write_bytes(raw[node["data"]]); p.chmod(0o600)


def disk(root: Path) -> Image:
    image = Image()
    def visit(p: Path) -> None:
        name = str(p.relative_to(root))
        mode = p.lstat().st_mode
        if stat.S_ISDIR(mode):
            if p != root:
                image.special[name] = {"kind": "directory"}
            for item in p.iterdir():
                visit(item)
        elif stat.S_ISREG(mode):
            image.files[name] = p.read_bytes()
        elif stat.S_ISLNK(mode):
            image.special[name] = {"kind": "symlink", "target": os.readlink(p)}
        else:
            image.special[name] = {"kind": "other"}
    if os.path.lexists(root):
        visit(root)
    return image
