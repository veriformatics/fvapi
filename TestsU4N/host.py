"""Line client for EngineHost: deadlines include writes, receives, and teardown."""
from __future__ import annotations

import hashlib
import os
import select
import subprocess
import tempfile
import time
from collections.abc import Callable
from pathlib import Path
from types import TracebackType
from typing import Any, Self

from TestsU4.oracle import FOUNDER, STORE_ID, canonical, decode_canonical, limits
from TestsU4.transport import DriverCrash, check, equal
from TestsU4N.binding import J, RENAME, Trial


class Host:
    def __init__(self, t: Trial, root: Path | None = None):
        self.root = root or t.root()
        self.trial = t
        self.stderr = tempfile.TemporaryFile(dir=t.directory)
        self.started = time.monotonic()
        self.ops: list[str] = []
        self.hashes = [hashlib.sha256(), hashlib.sha256()]
        self.p = subprocess.Popen([str(t.host)], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=self.stderr,
                                  bufsize=0, env={**os.environ, "LEAN_NUM_THREADS": "2"})
        assert self.p.stdin and self.p.stdout
        os.set_blocking(self.p.stdin.fileno(), False)

    def __enter__(self) -> Self:
        return self

    def __exit__(self, exc: type[BaseException] | None, _error: BaseException | None, _tb: TracebackType | None) -> None:
        assert self.p.stdin and self.p.stdout
        self.p.stdin.close()
        if exc is not None:
            self.p.kill()
        hung = False
        try:
            rc = self.p.wait(timeout=3)
        except subprocess.TimeoutExpired:
            hung = True
            self.p.kill()
            rc = self.p.wait(timeout=3)
        rest = self.p.stdout.read()
        self.p.stdout.close()
        self.stderr.seek(0); errors = self.stderr.read(1024); self.stderr.close()
        self.trial.evidence.invocations.append(dict(command=str(self.trial.host), rc=rc,
            stdin_sha256=self.hashes[0].hexdigest(), stdout_sha256=self.hashes[1].hexdigest(),
            requests=self.ops, stderr=errors.decode("utf8", "replace"), seconds=round(time.monotonic()-self.started, 6)))
        if exc is None:
            if hung or rc != 0:
                raise DriverCrash(f"host rc {rc} hung={hung} {errors!r}")
            equal(rest, b"", "no duplicate host output")

    def call(self, op: str, **args: Any) -> Any:
        assert self.p.stdin and self.p.stdout
        data = canonical({"op": op, **args}) + b"\n"
        self.ops.append(op)
        self.hashes[0].update(data)
        deadline = time.monotonic() + self.trial.timeout
        buf = bytearray()
        left = memoryview(data)
        while left:
            if not select.select([], [self.p.stdin], [], max(deadline-time.monotonic(), 0))[1]:
                raise DriverCrash("host did not read " + op)
            n = os.write(self.p.stdin.fileno(), left)
            check(n > 0, "host input progress")
            left = left[n:]
        while not buf.endswith(b"\n"):
            if not select.select([self.p.stdout], [], [], max(deadline-time.monotonic(), 0))[0]:
                raise DriverCrash(f"host timeout at {op}, preceding ops {self.ops[-10:]}")
            chunk = os.read(self.p.stdout.fileno(), 65536)
            if not chunk:
                self.stderr.seek(0)
                raise DriverCrash(f"host ended at {op}: {self.stderr.read(512)!r}")
            buf.extend(chunk)
        self.hashes[1].update(buf)
        return decode_canonical(bytes(buf[:-1]))

    def start(self, op: str = "init", profile: str = RENAME, *, entries: int = 1024, capacity: int = 1<<29,
              want: J | None = None, **bounds: int) -> None:
        actual = self.call(op, root=str(self.root), store=STORE_ID, founder=FOUNDER, profile=profile,
                           limits=limits(**bounds), entries=entries, bytes=capacity)
        equal(actual, want or {}, "engine " + op)

    def gate(self, name: str, key: str = "block", *, skip: int = 0, code: int = 0) -> None:
        equal(self.call("gate", name=name, key=key, skip=skip, errno=code), {})

    def wait(self, condition: Callable[[], bool], desc: str) -> None:
        deadline = time.monotonic()+self.trial.timeout
        while not condition():
            if time.monotonic() >= deadline:
                status = self.call("status")
                raise DriverCrash(f"never saw {desc}; hits {status['hit']}, calls {status['log'][-12:]}")
            time.sleep(.003)

    def reached(self, key: str = "block") -> None:
        self.wait(lambda: key in self.call("status")["hit"], key)

    def release(self, key: str = "block") -> None:
        equal(self.call("release", key=key), {})

    def submit(self, key: str, command: J, sources: list[J], *, alone: bool = False, **fields: Any) -> None:
        equal(self.call("alone" if alone else "submit", id=key, command=command, sources=sources, **fields),
              {"entered": True}, "inbox admits " + key)

    def answer(self, key: str) -> J:
        return self.call("answer", id=key)

    def close(self) -> None:
        equal(self.call("close"), {}, "engine close")
