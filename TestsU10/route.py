"""B, E: live service against generated, invalid and overlapping check calls."""
from __future__ import annotations

import http.client
import json
import os
import signal
import socket
import subprocess
from concurrent.futures import ThreadPoolExecutor
from typing import Any

from TestsU8.cases_c import BAD_TOKEN, CONTINUE, TOKEN, _req
from TestsU10.common import CAP, COMPILED, MAX_INT, Context, case, require, same, sha, until
from TestsU10.kit import line, value
from TestsU10.records import State
from TestsU10.service import BODY, DEFAULT, OCTETS, SECOND, Server, log_answer, private, serving


def script(text: str) -> bytes:
    return ("#!/usr/bin/bash\n" + text + "\n").encode()


def says(raw: bytes, pre: str = "", post: str = "") -> bytes:
    return script(pre + "\nprintf '%s' '" + raw.decode().replace("'", "'\\''") + "'\n" + post)


GOOD = says(line("accept", None))


@case("live.route", "E1-E4/E6/U7 A4,B2,C2/C08", "Decision order, four retained refusals, opaque body, partial and historical revision")
def route(c: Context) -> None:
    s = State(c)
    s.program(GOOD)
    s.program(says(line("reject", {"result": -4})), 1)
    with serving(s) as srv:
        for suffix, code in [("", "malformed"), ("?", "malformed"), ("?revision=1", "malformed"), ("?spec=a", "malformed"),
                             ("?spec=a&spec=b&x=%", "malformed"), ("?spec=a&spec=b", "duplicate_key"),
                             ("?revision=3&revision=1", "duplicate_key"), ("?spec=&revision=1", "malformed"),
                             ("?spec=z+z&revision=1", "malformed"), ("?spec=a&extra=ok", "unknown_key"),
                             ("?spec=a&revision=0", "malformed"), ("?spec=A&revision=1", "malformed"),
                             ("?spec=a&revision=01", "malformed"), ("?spec=a&revision=-1", "malformed"),
                             (f"?spec=a&revision={MAX_INT+1}", "malformed"), ("?spec=" + "x"*129 + "&revision=1", "malformed")]:
            srv.ask("/v1/check/echo" + suffix, BODY, 400, code)
        for key in (None, BAD_TOKEN):
            srv.ask("/v1/check/not/there?%", BODY, 401, "unauthorized", key=key)
            srv.ask(DEFAULT, BODY, 401, "unauthorized", key=key)
        for method in ("GET", "post", "PUT"):
            srv.ask(DEFAULT, BODY, 404, "unknown_route", method=method)
        for capture in ("", "echo/", "echo/x"):
            srv.ask(DEFAULT.replace("echo", capture), BODY, 404, "unknown_route")
        srv.ask(DEFAULT, b"x"*(CAP+1), 413, "too_large")
        srv.ask(DEFAULT + "&x=%", b"x"*(CAP+1), 400, "malformed")
        srv.ask(DEFAULT + "&x=a", b"x"*(CAP+1), 413, "too_large")
        for name, spec, revision, status, code in [
            ("none", "shape", 1, 404, "unknown_entry"), ("%65cho", "shape", 1, 404, "unknown_entry"),
            ("A", "shape", 1, 404, "unknown_entry"), ("x"*129, "shape", 1, 404, "unknown_entry"),
            ("echo", "shape", 3, 409, "unknown_entry"), ("plain", "other", 1, 409, "no_checker"),
            ("plain", "shape", 1, 409, "no_checker"), ("echo", "x"*128, 2, 409, "unknown_entry"),
            ("echo", "shape", MAX_INT, 409, "unknown_entry")]:
            path = f"/v1/check/{name}?spec={spec}&revision={revision}"
            srv.ask(path, BODY, status, code)
            s.expect(path, BODY, {"error": code}, status)
        for data, media in [(b"", None), (BODY, "text/html"), (b"\x00", "application/json"), (bytes(range(256))*256, OCTETS)]:
            answer = s.bundles[0].reply(data, None)
            same(srv.ask(data=data, media=media), answer, "E4 full answer")
            s.expect(DEFAULT, data, answer)
        reply = s.bundles[1].reply(BODY, {"result": -4}, "reject")
        same(srv.ask(SECOND), reply, "E4 partial reject")
        s.expect(SECOND, BODY, reply)
    s.inspect()
    events = [e for e in srv.events("request") if e["status"] == 200]
    same(len(events), 5, "request count")
    for e, size in zip(events, (0, len(BODY), 1, CAP, len(BODY)), strict=True):
        same(e["body_bytes"], size, "C8 body length")


@case("live.generated", "E3-E4/E6/P12/P17/C04", "Random exact request bytes, both verdicts and coverage; J4 output in service and store")
def generated(c: Context) -> str:
    s = State(c)
    rng = c.rng()
    n = (c.count + 127)//128
    with serving(s) as srv:
        for trial in range(n):
            i = rng.randrange(2)
            path = (DEFAULT, SECOND)[i]
            verdict, out = rng.choice(["accept", "reject"]), value(rng)
            data = rng.randbytes(rng.choice([0, 1, 1023, 1024, 1025, CAP-1, CAP, rng.randrange(CAP)]))
            pre = f"[[ $(/usr/bin/sha256sum /input) == '{sha(data)}  /input' ]] || exit 9"
            s.program(says(line(verdict, out), pre), i)
            answer = s.bundles[i].reply(data, out, verdict)
            same(srv.ask(path, data), answer, f"E4 trial={trial}")
            s.expect(path, data, answer)
    events = srv.events("request")
    same(len(events), n, "one request event per success")
    for e, want in zip(events, s.wanted, strict=True):
        same(e["body_bytes"], len(want.data), "C8 body length")
        private([e], want.data)
    s.inspect()
    return f"trials={n}"


@case("live.event", "E6/U7 C8", "A compiled answer with N=0 still reports both numeric durations and the verification status")
def event(c: Context) -> None:
    s = State(c)
    s.program(GOOD)
    with serving(s) as srv:
        same(srv.ask(), s.bundles[0].reply(BODY, None), "answer before event")
    e, = srv.events("request")
    log_answer(e, COMPILED, len(BODY))


@case("live.lines", "B2-B4/E3/C00", "Canonical line, UTF-8, LF, verdict, depth, and 65536 canonical output bytes, not line bytes")
def lines(c: Context) -> str:
    s = State(c)
    good = line("accept", None)
    bad = [b"", b"\n", good[:-1], good+b"\n", good*2, b" " + good, good[:-1]+b"\r\n",
           b'{"verdict":"accept","output":null}\n', b'{"output":null,"verdict":"accept","x":42}\n',
           b'{"output":null,"output":null,"verdict":"accept"}\n', b'{"verdict":"reject"}\n',
           b'{"output": "test","verdict":"accept"}\n', line("yes", True), line("ACCEPT", 1),
           b'{"output":"\\u0061","verdict":"accept"}\n', line("reject", MAX_INT+1),
           b'{"output":-0,"verdict":"accept"}\n', line("accept", "x"*(CAP-1)),
           b'{"output":' + b"["*32 + b"]"*32 + b',"verdict":"accept"}\n',
           line("accept", "x"*(CAP+20)), b"0" * (CAP+512)]
    with serving(s) as srv:
        for v, o in [("accept", None), ("reject", "x"*(CAP-3)), ("accept", "x"*(CAP-2)),
                     ("accept", "\n"*((CAP-2)//2)), ("reject", {"a": [], "b": "\x7f\u2029"}),
                     ("accept", json.loads("["*31 + "]"*31))]:
            s.program(says(line(v, o), "echo u10-raw-marker-1297 >&2"))
            want = s.bundles[0].reply(BODY, o, v)
            same(srv.ask(), want, "B4 legal output")
            s.expect(DEFAULT, BODY, want)
        for i, val in enumerate(bad):
            s.program(says(val))
            try:
                srv.ask(expected=500, code="internal")
            except AssertionError as exc:
                raise AssertionError(f"B4 invalid line {i}: {exc}") from exc
        s.program(script(r"printf '{\"output\":\"\xff\",\"verdict\":\"accept\"}\n'"))
        srv.ask(expected=500, code="internal")
    s.inspect()
    same([e["why"] for e in srv.events("checker")], ["output"] * (len(bad)+1), "B4 output causes")
    return f"bad={len(bad)+1} valid=6"


@case("live.ends", "B3-B4/E3", "No program, status or signal after a valid line, 10s expiry and absence of audit")
def ends(c: Context) -> None:
    s = State(c)
    with serving(s) as srv:
        for pgm in (None, says(line("accept", None), post="exit 8"), script("kill -TERM $$"),
                    says(line("reject", None), post="kill -KILL $$"), script("exec /usr/bin/sleep 20")):
            s.program(pgm)
            srv.ask(expected=500, code="internal")
    s.inspect()
    same([e["why"] for e in srv.events("checker")], ["missing", "status", "signal", "signal", "time"], "B4 ends")


@case("live.sandbox", "B3-B4", "Program receives only input, empty stdin, documented limits and environment; no host sentinel or network interfaces")
def sandbox(c: Context) -> None:
    s = State(c)
    marker = c.home / "only-on-host"
    marker.write_text("marker")
    # Query sandbox settings only. No host connection, process fan-out or memory pressure.
    s.program(f'''#!/usr/bin/python3 -IB
import json, os, resource, socket, sys
limits = [resource.getrlimit(i)[0] for i in (resource.RLIMIT_CPU, resource.RLIMIT_AS, resource.RLIMIT_NPROC, resource.RLIMIT_STACK, resource.RLIMIT_FSIZE, resource.RLIMIT_CORE)]
settings = [os.getenv(k) for k in ("LC_ALL", "LEAN_ABORT_ON_PANIC", "LEAN_NUM_THREADS", "U10_GUEST_MARKER")]
result = [limits, settings, os.getcwd(), os.path.exists({str(marker)!r}), sorted(name for _, name in socket.if_nameindex()), sys.stdin.buffer.read().hex(), open("/input", "rb").read().hex()]
print(json.dumps(dict(output=result, verdict="accept"), separators=(",", ":")))
'''.encode())
    want = s.bundles[0].reply(BODY, [[10, 4*1024**3, 16, 268435456, 0, 1], ["C", "1", "1", None],
                                    "/", False, ["lo"], "", BODY.hex()])
    with serving(s) as srv:
        same(srv.ask(), want, "B3 effective guest settings")
        s.expect(DEFAULT, BODY, want)
    s.inspect()


@case("live.no-sandbox", "B3-B4", "A sandbox startup failure is not a checker exit or an answer")
def unusable(c: Context) -> None:
    s = State(c)
    s.program(GOOD)
    shim = c.home / "sandbox-shim"
    shim.mkdir()
    (shim / "bwrap").write_bytes(script("echo 'bwrap: test setup failed' >&2; exit 1"))
    (shim / "bwrap").chmod(0o755)
    with serving(s, env={"PATH": str(shim) + ":" + os.environ["PATH"]}) as srv:
        srv.ask(expected=500, code="internal")
    s.inspect()
    same([e["why"] for e in srv.events("checker")], ["sandbox"], "B4 sandbox")


def hold(srv: Server) -> socket.socket:
    sock = srv.connect()
    try:
        sock.sendall(_req(DEFAULT.encode(), method=b"POST", length=len(BODY), expect=True))
        same(sock.recv(len(CONTINUE), socket.MSG_WAITALL), CONTINUE, "head reserved check slot")
        return sock
    except Exception:
        sock.close()
        raise


@case("live.rooms", "E1/U7 B5,C2,C7", "Two heads occupy workers before body, third refused, a finished or abandoned head gives back its place")
def rooms(c: Context) -> None:
    s = State(c)
    s.program(says(line("accept", "s"*(CAP-2))))
    with serving(s) as srv, hold(srv) as one, hold(srv) as two:
        srv.ask(expected=503, code="busy")
        srv.ask(DEFAULT + "&bad=+", BODY, 400, "malformed")
        srv.ask(DEFAULT + "&extra=y", BODY, 503, "busy")
        srv.ask(DEFAULT, BODY, 401, "unauthorized", key=BAD_TOKEN)
        one.sendall(BODY)
        require(one.recv(1), "first reply absent")
        # The peer has not drained that reply. A new head still gets the slot.
        with hold(srv):
            srv.ask(expected=503, code="busy")
        two.sendall(BODY)
        require(two.recv(1), "second reply absent")
        with hold(srv), hold(srv):
            srv.ask(expected=503, code="busy")
        for _ in range(2):
            s.expect(DEFAULT, BODY, s.bundles[0].reply(BODY, "s"*(CAP-2)))
    s.inspect()


@case("live.disconnected", "E5", "Losing the peer after its complete request does not lose the record")
def disconnect(c: Context) -> None:
    s = State(c)
    s.program(says(line("accept", None), "/usr/bin/sleep .15"))
    with serving(s) as srv:
        with hold(srv) as sock:
            sock.sendall(BODY)
        until(lambda: srv.events("request"), "check after disconnection")
        s.expect(DEFAULT, BODY, s.bundles[0].reply(BODY, None))
    s.inspect()


def in_progress(s: State) -> list[Any]:
    return [f for f in (s.root / "runs").glob("*/input") if f.is_file()]


@case("live.stop", "D5/E5/U7 C9", "Stop during a program returns busy, leaves no record, next service starts cleanly")
def stop(c: Context) -> None:
    s = State(c)
    s.program(script("exec /usr/bin/sleep 18"))
    with ThreadPoolExecutor(1) as pool, serving(s) as srv:
        pending = pool.submit(srv.ask, DEFAULT, BODY, 503, "busy")
        until(lambda: in_progress(s), "program directory")
        srv.proc.send_signal(signal.SIGTERM)
        pending.result(timeout=35)
    s.inspect()
    s.program(GOOD)
    with serving(s) as srv:
        require(not in_progress(s), "stale run after restart")
        want = s.bundles[0].reply(BODY, None)
        same(srv.ask(), want, "new service")
        s.expect(DEFAULT, BODY, want)
    s.inspect()


@case("live.fresh", "D5/U7 C9", "Fresh state with no old runs directory must start both workers")
def fresh(c: Context) -> str:
    s = State(c)
    s.program(GOOD)
    for _ in range(10):
        runs = s.root / "runs"
        # A previous clean service may keep the turn file. No stale runs in this case.
        (runs / "turn").unlink(missing_ok=True)
        runs.rmdir()
        with serving(s) as srv:
            same(srv.ask(), s.bundles[0].reply(BODY, None), "fresh state")
            s.expect(DEFAULT, BODY, s.bundles[0].reply(BODY, None))
    s.inspect()
    return "starts=10"


@case("live.foreign", "F1/F3/U8 C1", "An export on disk, even when named by an answer of another caller, is not a grant")
def foreign(c: Context) -> None:
    from TestsU10.common import path_for
    from TestsU10.records import FOREIGN_EXPORT
    from TestsU10.fixture import Bundle, manifest
    x = b"X of a different caller"
    s = State(c, [Bundle.make(manifest(x), x)], foreign=True)
    files = [FOREIGN_EXPORT, b"export with no authority event"]
    for data in files:
        file = path_for(s.root / "certificates", sha(data))
        file.parent.mkdir(exist_ok=True, parents=True)
        file.write_bytes(data)
        file.chmod(0o600)
    with serving(s) as srv:
        same(srv.get(s.bundles[0].ref["path"]), s.bundles[0].archive, "shared library archive")
        for data in files:
            path = "/v1/bundles/" + sha(data)
            srv.get(path, 404)
            srv.get(path + "/pieces/" + sha(x), 404)
    s.inspect()


@case("live.workers", "D5/E1", "A dead worker loses its place permanently; no worker remains means busy until restart")
def workers(c: Context) -> None:
    from TestsU10.service import descendants
    s = State(c)
    s.program(GOOD)
    extra_place: list[str] = []
    with serving(s) as srv:
        pids = until(lambda: ps if len(ps := descendants(srv, "--worker")) == 2 else None, "two workers")
        for i, pid in enumerate(pids):
            require(pid in descendants(srv, "--worker"), "worker identity")
            os.kill(pid, signal.SIGKILL)
            # The parent may first learn of the loss on use of the pipe.
            until(lambda pid=pid: pid not in descendants(srv, "--worker"), "worker exit")
            for _ in range(3):
                if len(srv.events("worker")) > i:
                    break
                h = http.client.HTTPConnection("127.0.0.1", srv.port, timeout=10)
                try:
                    h.request("POST", DEFAULT, BODY, {"Authorization": "Bearer " + TOKEN.decode()})
                    response = h.getresponse()
                    result = json.loads(response.read())
                    if response.status == 200:
                        same(result, s.bundles[0].reply(BODY, None), "remaining worker")
                        s.expect(DEFAULT, BODY, result)
                finally:
                    h.close()
            until(lambda i=i: len(srv.events("worker")) == i+1, "worker loss event")
            same(len(descendants(srv, "--worker")), 1-i, "no replacement worker")
            if i == 0:
                with hold(srv):
                    h = http.client.HTTPConnection("127.0.0.1", srv.port, timeout=10)
                    try:
                        h.request("POST", DEFAULT, BODY, {"Authorization": "Bearer " + TOKEN.decode()})
                        r = h.getresponse()
                        result = json.loads(r.read())
                        if r.status == 200:
                            s.expect(DEFAULT, BODY, s.bundles[0].reply(BODY, None))
                        if r.status != 503 or result.get("error") != "busy" or r.getheader("retry-after") != "1":
                            extra_place.append(f"after one loss + one held head: status {r.status}, {str(result)[:165]}")
                    finally:
                        h.close()
        srv.ask(expected=503, code="busy")
    s.inspect()
    with serving(s) as srv, hold(srv), hold(srv):
        srv.ask(expected=503, code="busy")
    require(not extra_place, "D5 + E1 " + str(extra_place))


@case("live.options", "D3/U7 C9", "Negative, repeated or above-120 certificate budgets are not server invocations")
def options(c: Context) -> None:
    s = State(c)
    for suffix in (("-1",), ("121",), ("0", "--certificate-seconds", "5"), ("x",)):
        args = [c.fvapi, "serve", "--state", s.root, "--certificate-seconds", *suffix]
        p = subprocess.run(args, capture_output=True, timeout=10)
        same(p.returncode, 2, "invalid budget")
    s.inspect()


@case("live.profile", "D2-D4/E6", "Mismatched helper --release disables certificates until restart, not normal compiled checks")
def bad_profile(c: Context) -> None:
    from dataclasses import replace
    from TestsU9.tools import stage_bin
    # U9 A1 fixes a caller's environment only. D2 binds the worker's helper reply.
    bad_root = c.home / "empty-sysroot"
    bad_root.mkdir()
    exe, _ = stage_bin(c.home, c.fvapi)
    helper = exe.with_name("fvapi-digest")
    log = c.home / "helper-events"
    helper.write_bytes(script(f"""if [[ $1 == --release ]]; then
    echo release >> '{log}'
    echo '{bad_root}'
else
    echo other >> '{log}'
    exit 2
fi"""))
    helper.chmod(0o755)
    s = State(replace(c, fvapi=exe, helper=helper))
    s.program(GOOD)
    with serving(s, 30) as srv:
        reports = until(lambda: items if len(items := srv.events("certificates")) >= 2 else None, "unusable profile", 240)
        same(len(reports), 2, "one report per worker")
        before = log.read_text().splitlines() if log.is_file() else []
        for data in (b"null", b"false"):
            answer = s.bundles[0].reply(data, None)
            same(srv.ask(data=data), answer, "unusable profile fallback")
            s.expect(DEFAULT, data, answer)
    s.inspect()
    after = log.read_text().splitlines() if log.is_file() else []
    events = srv.events("certificate")
    require(all(e["usable"] is False and e["causes"] for e in reports),
            f"D2 startup reports {reports}; helper at startup={before}, at stop={after}; events={events}")
    same(len(events), 2, "no silent fallback with positive budget")
    require(all(e["why"] != "refused" and "causes" in e for e in events), "failure of installation is not refusal")


@case("live.rotate", "E1-E3/U7 A4,C6", "An accepted head retains its actor through key replacement; the next request reads a fresh grant")
def rotate(c: Context) -> None:
    from TestsU8.cases_c import _keyfile
    s = State(c)
    s.program(GOOD)
    replacement = b"fvapi_" + b"9"*12 + b"_" + b"8"*64
    with serving(s) as srv, hold(srv) as accepted:
        temp = s.root / "replacement"
        temp.write_bytes(_keyfile(replacement))
        temp.chmod(0o600)
        os.replace(temp, s.root / "keys.json")
        accepted.sendall(BODY)
        resp = http.client.HTTPResponse(accepted)
        resp.begin()
        answer = s.bundles[0].reply(BODY, None)
        same(srv.reply(resp, 200), answer, "accepted before replacement")
        s.expect(DEFAULT, BODY, answer)
        srv.ask(expected=401, code="unauthorized")
        same(srv.ask("/v1/me", b"", method="GET", key=replacement), {"caller_id": "a"*32}, "same caller after replacement")
    s.inspect()


@case("live.deadline", "E5/U7 C4", "The 40s budget at N=0 expires before submission even if the checker already finished")
def expired(c: Context) -> None:
    import time
    s = State(c)
    s.program(says(line("accept", None), "/usr/bin/sleep .5"))
    with ThreadPoolExecutor(1) as pool, serving(s) as srv:
        pending = pool.submit(srv.ask, DEFAULT, BODY, 503, "busy")
        until(lambda: in_progress(s), "program directory")
        # Only this test's origin stops. The already-dispatched worker finishes in time.
        srv.proc.send_signal(signal.SIGSTOP)
        try:
            time.sleep(41)  # E5 is an absolute 10 + N + 30 seconds, not an idle timer.
        finally:
            srv.proc.send_signal(signal.SIGCONT)
        pending.result(timeout=20)
    s.inspect()


def no_workers(srv: Server) -> None:
    import select
    import time
    from pathlib import Path

    def ids() -> list[list[str]]:
        if not srv.worker_log.exists():
            return []
        return [row.split() for row in srv.worker_log.read_text().split("\n")[:-1]]

    workers = until(lambda: rows if len(rows := ids()) >= 2 else None, "D5 two workers observed")
    same(len(workers), 2, "D5 workers before service exit")
    deadline = time.monotonic() + 10
    stale = []
    for pid_text, start in workers:
        try:
            fd = os.pidfd_open(int(pid_text))
        except ProcessLookupError:
            continue
        try:
            try:
                fields = Path(f"/proc/{pid_text}/stat").read_text().split()
            except (FileNotFoundError, ProcessLookupError):
                continue
            if fields[21] != start:
                continue
            watch = select.poll()
            watch.register(fd, select.POLLIN)
            if not watch.poll(max(0, int(1000*(deadline-time.monotonic())))):
                stale.append(pid_text)
                # Only a worker launched by our shim, with this exact birth time.
                try:
                    signal.pidfd_send_signal(fd, signal.SIGKILL)
                except ProcessLookupError:
                    pass
        finally:
            os.close(fd)
    require(not stale, f"D5 workers still alive 10s after origin exit: {stale}")


@case("live.killed-origin", "D5", "Killing the origin during preflight or an order leaves no workers or committed answer")
def killed_origin(c: Context) -> None:
    from TestsU10.service import descendants
    s = State(c)
    s.program(says(line("accept", None), "/usr/bin/sleep .5"))
    for active in (False, True):
        srv = Server(s, 0 if active else 120, None, track=True)
        try:
            srv.start()
            until(lambda srv=srv: len(descendants(srv, "--worker")) == 2, "D5 idle workers")
            if active:
                with hold(srv) as sock:
                    sock.sendall(BODY)
                    until(lambda: in_progress(s), "order taken")
                    srv.proc.kill()
            else:
                require(not srv.events("certificates"), "preflight already ended")
                srv.proc.kill()
            same(srv.proc.wait(timeout=10), -signal.SIGKILL, "killed origin")
        finally:
            if srv.proc.poll() is None:
                srv.proc.kill()
                srv.proc.wait(timeout=10)
            no_workers(srv)
        s.inspect()
    with serving(s):
        require(not in_progress(s), "uncollected order on restart")


@case("live.failed-start", "D5/U7 C9", "A failed listen after worker launch cuts preflight short and ends both workers")
def failed_start(c: Context) -> None:
    s = State(c)
    with socket.socket() as occupied:
        occupied.bind(("127.0.0.1", 0))
        occupied.listen(1)
        srv = Server(s, 120, None, port=occupied.getsockname()[1], track=True)
        try:
            same(srv.proc.wait(timeout=35), 70, "port in use")
            require(not srv.ready.exists(), "ready after failed start")
            require(srv.events("failed"), "failed start needs an event")
        finally:
            if srv.proc.poll() is None:
                srv.proc.kill()
                srv.proc.wait(timeout=10)
            no_workers(srv)
    s.inspect()
