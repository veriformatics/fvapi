"""Opt-in real Lean, comparator, kernels, workers and certificates."""
from __future__ import annotations

import fcntl
import os
import signal
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Any

from TestsU9.cases_real import _lean_prefix, _run_real_comparator
from TestsU9.tools import load_shipped_profile
from TestsU10.client import pass_record
from TestsU10.common import (AXIOMS, COMPILED, FAILED, KERNEL, MAX_INT, Context, J, canon, case, path_for,
                            require, same, sha, until)
from TestsU10.fixture import Bundle, chunks, manifest
from TestsU10.kit import build_program, line
from TestsU10.records import State
from TestsU10.route import says
from TestsU10.service import DEFAULT, Server, log_answer, serving
from TestsU10.standin import VERIFY, Mock
from TestsU10.maker import alter, ask, independent, make_export, package_of


@case("real.statement", "A4/C1-C4", "Independent elaboration of exact S: both checker forms, chunk orientation, boundaries, scalars, output and verdict")
def statements(c: Context) -> str:
    doc: Any = {"A": [True, False, None, 0, MAX_INT, -1, -MAX_INT], "💡": "\x00ö\u2028"}
    sample = canon(doc)
    cases = [("echo", b"null", "accept", None), ("raw", b"", "reject", 0),
             ("raw", b"\x01\xff\x00\x9a", "reject", 4), ("echo", sample, "accept", doc),
             ("echo", b" "*1023 + b"0", "accept", 0), ("echo", b" "*1020 + b"false", "accept", False),
             ("echo", b" "*1022 + b'"\\uD83E\\uDD8A"', "accept", "🦊"),
             ("echo", b" "*2047 + b"[-0]", "reject", None)]
    for i, (name, data, v, out) in enumerate(cases):
        run = c.home / str(i)
        checker = "Synthetic." + name
        third = ask(c, run, data, v, out, checker=checker)
        independent(c, run, data, v, out, checker, run / "export", third["permitted_axioms"])
        if i == 0:
            # The checker returns the very same value on these distinct JSON texts.
            wrong = c.home / "wrong"
            wrong.mkdir()
            independent(c, wrong, data + b" ", v, out, checker, run/"export", third["permitted_axioms"], matches=False)
        other = ask(c, c.home / f"caller{i}", data, v, out, checker=checker, cert=run/"export")
        same(other, third, "C2 caller and service records")
    return f"statements={len(cases)}"


@case("real.identity", "C1-C2", "Reject wrong kit, literal constants, recursor, unsafe or partial definitions and malformed checker identities")
def identity(c: Context) -> None:
    source = make_export(c)
    for i, (decl, kind) in enumerate([("FvapiKit.check", "value"), ("FvapiKit.step", "value"),
                                      ("String.ofList", "value"), ("Nat.sub", "value"), ("List.rec", "recursor"),
                                      ("Synthetic.echo", "unsafe"), ("Synthetic.echo", "partial")]):
        f = c.home / f"X{i}"
        f.write_bytes(alter(source.read_bytes(), decl, kind))
        ask(c, c.home / f"changed{i}", b"true", "accept", True, export=f, failure="challenge_failed")
    for i, checker in enumerate(["Synthetic.claim1", "Synthetic.unknown", "FvapiKit.step", "Synthetic.scheme", "FvapiCertificate.ours"]):
        x = source if i < 3 else make_export(c, checker)
        ask(c, c.home / f"name{i}", b"true", "accept", True, checker=checker, export=x,
            failure="name_taken" if checker.startswith("FvapiCertificate.") else "challenge_failed")


@case("real.axioms", "C1-C4/U9 D3,D4", "A declared Init axiom may be permitted; omit it or offer a checker-private axiom: comparator must refuse")
def axioms(c: Context) -> None:
    for checker, declared in [("Synthetic.permitted", "Classical.choice"), ("Synthetic.forged", "Synthetic.externalWord")]:
        path = c.home / checker
        offered = AXIOMS + ["Synthetic.externalWord", "Synthetic.unknown"]
        third = ask(c, path, b"?", "accept", None, checker=checker, axioms=offered)
        require("Synthetic.externalWord" not in third["permitted_axioms"], "entry axiom was offered")
        same(declared in third["permitted_axioms"], checker.endswith("permitted"), "Init axiom")
        for i, permit in enumerate([offered, ["propext"], []]):
            run = c.home / f"{checker}-{i}"
            record = ask(c, run, b"?", "accept", None, checker=checker, axioms=permit, cert=path/"export")
            require(set(record["permitted_axioms"]) <= set(permit) & set(AXIOMS), "C2 caller axiom intersection")
            rc, out, err = _run_real_comparator(_lean_prefix(), run, run/"challenge.json", run/"challenge", path/"export")
            if i == 0 and checker.endswith("permitted"):
                same(rc, 0, "caller expressly permits the Init axiom: " + err[:200])
            else:
                require(rc != 0 and "illegal axiom" in (out+err).lower(), f"expected forbidden_axiom: rc={rc} {(out+err)[:270]}")


def live_entry(c: Context, checker: str = "Synthetic.echo") -> tuple[State, Bundle]:
    x = make_export(c, checker).read_bytes()
    b = Bundle.make(manifest(x, checker=checker), x)
    s = State(c, [b])
    s.program(build_program(package_of(c), "echo") if checker == "Synthetic.echo" else says(line("reject", 0)))
    return s, b


def available(srv: Server) -> None:
    logs = until(lambda: events if len(events := srv.events("certificates")) >= 2 else None,
                 "D2 two worker reports", 550)
    same(len(logs), 2, "two workers")
    for e in logs:
        same((e["usable"], e["causes"]), (True, []), "real profile and installation")


def certified(srv: Server, bundle: Bundle, data: bytes, output: Any, verdict: str = "accept") -> tuple[J, bytes]:
    reply = srv.ask(data=data)
    v = reply["verification"]
    same(v["status"], KERNEL, f"real certification: {srv.events('certificate')[-2:]}")
    digest = v["certificate"]["export_sha256"]
    same(reply, bundle.reply(data, output, verdict, KERNEL, digest), "E4 certificate answer")
    srv.state.expect(DEFAULT, data, reply)
    path = path_for(srv.state.root / "certificates", digest)
    cert = path.read_bytes()
    same(sha(cert), digest, "F2 certificate at its digest")
    same(path.stat().st_mode & 0o777, 0o600, "F2 certificate permissions")
    same(srv.get(v["certificate"]["path"]), cert, "F3 certificate owner")
    return reply, cert


@case("real.owner", "C2/D1-D4/E3-E6/F1-F4", "Real worker pair, exact offer, no pieces of C, right hash and owner, no replacing damaged exports")
def owner(c: Context) -> None:
    s, b = live_entry(c)
    data = b" "*1022 + b'"\\uD83E\\uDD8A"'
    with serving(s, 120) as srv:
        available(srv)
        result, cert = certified(srv, b, data, "🦊")
        v = result["verification"]["certificate"]
        url = v["path"]
        path = path_for(s.root / "certificates", v["export_sha256"])
        same(srv.get(b.ref["path"]), b.archive, "archive intact")
        for piece in chunks(b.export):
            same(srv.get(b.ref["path"] + "/pieces/" + sha(piece)), piece, "archive offers pieces of X")
            srv.get(url + "/pieces/" + sha(piece), 404)
        srv.get(url + "/pieces/" + sha(cert), 404)
        for wrong in [b"", cert[:-1], b"!" + cert[1:], cert+b"!", b" "*((1<<24)+1)]:
            path.write_bytes(wrong)
            srv.get(url, 500)
        path.unlink()
        srv.get(url, 500)
        elsewhere = c.home / "other"
        elsewhere.write_bytes(cert)
        path.symlink_to(elsewhere)
        srv.get(url, 500)
        path.unlink()
        path.write_bytes(cert+b"!")
        path.chmod(0o600)
        answer = srv.ask(data=data)
        same(answer, b.reply(data, "🦊"), "F2 damaged copy: no certificate")
        s.expect(DEFAULT, data, answer)
        same(path.read_bytes(), cert+b"!", "F2 existing file must not be replaced")
        path.write_bytes(cert)
        same(srv.get(url), cert, "repaired certificate")
    s.inspect()
    same([e["what"] for e in srv.events("damaged")], ["certificate"]*7, "F3 damage events")
    require(any("certificate_damaged" in e["causes"] for e in srv.events("certificate")),
            f"F2 missing cause: {srv.events('certificate')}")
    log_answer(srv.events("request")[0], KERNEL, len(data))
    path.unlink()
    with serving(s) as srv:
        srv.get(url, 500)
    s.inspect()


@case("real.liar", "D4/E3-E4/E6", "Wrong compiled output or verdict is failed with alarm, not reject or fallback; retain both")
def liar(c: Context) -> None:
    s, b = live_entry(c)
    with serving(s, 120) as srv:
        available(srv)
        for verdict, output in [("reject", 17), ("accept", 18)]:
            s.program(says(line(verdict, output)))
            answer = b.reply(b"17", output, verdict, FAILED)
            got = srv.ask(data=b"17")
            same(got["verification"], answer["verification"], f"D4 {verdict} events={srv.events('certificate')}")
            same(got, answer, "D4 program and definition disagree")
            s.expect(DEFAULT, b"17", answer)
    s.inspect()
    events = srv.events("certificate")
    same(len(events), 2, "D4 alarm once per lie")
    for e in events:
        require(e["why"] == "refused" and "kernel_rejected" in e["causes"], f"refusal event {e}")
    for e in srv.events("request"):
        log_answer(e, FAILED, 2)


@case("real.deadline", "D2-D4/E3/E6", "Budget expiry while waiting on the certificate turn retains a compiled result and reports a fallback")
def deadline(c: Context) -> None:
    s = State(c)
    s.program(says(line("accept", None)))
    with serving(s, 1) as srv, (s.root / "runs" / "turn").open("a") as turn:
        fcntl.flock(turn, fcntl.LOCK_EX)
        answer = s.bundles[0].reply(b"null", None)
        same(srv.ask(data=b"null"), answer, "D3 expiry")
        s.expect(DEFAULT, b"null", answer)
    s.inspect()
    event, = srv.events("certificate")
    require(event.get("why") and event["why"] != "refused" and "causes" in event, "D4 silent timeout or false refusal")
    log_answer(srv.events("request")[0], COMPILED, 4)


def certifiers(srv: Server) -> set[int]:
    from TestsU10.service import descendants
    # A child between fork and exec shows its parent's argv. Only the original
    # process persists across samples, and the child is not a separate turn.
    candidates = set(descendants(srv, "--certify"))
    if not candidates:
        return set()
    time.sleep(.035)
    found = set()
    for pid in candidates.intersection(descendants(srv, "--certify")):
        try:
            headers = Path(f"/proc/{pid}/status").read_text().splitlines()
            parent = int(next(row for row in headers if row.startswith("PPid:")).split()[1])
        except (FileNotFoundError, ProcessLookupError):
            continue
        if parent not in candidates:
            found.add(pid)
    return found


@case("real.turn", "D3-D5/E1/E3", "Two real checkers wait on the same turn, only one certifier runs at once, third check is busy")
def pair(c: Context) -> None:
    from TestsU10.route import in_progress, script
    s, b = live_entry(c, "Synthetic.raw")
    s.program(script("printf '{\"output\":%s,\"verdict\":\"reject\"}\\n' \"$(/usr/bin/wc -c < /input)\""))
    inputs = [b"\x00\xff", b"\x01\x02\x03"]
    with serving(s, 120) as srv, ThreadPoolExecutor(2) as pool:
        available(srv)
        with (s.root / "runs" / "turn").open("a") as turn:
            fcntl.flock(turn, fcntl.LOCK_EX)
            replies = [pool.submit(srv.ask, DEFAULT, data) for data in inputs]
            until(lambda: len(in_progress(s)) == 2, "both worker directories")
            srv.ask(expected=503, code="busy")
            require(not certifiers(srv), "certifier bypassed held turn")
        seen: set[int] = set()
        while not all(f.done() for f in replies):
            active = certifiers(srv)
            require(len(active) <= 1, "overlapping certificates")
            seen.update(active)
            time.sleep(.04)
        for data, future in zip(inputs, replies, strict=True):
            answer = future.result()
            v = answer["verification"]
            same(v["status"], KERNEL, f"pair: {srv.events('certificate')}")
            cert = v["certificate"]
            same(answer, b.reply(data, len(data), "reject", KERNEL, cert["export_sha256"]), "raw bytes answer")
            same(sha(srv.get(cert["path"])), cert["export_sha256"], "raw export")
            s.expect(DEFAULT, data, answer)
        same(len(seen), 2, "one certificate per run")
    s.inspect()


@case("real.killed", "D3-D5/E3", "Killing the certifier preserves the compiled result, releases the turn, and leaves the worker usable")
def killed(c: Context) -> None:
    from TestsU10.service import descendants
    s, b = live_entry(c)
    with serving(s, 120) as srv, ThreadPoolExecutor(1) as pool:
        available(srv)
        pending = pool.submit(srv.ask, DEFAULT, b"false")
        pid, = until(lambda: certifiers(srv), "in-flight certifier", 30)
        os.kill(pid, signal.SIGKILL)
        answer = pending.result(timeout=140)
        same(answer, b.reply(b"false", False), "D4 killed maker")
        s.expect(DEFAULT, b"false", answer)
        event, = until(lambda: srv.events("certificate"), "killed certificate event")
        require(event["why"] != "refused", "D4 false alarm")
        same(len(descendants(srv, "--worker")), 2, "killing a certificate did not kill a worker")
        certified(srv, b, b"false", False)
    s.inspect()


@case("real.client", "C1-C4/G3-G5", "Caller checks true certificate with six kernels; different bytes, verdict, output or checker cannot pass")
def caller(c: Context) -> None:
    from TestsU10.client import rejected
    run = c.home / "certificate"
    data = b'[null,"x",-1]'
    output = [None, "x", -1]
    obj = ask(c, run, data, "accept", output)
    cert = (run / "export").read_bytes()
    export = make_export(c).read_bytes()
    with Mock(c, real=True) as m:
        m.env["FVAPI_LEAN_SYSROOT"] = str(_lean_prefix())
        m.stage(data=data, cert=cert, export=export, output=output)
        rc, record = m.invoke(VERIFY)
        same(rc, 0, f"real G3: {str(record.get('recheck', record))[:450]}")
        checker = {"declaration": "Synthetic.echo", "export_sha256": sha(export)}
        pass_record(record, m.wire, checker, cert, obj["permitted_axioms"], load_shipped_profile())
        m.exchanged(gets=m.all_gets())
        for field in ("input", "verdict", "output", "checker"):
            spec = "Synthetic.raw" if field == "checker" else "Synthetic.echo"
            x = make_export(c, spec).read_bytes()
            m.stage(data=data + b" " if field == "input" else data, verdict="reject" if field == "verdict" else "accept",
                    output=output + [None] if field == "output" else output, doc=manifest(x, checker=spec), export=x, cert=cert)
            try:
                rejected(m.invoke(VERIFY), "challenge_mismatch")
                m.exchanged(gets=m.all_gets())
            except AssertionError as exc:
                raise AssertionError(f"wrong {field}: {exc}") from exc
