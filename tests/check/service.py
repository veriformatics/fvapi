#!/usr/bin/env python3
"""A checker of the running service asked about bytes, its certificates held against them here (contract
docs/contracts/U10-check.md B, D-F, I): the entries of tests/check, the service on this machine behind the pinned proxy, the
client's own command.

usage: service.py FVAPI CADDY [STEP ...]
"""

from __future__ import annotations

import json
import os
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
import time
from collections import Counter
from collections.abc import Callable
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parent))
import entries  # noqa: E402 - it knows where the others lie
from entries import Stock, document  # noqa: E402

import bundles  # noqa: E402
import live  # noqa: E402
import proxy  # noqa: E402
import real  # noqa: E402

check = live.check
KEY = entries.TOKEN.decode()
NULL = '{"output":null,"verdict":"accept"}'


@dataclass
class Scene:
    """One run of the service over a state of its own."""

    shop: entries.Shop
    work: Path
    state: Path
    stocks: dict[str, Stock]
    service: live.Service
    setting: dict[str, str]  # the client's
    kept: list[tuple[Any, ...]] = field(default_factory=list)  # what has to be on record: answers …
    refused: list[tuple[Any, ...]] = field(default_factory=list)  # … + refusals
    certificate: str = ""

    def ask(self, method: str, target: str, body: bytes = b"", key: str | None = KEY) -> live.Reply:
        line = live.Line(self.service.port, timeout=200)
        try:
            return line.ask(method, target, key, body)
        finally:
            line.close()

    def check(self, spec: str, data: bytes) -> live.Reply:
        """One question past the client."""
        stock = self.stocks[spec]
        reply = self.ask("POST", f"/v1/check/{stock.id}?spec={spec}&revision=1", data)
        if reply.status == 200:
            self.keep(stock, data, reply.value)
        return reply

    def told(self, spec: str, data: bytes, *more: str) -> real.Told:
        """One question by the client's command."""
        with tempfile.NamedTemporaryFile(dir=self.work) as file:
            file.write(data)
            file.flush()
            told = self.shop.bench.ask("check", self.stocks[spec].id, file.name, "--spec", spec, "--revision", "1", *more,
                                       **self.setting)
        if "verdict" in told.value:
            self.keep(self.stocks[spec], data, told.value)
        return told

    def keep(self, stock: Stock, data: bytes, value: dict[str, Any]) -> None:
        word = value["verification"]
        self.kept.append((stock.id, stock.spec, bundles.sha256(data), value["verdict"], entries.canonical(value["output"]),
                          value["coverage"], word["status"], word.get("certificate", {}).get("export_sha256")))

    @contextmanager
    def heard(self, *names: str) -> Any:
        """The events of these names that come while the block runs."""
        many = len(self.service.events())
        found: list[dict[str, Any]] = []
        yield found
        found += [event for event in live.still(self.service.events)[many:] if event["event"] in names]


def processes(text: str) -> list[tuple[int, list[str]]]:
    """Those one of whose arguments has this text in it."""
    found = []
    for at in Path("/proc").iterdir():
        try:
            argv = (at / "cmdline").read_bytes().decode(errors="replace").split("\0")[:-1] if at.name.isdigit() else []
        except OSError:
            continue
        if any(text in one for one in argv):
            found.append((int(at.name), argv))
    return found


def until(what: Callable[[], Any], seconds: float) -> Any:
    end = time.monotonic() + seconds
    while not (found := what()) and time.monotonic() < end:
        time.sleep(0.01)
    return found


def member(value: Any, *path: str) -> Any:
    for name in path:
        value = value.get(name) if isinstance(value, dict) else None
    return value


# --- Answers + their certificates ---


def borders() -> bytes:
    """A document at whose chunks' ends the reader is in another state each time."""
    texts: list[tuple[bytes, int]] = [
        (b'"ab"', 2), (b'"\\n"', 2), (b'"\\u00e9"', 4), (b'"\\ud83d\\ude00"', 7), (b'"\\ud83d\\ude00"', 8), (b'"\\ud83d\\ude00"', 11),
        ('"\u20ac"'.encode(), 2), ('"\u20ac"'.encode(), 3), ('"\U0001f600"'.encode(), 2), ('"\ud7ff"'.encode(), 2), (b"123", 2),
        (b"-5", 1), (b"0", 1), (b"true", 2), (b"null", 3), (b"false", 4), (b"[]", 2), (b"[ ]", 1), (b"[1,2]", 3), (b'{"a":1}', 1),
        (b'{"a":1,"b":2}', 7), (b'{"a":1}', 4), (b'{"a":1}', 5)]
    out = b'{"pad":['
    for text, before in texts:
        # A text of its own fills the chunk up to the border's place in the next one.
        fill = -(len(out) + 3 + before) % 1024
        out += b'"' + b"x" * fill + b'",' + text + b","
    out += b'0],"rows":[{"weights":[]}]}'
    return out


def nested(levels: int) -> Any:
    return [nested(levels - 1)] if levels else None


def answers(scene: Scene) -> None:
    """Each answer's certificate holds here against the very bytes that were sent: comparator + all six kernels."""
    runs = [
        ("accept", "balance", document([[1, 2, -3], [5, -5]]), "accept", {"rows": 2}),
        ("reject", "balance", document([[1]]), "reject", None),
        ("no document", "balance", b"[1,", "reject", None),
        ("nothing", "balance", b"", "reject", None),
        ("another state at each border", "balance", borders(), "accept", {"rows": 1}),
        ("raw bytes", "raw", b"a", "accept", None),
        ("an odd output", "raw", b"b", "reject", {"": -9007199254740991, "a": '\0"\x7f\uffff\U0010ffff'}),
        ("31 levels", "raw", b"c", "accept", nested(31)),
        ("with Std", "wide", b'"aab"', "accept", 3),
        ("types within types", "wide", b"[1,[2,3],4]", "accept", 10),
        ("a part of the claim", "partial", document([[0]]), "accept", {"rows": 1}),
    ]
    with ThreadPoolExecutor(2) as pool:
        for (label, spec, data, verdict, output), told in zip(
                runs, pool.map(lambda run: scene.told(run[1], run[2], "--verify"), runs), strict=True):
            stock, value = scene.stocks[spec], told.value
            coverage = stock.made.own["checker"]["coverage"]
            name = member(value, "verification", "certificate", "export_sha256")
            seen = {
                "exit": (told.code, 7 if coverage == "partial" else 0 if verdict == "accept" else 4),
                "verdict": (value.get("verdict"), verdict),
                "output": (value.get("output", "none"), output),
                "input": (value.get("input_sha256"), bundles.sha256(data)),
                "entry": ([value.get("entry"), value.get("revision"), value.get("coverage")], [stock.id, 1, coverage]),
                "archive": (member(value, "bundle", "sha256"), stock.name),
                "status": (member(value, "verification", "status"), "kernel_certificate"),
                "re-check": ([member(value, "recheck", "verdict"), member(value, "recheck", "causes")], ["pass", []]),
                "kernels": (member(value, "recheck", "accepted_by"), real.KERNELS),
                "certificate": (member(value, "recheck", "export", "sha256"), name),
                "checker": (member(value, "recheck", "checker"), {"declaration": stock.made.own["checker"]["declaration"],
                                                                  "export_sha256": bundles.sha256(stock.made.export)}),
                "receipt": ([member(value, "recheck", "receipt", part) for part in
                             ("export_sha256", "input_sha256", "verdict", "output_sha256")],
                            [name, bundles.sha256(data), verdict, bundles.sha256(entries.canonical(output))]),
            }
            wrong = [f"{part}: {got!r}, not {want!r}" for part, (got, want) in seen.items() if got != want]
            check(f"answers: {label}", not wrong, (wrong, value, told.words[-600:]))
            print(f"answers: {label} {told.took:.1f} s, {member(value, 'recheck', 'export', 'bytes')} bytes", flush=True)
            if label == "accept":
                scene.certificate = name or ""


def largest(scene: Scene) -> None:
    """65,536 bytes get an answer; whether a certificate comes in time is measured, not promised."""
    data = document([[7, -7] * 40] * 60)
    data += b" " * (65536 - len(data))
    start = time.monotonic()
    reply = scene.check("balance", data)
    took = time.monotonic() - start
    status = member(reply.value, "verification", "status")
    check("largest: an answer", (reply.status, reply.value.get("verdict")) == (200, "accept"), reply.body)
    check("largest: no alarm", status in ("kernel_certificate", "compiled_evaluation"), reply.body)
    print(f"largest: {took:.1f} s, {status}", flush=True)
    check("one byte more", scene.ask("POST", "/v1/check/vf.balance?spec=balance&revision=1", data + b" ").status == 413)


def refusals(scene: Scene) -> None:
    good = document([[0]])
    for label, entry, query, status, code in [
        ("no such entry", "vf.nobody", "spec=balance&revision=1", 404, "unknown_entry"),
        ("no entry's name", "Vf.Balance", "spec=balance&revision=1", 404, "unknown_entry"),
        ("another revision", "vf.balance", "spec=balance&revision=2", 409, "unknown_entry"),
        ("another specification", "vf.balance", "spec=other&revision=1", 409, "unknown_entry"),
        ("no checker", "vf.plain", "spec=plain&revision=1", 409, "no_checker"),
    ]:
        reply = scene.ask("POST", f"/v1/check/{entry}?{query}", good)
        check(f"refusals: {label}", (reply.status, reply.value.get("error")) == (status, code), (reply.status, reply.body))
        scene.refused.append((status, code, entry, query, bundles.sha256(good)))
    # Of these nothing stays.
    for label, query, status, code in [("no specification", "revision=1", 400, "malformed"),
                                       ("revision 0", "spec=balance&revision=0", 400, "malformed"),
                                       ("a third name", "spec=balance&revision=1&x=1", 400, "unknown_key")]:
        reply = scene.ask("POST", f"/v1/check/vf.balance?{query}", good)
        check(f"refusals: {label}", (reply.status, reply.value.get("error")) == (status, code), (reply.status, reply.body))
    check("refusals: no key", scene.ask("POST", "/v1/check/vf.balance?spec=balance&revision=1", good, key=None).status == 401)


def script(line: str, *before: str) -> str:
    return "\n".join(["#!/usr/bin/bash", *before, f"printf '%s\\n' '{line}'"]) + "\n"


def liar(scene: Scene) -> None:
    """A program that says otherwise than its checker's definition: `failed`, the founder's alarm."""
    good = document([[1, -1]])
    lies = [("another verdict", "balance", '{"output":null,"verdict":"reject"}', "kernel_rejected"),
            ("another output", "balance", '{"output":{"rows":2},"verdict":"accept"}', "kernel_rejected"),
            ("a compiler's word", "trusting", None, "forbidden_axiom"),
            ("an axiom of its own", "assumed", None, "forbidden_axiom")]
    for label, spec, line, cause in lies:
        if line is not None:
            entries.programmed(scene.state, scene.stocks[spec], script(line))
        with scene.heard("certificate") as events:
            told = scene.told(spec, good)
        check(f"liar: {label}", (told.code, member(told.value, "verification", "status")) == (1, "failed"), told)
        check(f"liar: {label}: the alarm", [(event["why"], cause in event["causes"]) for event in events] == [("refused", True)], events)
    told = scene.told("balance", good, "--verify")
    seen = [told.code, member(told.value, "verification", "status"), member(told.value, "recheck", "verdict"),
            member(told.value, "recheck", "causes")]
    check("liar: nothing to verify", seen == [1, "failed", "fail", ["no_certificate"]], told)
    entries.programmed(scene.state, scene.stocks["balance"])


# --- One certificate at a time, whatever happens to the one before ---


class Watch(threading.Thread):
    """Which runs have processes of a certificate at one time: what waits for its turn is none."""

    def __init__(self, state: Path) -> None:
        super().__init__(daemon=True)
        self.runs, self.over, self.most, self.seen = f"{state}/runs/", threading.Event(), 0, Counter[str]()
        self.crowd: list[dict[str, list[str]]] = []

    def now(self) -> dict[str, list[tuple[int, str]]]:
        found: dict[str, list[tuple[int, str]]] = {}
        for number, argv in processes(self.runs):
            name = Path(argv[0]).name
            # Those that wait for the turn; the sandbox of a checker's program, which needs none.
            if name not in ("timeout", "flock", "prlimit") and "/program" not in argv:
                run = next(one.split(self.runs)[1].split("/")[0] for one in argv if self.runs in one)
                if run != "turn":
                    found.setdefault(run, []).append((number, " ".join(argv)))
        return found

    def run(self) -> None:
        while not self.over.wait(0.02):
            found = self.now()
            self.most = max(self.most, len(found))
            if len(found) > 1:
                self.crowd.append({run[:4]: [f"{number} {text[:160]}" for number, text in many] for run, many in found.items()})
            for run in found.values():
                self.seen.update(Path(text.split(" ")[0]).name for _, text in run)

    def __enter__(self) -> Watch:
        self.start()
        return self

    def __exit__(self, *_: object) -> None:
        self.over.set()
        self.join()


def pair(scene: Scene) -> None:
    """Two checks at a time, one certificate at a time; a third check is sent away."""
    with Watch(scene.state) as watch, ThreadPoolExecutor(2) as pool:
        both = [pool.submit(scene.check, "balance", document([[n, -n]] * 100)) for n in (3, 4)]
        until(watch.now, 30)
        third = scene.check("balance", b"0")
        done = [one.result() for one in both]
    check("pair: the third", (third.status, third.value.get("error")) == (503, "busy"), third.body)
    check("pair: both", [member(one.value, "verification", "status") for one in done] == ["kernel_certificate"] * 2,
          [one.body for one in done])
    check("pair: one at a time", watch.most == 1, (len(watch.crowd), watch.crowd[:2]))
    print("pair:", dict(watch.seen), flush=True)


def killed(scene: Scene) -> None:
    """The certificate's process dies in the middle: the answer stands, the next certificate waits for what is left."""
    for stage in ("fvapi-digest", "lake", "nanoda_bin"):
        data = document([[len(stage), -len(stage)]] * 400)
        with scene.heard("certificate") as events, Watch(scene.state) as watch, ThreadPoolExecutor(1) as pool:
            one = pool.submit(scene.check, "balance", data)
            there = until(lambda stage=stage: [text for run in watch.now().values() for _, text in run if stage in text], 60)
            check(f"killed: {stage} was there", there)
            for number, argv in processes("--certify"):
                if Path(argv[0]).name == "fvapi":
                    os.kill(number, signal.SIGKILL)
            first = one.result()
            second = scene.check("balance", data)
        check(f"killed: {stage}: the answer", (first.status, member(first.value, "verification", "status"))
              == (200, "compiled_evaluation"), first.body)
        check(f"killed: {stage}: the event", [(event["why"], event["causes"]) for event in events] == [("none", ["lost"])], events)
        check(f"killed: {stage}: the next one", member(second.value, "verification", "status") == "kernel_certificate", second.body)
        check(f"killed: {stage}: one at a time", watch.most == 1, (len(watch.crowd), watch.crowd[:2]))


# --- What stays ---


def given(scene: Scene) -> None:
    """A certificate goes to whoever has an answer that names it, whole or not at all."""
    name = scene.certificate or member(scene.check("balance", document([[1, 2, -3], [5, -5]])).value,
                                       "verification", "certificate", "export_sha256")
    reply = scene.ask("GET", f"/v1/bundles/{name}")
    check("given: its bytes", reply.status == 200 and bundles.sha256(reply.body) == name, reply.status)
    check("given: their kind", reply.fields["content-type"] == "application/octet-stream", reply.fields)
    piece = scene.ask("GET", f"/v1/bundles/{name}/pieces/{name}")
    check("given: it has no pieces", (piece.status, piece.value.get("error")) == (404, "unknown_bundle"), piece.body)
    file = scene.state / "certificates" / name[:2] / name[2:]
    whole = file.read_bytes()
    check("given: for this account alone", file.stat().st_mode & 0o777 == 0o600, oct(file.stat().st_mode))
    file.chmod(0o600)
    for label, text in [("another byte", whole[:-2] + b" \n"), ("nothing", b""), ("too long", b" " * 16777217)]:
        file.write_bytes(text)
        with scene.heard("damaged") as events:
            reply = scene.ask("GET", f"/v1/bundles/{name}")
        check(f"given: {label}", (reply.status, reply.value.get("error")) == (500, "internal"), reply.status)
        check(f"given: {label}: the event", [event["what"] for event in events] == ["certificate"], events)
        check(f"given: {label}: no name in it", name not in json.dumps(events), events)
    for label, text in [("another byte", whole[:-2] + b" \n"), ("one more", whole + b"\n")]:
        file.write_bytes(text)
        with scene.heard("certificate") as events:
            again = scene.check("balance", document([[1, 2, -3], [5, -5]]))
        check(f"given: {label}: it is not named again", member(again.value, "verification", "status") == "compiled_evaluation", again.body)
        check(f"given: {label}: the founder hears it", [event["causes"] for event in events] == [["certificate_damaged"]], events)
    file.unlink()
    check("given: lost", scene.ask("GET", f"/v1/bundles/{name}").status == 500)
    file.write_bytes(whole)
    file.chmod(0o600)
    scene.certificate = name


def stopped(scene: Scene) -> None:
    """A stop in the middle of a certificate: nothing of it stays, no process either; the next service answers whole."""
    data = document([[6, -6]] * 500)
    with ThreadPoolExecutor(1) as pool:
        one = pool.submit(scene.ask, "POST", "/v1/check/vf.balance?spec=balance&revision=1", data)
        with Watch(scene.state) as watch:
            check("stopped: in the middle", until(lambda: [text for run in watch.now().values() for _, text in run if "nanoda_bin" in text], 60))
        start = time.monotonic()
        code = scene.service.stop()
        took = time.monotonic() - start
        reply = one.result()
    check("stopped: its end", code == 0 and took < 25, (code, took))
    check("stopped: the reply", (reply.status, reply.value.get("error")) == (503, "busy"), reply.body)
    left = until(lambda: not processes(str(scene.state)), 130)
    check("stopped: nobody is left", left, processes(str(scene.state)))
    print(f"stopped: {took:.1f} s, the last process {time.monotonic() - start:.1f} s", flush=True)
    scene.service = live.Service(scene.state, "--certificate-seconds", "120")
    if scene.certificate:
        reply = scene.ask("GET", f"/v1/bundles/{scene.certificate}")
        check("stopped: a certificate is given by the next one", bundles.sha256(reply.body) == scene.certificate, reply.status)
    check("stopped: no run is left", [one.name for one in (scene.state / "runs").iterdir()] in ([], ["turn"]))
    again = scene.check("balance", data)
    check("stopped: asked again", member(again.value, "verification", "status") == "kernel_certificate", again.body)


def records(scene: Scene) -> None:
    """What was told, no more + no less, is on record behind the service's end."""
    check("records: the end", scene.service.stop() == 0)
    with entries.session(scene.work, scene.state) as driver:
        pin = "9" * 32

        def done(**word: Any) -> tuple[Any, dict[str, bytes]]:
            told = driver.send(word)
            if told.header["decision"] != "ok":
                raise RuntimeError(f"{word}: {json.dumps(told.header)[:600]}")
            return told.header["result"], told.bodies

        def data(ref: dict[str, Any]) -> bytes:
            result, bodies = done(op="read-object", pin=pin, reference=ref)
            return bodies[result["data"]]

        def items(collection: str) -> list[dict[str, Any]]:
            page, _ = done(op="read", pin=pin, caller=entries.CALLER, filter={}, collection=collection)
            check(f"records: {collection} on one page", page["total"] == len(page["items"]), page["total"])
            return page["items"]

        done(**entries.configure())
        done(op="open")
        done(op="pin", pin=pin)
        requests, results = [one["payload"] for one in items("requests")], [one["payload"] for one in items("answers")]
        refused = []
        requests = [audit for audit in requests if audit["route"] == "check"]  # the entries' admissions stand before them
        for audit in requests:
            content = json.loads(data(audit["content"]))["payload"]
            body = data(content["body"])
            if audit["status"] != 200:
                captures = json.loads(data(content["captures"]))
                check("records: captures", set(captures) == {"format", "id"}, captures)
                refused.append((audit["status"], audit["outcome"], captures["id"], data(content["query"]).decode(), bundles.sha256(body)))
        check("records: every refusal", Counter(refused) == Counter(scene.refused), Counter(refused) - Counter(scene.refused))
        kept = []
        for one in results:
            result = one["result"]
            word = result["verification"]
            name = None
            if "certificate" in word:
                named = json.loads(data(word["certificate"]))
                name = named.pop("export_sha256")
                check("records: a certificate's name", named == {"format": "fvapi.certificate.v1"}, named)
            kept.append((result["entry"]["id"], result["spec_id"], bundles.sha256(data(result["input"])), result["verdict"],
                         data(result["output"]["blob"]), result["coverage"], word["status"], name))
        check("records: every answer", Counter(kept) == Counter(scene.kept),
              (Counter(kept) - Counter(scene.kept), Counter(scene.kept) - Counter(kept)))
        check("records: nothing else", len(requests) == len(scene.kept) + len(scene.refused), (len(requests), len(scene.kept), len(scene.refused)))
        print(f"records: {len(requests)} requests, {len(results)} answers", flush=True)
        done(op="release", pin=pin)
        done(op="close")


# --- The program's sandbox + its line (B), without certificates ---


def programs(scene: Scene) -> None:
    """What a program may do + what counts as its word."""
    whole = bytes(range(256))
    sent = f'[ "$(sha256sum </input)" = "{bundles.sha256(whole)}  -" ] || exit 1'
    port = scene.service.port
    held = """/usr/bin/perl -e 'my $n = {} << 30; my $all = "." x $n' 2>/dev/null || exit 1"""
    runs: list[tuple[str, str | None, str | None]] = [
        ("the bytes as they were sent", script(NULL, sent), None),
        ("its own words go nowhere", script(NULL, "echo a secret >&2"), None),
        ("1 GB of memory", script(NULL, held.format(1)), None),
        ("5 GB of memory", script(NULL, held.format(5)), "status"),
        ("status 1", script(NULL, "exit 1"), "status"),
        ("a signal", script(NULL, "kill -SEGV $$"), "signal"),
        ("sleeps", script(NULL, "sleep 987654"), "time"),
        ("ten processes", script(NULL, "for i in {1..9}; do sleep 987655 & done 2>/dev/null"), None),
        ("forty processes", script(NULL, "for i in {1..40}; do sleep 987656 & done 2>/dev/null"), "time"),
        ("no word", "#!/usr/bin/bash\n", "output"),
        ("no end", "#!/usr/bin/bash\nexec cat /dev/zero\n", "output"),
        ("two lines", script(NULL, f"echo '{NULL}'"), "output"),
        ("no end of the line", f"#!/usr/bin/bash\nprintf '%s' '{NULL}'\n", "output"),
        ("another spelling", script(NULL.replace(":null", ": null")), "output"),
        ("another word", script(NULL.replace("accept", "maybe")), "output"),
        ("another member", script('{"more":1,"output":null,"verdict":"accept"}'), "output"),
        ("the network", script(NULL, f"exec 3<>/dev/tcp/127.0.0.1/{port} || exit 1"), "status"),
        ("this machine's files", script(NULL, "[ -e /etc/passwd ] || exit 1"), "status"),
        ("the service's files", script(NULL, f"[ -e {scene.state}/keys.json ] || exit 1"), "status"),
        ("other processes", script(NULL, "[ -e /proc/self ] || exit 1"), "status"),
        ("users of its own", script(NULL, "/usr/bin/unshare --user /usr/bin/true || exit 1"), "status"),
        ("a file of its own", script(NULL, "trap '' XFSZ; for at in /x /dev/x /dev/shm/x; do echo x 2>/dev/null >$at; [ -s $at ] && exit 0; done; exit 1"), "status"),
    ]
    for label, text, why in runs:
        entries.programmed(scene.state, scene.stocks["balance"], text)
        with scene.heard("checker", "certificate") as events:
            reply = scene.check("balance", whole)
        got = [event.get("why") for event in events]
        if why is None:
            word = member(reply.value, "verification", "status")
            check(f"programs: {label}", (reply.status, word, got) == (200, "compiled_evaluation", []), (reply.body, got))
        else:
            check(f"programs: {label}", (reply.status, reply.value.get("error"), got) == (500, "internal", [why]), (reply.body, got))
    sleepers = lambda: [argv for _, argv in processes("98765") if argv[0].endswith("sleep")]  # noqa: E731 - others name files so
    check("programs: nobody is left", until(lambda: not sleepers(), 5), sleepers())
    entries.programmed(scene.state, scene.stocks["balance"])
    for data, why in [(b"d", "status"), (b"e", "status"), (b"f", "status"), (b"g", "status"), (b"h", "status"), (b"i", "status"),
                      (b"j", "status"), (b"k", "output"), (b"l", None), (b"m", "signal")]:
        with scene.heard("checker") as events:
            reply = scene.check("raw", data)
        got = [event.get("why") for event in events]
        check(f"programs: no canonical text ({data.decode()})", (reply.status, got) == ((200, []) if why is None else (500, [why])),
              (reply.status, reply.body[:300], got))
        if why is None:
            check("programs: 65,536 bytes of output", len(entries.canonical(reply.value["output"])) == 65536, len(reply.body))
    place = scene.state / "programs" / scene.stocks["balance"].name / "program"
    place.unlink()
    with scene.heard("checker") as events:
        reply = scene.check("balance", whole)
    check("programs: none there", (reply.status, [event.get("why") for event in events]) == (500, ["missing"]), (reply.body, events))
    entries.programmed(scene.state, scene.stocks["balance"])


def confined(scene: Scene) -> None:
    """What a running program holds of the machine, seen from outside; where a crash would leave a dump nothing is served."""
    entries.programmed(scene.state, scene.stocks["balance"], script(NULL, "sleep 2.987657"))
    seen_from_outside(scene)
    entries.programmed(scene.state, scene.stocks["balance"])
    shims = scene.work / "collector"
    shims.mkdir()
    (shims / "bash").write_text("#!/bin/sh\necho 'bash: line 1: 7 Segmentation fault         (core dumped) bash -c' >&2\n")
    (shims / "bash").chmod(0o755)
    heedless = {**os.environ, "PATH": f"{shims}:{os.environ['PATH']}"}
    for label, wrap, env, code, word in [
        ("a machine like this one", [], None, 2, "usage"),
        # The kernel hands a dump to the machine's collector all the same.
        ("a hard limit of 0", ["prlimit", "--core=0:0"], None, 5, "cannot be set to 1"),
        ("a collector that minds no limit", [], heedless, 5, "a crash leaves a dump here"),
        ("no filter", ["bwrap", "--dev-bind", "/", "/", "--ro-bind", "/proc", "/proc"], None, 5, "coredump_filter"),
    ]:
        kept = subprocess.run([*wrap, live.FVAPI, "serve"], capture_output=True, text=True, timeout=60, env=env)
        check(f"confined: {label}", kept.returncode == code and word in kept.stderr, kept)


def seen_from_outside(scene: Scene) -> None:
    with ThreadPoolExecutor(1) as pool:
        one = pool.submit(scene.check, "balance", b"0")
        seen = until(lambda: processes("2.987657"), 5)
        check("confined: the program runs", bool(seen), seen or one.result().body)
        at = Path("/proc") / str(seen[0][0])
        score, status, dumped = ((at / name).read_text() for name in ("oom_score_adj", "status", "coredump_filter"))
        core = [line.split()[4:6] for line in (at / "limits").read_text().splitlines() if line.startswith("Max core")]
        shared = [kind for kind in ("cgroup", "ipc", "mnt", "net", "pid", "user", "uts")
                  if os.readlink(at / "ns" / kind) == os.readlink(f"/proc/self/ns/{kind}")]
        reply = one.result()
    check("confined: an answer", reply.status == 200, reply.body)
    # Where memory runs out the kernel ends it before the service, which holds the store.
    check("confined: first in line", score.strip() == "1000", score)
    # 1 = the kernel's own word for no dump at all.
    check("confined: no dump", core == [["1", "1"]], core)
    own = Path(f"/proc/{scene.service.process.pid}")
    core = [line.split()[4:6] for line in (own / "limits").read_text().splitlines() if line.startswith("Max core")]
    check("confined: none of the service's own", core == [["1", "1"]], core)
    kept = (own / "coredump_filter").read_text()
    check("confined: nothing of a memory in one", (int(dumped, 16), int(kept, 16)) == (0, 0), (dumped, kept))
    check("confined: no right", all(line in status for line in ("CapEff:\t0000000000000000\n", "NoNewPrivs:\t1\n")), status)
    check("confined: apart", shared == [], shared)


def sequence(scene: Scene) -> None:
    """Who asks one thing behind the other never meets his own last check."""
    told = Counter(scene.ask("POST", f"/v1/check/vf.plain?spec=plain&revision=1{more}", b"0").status for _ in range(400) for more in ("", "&x=1"))
    check("sequence: every one is heard", told == {409: 400, 400: 400}, told)


@contextmanager
def behind(scene: Scene) -> Any:
    """The workers of a service that is started in here come a second later."""
    shim = scene.work.parent / "bin/nice"
    usual = shim.read_text()
    shim.write_text(usual.replace("exec", "sleep 1\nexec"))
    yield
    shim.write_text(usual)


def workers(scene: Scene) -> None:
    """A worker that ends takes its check with it; the last one all checks, until the next start."""
    # Both have looked at their installation: the one with a process of its own is the one that runs a program.
    until(lambda: len(scene.service.events("certificates")) == 2, 120)
    entries.programmed(scene.state, scene.stocks["balance"], script(NULL, "sleep 4"))

    def kill(busy: bool) -> None:
        for number, argv in processes("--worker"):
            children = any(one.read_text() for one in Path(f"/proc/{number}/task").glob("*/children"))
            if str(scene.state) in argv and Path(argv[0]).name == "fvapi" and children == busy:
                os.kill(number, signal.SIGKILL)
                return
        check("workers: one was there", False, processes("--worker"))

    with scene.heard("worker") as events, ThreadPoolExecutor(1) as pool:
        one = pool.submit(scene.check, "balance", b"0")
        until(lambda: processes("sleep"), 5)
        time.sleep(0.5)
        kill(True)
        reply = one.result()
    check("workers: its check", (reply.status, reply.value.get("error")) == (503, "busy"), reply.body)
    check("workers: the event", [event["why"] for event in events] == ["ended"], events)
    check("workers: the other one goes on", scene.check("balance", b"0").status == 200)
    kill(False)
    check("workers: none is left", scene.check("balance", b"0").status == 503)
    left = [one for one in (scene.state / "runs").iterdir() if one.name != "turn"]
    check("workers: a run was left", len(left) == 1, left)
    check("workers: the end", scene.service.stop() == 0)
    scene.service = live.Service(scene.state, "--certificate-seconds", "0")
    check("workers: the next service", scene.check("balance", b"0").status == 200)
    left = [one for one in (scene.state / "runs").iterdir() if one.name != "turn"]
    check("workers: nothing of theirs is left", left == [], left)
    entries.programmed(scene.state, scene.stocks["balance"])
    # A first start: the service looks for leavings before a worker has made their directory.
    check("workers: its end", scene.service.stop() == 0)
    shutil.rmtree(scene.state / "runs")
    with behind(scene):
        scene.service = live.Service(scene.state, "--certificate-seconds", "0")
    check("workers: a first start", scene.service.port > 0, scene.service.events("failed"))
    if scene.service.port:
        check("workers: they come behind it", scene.check("balance", b"0").status == 200)
    # It ends without a word: so do they, though their look at the installation takes half a minute.
    scene.service.kill()
    left = lambda: [argv for _, argv in processes("--worker") if str(scene.state) in argv]  # noqa: E731
    check("workers: none outlives the service", until(lambda: left() == [], 10), left())


# --- No certificate ---


def groundless(scene: Scene) -> None:
    """Another Lean installation than the profile's: the founder hears it once a worker, answers go on."""
    until(lambda: len(scene.service.events("certificates")) == 2, 60)
    ground = [(event["usable"], event["causes"]) for event in scene.service.events("certificates")]
    check("groundless: told", len(ground) == 2 and all(not usable and causes for usable, causes in ground), ground)
    with scene.heard("certificate") as events:
        reply = scene.check("balance", document([[1, -1]]))
    check("groundless: an answer", member(reply.value, "verification", "status") == "compiled_evaluation", reply.body)
    check("groundless: the event", [event["why"] for event in events] == ["none"], events)
    print("groundless:", ground, [event["causes"] for event in events], flush=True)


def late(scene: Scene) -> None:
    """A second is too short for a certificate: never an alarm."""
    until(lambda: scene.service.events("certificates"), 120)
    for _ in range(2):
        with scene.heard("certificate") as events:
            reply = scene.check("balance", document([[1, -1]] * 300))
        check("late: an answer", member(reply.value, "verification", "status") == "compiled_evaluation", reply.body)
        check("late: the event", [event["why"] for event in events] == ["none"], events)
        print("late:", [event["causes"] for event in events], flush=True)


def doctored(shop: entries.Shop, work: Path) -> Path:
    """The program beside a helper that was built with another Lean installation: one of its checkers is another file."""
    tools, other = work / "tools", work / "other"
    tools.mkdir()
    shutil.copy(live.FVAPI, tools / "fvapi")
    subprocess.run(["cp", "-r", "--symbolic-link", str(shop.balance.prefix), str(other)], check=True)
    (other / "bin/leanchecker").unlink()
    (other / "bin/leanchecker").write_text("#!/bin/sh\nexit 0\n")
    (other / "bin/leanchecker").chmod(0o755)
    helper = tools / "fvapi-digest"
    helper.write_text(f'#!/bin/sh\n[ "$1" = --release ] && exec echo {other}\nexec {live.FVAPI.parent}/fvapi-digest "$@"\n')
    helper.chmod(0o755)
    return tools / "fvapi"


# The service's seconds for a certificate, what makes its program where it is not the shipped one, its steps in their order.
SCENES: list[tuple[int, Callable[[entries.Shop, Path], Path] | None, list[Callable[[Scene], None]]]] = [
    (0, None, [programs, confined, sequence, workers]),
    (1, None, [late]),
    (60, doctored, [groundless]),
    (120, None, [answers, largest, refusals, liar, pair, killed, given, stopped, records]),
]


def unhurried(work: Path) -> None:
    """The workers yield to everything else (`nice` 19): beside other work on this machine no certificate would come in
    time. For these runs `nice` changes nothing."""
    shim = work / "bin/nice"
    shim.parent.mkdir()
    shim.write_text('#!/bin/sh\nshift 2\nexec "$@"\n')
    shim.chmod(0o755)
    live.ENV["PATH"] = f"{shim.parent}:{live.ENV['PATH']}"


def main() -> int:
    chosen = set(sys.argv[3:])
    known = {step.__name__ for _, _, steps in SCENES for step in steps}
    if chosen - known:
        raise SystemExit(f"no such step: {sorted(chosen - known)}, but {sorted(known)}")
    with tempfile.TemporaryDirectory(prefix="check-service-", dir=os.environ.get("CHECK_WORK")) as name:
        work = Path(name)
        unhurried(work)
        shop = entries.Shop(work)
        stocks = {stock.spec: stock for stock in [
            shop.entry("balance", "Balance.checker", "Balance.sound"),
            shop.entry("partial", "Balance.checker", "Balance.sound", "partial"),
            shop.entry("plain"), shop.entry("raw", "Odd.raw"), shop.entry("wide", "Odd.wide"),
            shop.entry("trusting", "Odd.trusting"), shop.entry("assumed", "Odd.assumed")]}
        key = work / "key"
        key.write_text(KEY + "\n")
        for place, (seconds, making, steps) in enumerate(SCENES):
            steps = [step for step in steps if not chosen or step.__name__ in chosen]
            if not steps:
                continue
            here = work / str(place)
            here.mkdir()
            state = entries.stocked(here, list(stocks.values()))
            service = live.Service(state, "--certificate-seconds", str(seconds),
                                   program=making(shop, here) if making else live.FVAPI)
            front = proxy.Caddy(Path(sys.argv[2]).resolve(), here, proxy.PROXY.replace("LOG", str(here / "access.log")).replace(
                "ORIGIN", str(service.port)).replace("versions 1.1", "versions 1.1\n\t\t\tread_timeout 180s"), "front")
            setting = {"FVAPI_URL": f"http://127.0.0.1:{front.port}", "FVAPI_KEY_FILE": str(key)}
            scene = Scene(shop, here, state, stocks, service, setting)
            for step in steps:
                start = time.monotonic()
                try:
                    step(scene)
                except Exception as why:  # noqa: BLE001 - a step that breaks is a red one
                    check(f"{step.__name__}: {type(why).__name__}", False, why)
                print(f"{step.__name__} {time.monotonic() - start:.1f} s", flush=True)
            if scene.service.process.poll() is None:
                check("the service's end", scene.service.stop() == 0)
            front.stop()
    print(f"check service: failed={len(live.problems)}")
    return 1 if live.problems else 0


if __name__ == "__main__":
    sys.exit(main())
