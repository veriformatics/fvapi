#!/usr/bin/env python3
"""The client's `check` against a service that answers what it is told (contract docs/contracts/U10-check.md G, H10, I): true
certificates of the example entry, one thing changed in what comes back each time.

usage: caller.py FVAPI [CASE ...]
"""

from __future__ import annotations

import copy
import json
import os
import sys
import tempfile
import threading
from collections.abc import Callable
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parent))
import entries  # noqa: E402 - it knows where the others lie
from entries import Stock, document  # noqa: E402

import bundles  # noqa: E402
import real  # noqa: E402

KEY = entries.TOKEN.decode()
LABELS = {"kernel_certificate": "kernel certificate", "compiled_evaluation": "compiled evaluation (trusts the Lean compiler)",
          "failed": "verification failed"}


class Service:
    """It gives out its objects by name + one reply to every check."""

    def __init__(self) -> None:
        self.objects: dict[str, bytes] = {}
        self.reply: tuple[int, dict[str, Any]] = (500, {})
        self.calls: list[tuple[str, bytes]] = []
        service = self

        class Handler(BaseHTTPRequestHandler):
            protocol_version = "HTTP/1.1"

            def log_message(self, format: str, *args: Any) -> None:
                pass

            def say(self, status: int, kind: str, body: bytes) -> None:
                self.send_response(status)
                self.send_header("content-type", kind)
                self.send_header("content-length", str(len(body)))
                self.end_headers()
                self.wfile.write(body)

            def handle(self) -> None:
                try:
                    super().handle()
                except (BrokenPipeError, ConnectionResetError):  # a caller that has heard enough goes away
                    self.close_connection = True

            def do_POST(self) -> None:
                body = self.rfile.read(int(self.headers["content-length"]))
                service.calls.append((f"POST {self.path}", body))
                self.say(service.reply[0], "application/json", entries.canonical(service.reply[1]))

            def do_GET(self) -> None:
                service.calls.append((f"GET {self.path}", b""))
                held = service.objects.get(self.path)
                if held is None:
                    self.say(404, "application/json", b'{"detail":"","error":"unknown_bundle"}')
                else:
                    self.say(200, "application/octet-stream", held)

        self.server = ThreadingHTTPServer(("127.0.0.1", 0), Handler)
        self.port = self.server.server_address[1]
        threading.Thread(target=self.server.serve_forever, daemon=True).start()

    def lay(self, stock: Stock) -> None:
        self.objects[f"/v1/bundles/{stock.name}"] = stock.made.archive
        for piece in stock.made.pieces:
            self.objects[f"/v1/bundles/{stock.name}/pieces/{bundles.sha256(piece)}"] = piece


def answer(stock: Stock, data: bytes, verdict: str, output: Any, certificate: bytes | None = None,
           status: str = "kernel_certificate", **other: Any) -> dict[str, Any]:
    """What the service would say of these bytes."""
    word: dict[str, Any] = {"status": status, "label": LABELS[status]}
    if certificate is not None:
        name = bundles.sha256(certificate)
        word["certificate"] = {"export_sha256": name, "path": f"/v1/bundles/{name}"}
    return {"verdict": verdict, "output": output, "input_sha256": bundles.sha256(data), "verification": word,
            "coverage": stock.made.own["checker"]["coverage"], "entry": stock.id, "revision": 1,
            "bundle": {"sha256": stock.name, "packed_bytes": len(stock.made.archive), "path": f"/v1/bundles/{stock.name}",
                       "unpacked_bytes": sum(len(text) for _, text in stock.made.files)}, **other}


@dataclass
class Case:
    label: str
    stock: Stock
    reply: dict[str, Any] | tuple[int, dict[str, Any]]
    held: bytes | None  # what lies under the certificate's name
    code: int
    told: dict[str, Any]  # path in the record → what has to stand there
    more: list[str] = field(default_factory=lambda: ["--verify"])
    calls: int | None = None  # how many, where it matters
    sent: bytes | None = None  # the input, where it is not the usual one
    seconds: int = 1800  # the command has to end within them


GOOD, OTHER = document([[1, -1]]), document([[2, -2]])
SAID = ("accept", {"rows": 1})


def cases(work: Path, shop: entries.Shop) -> list[Case]:
    balance = shop.entry("balance", "Balance.checker", "Balance.sound")
    raw = shop.entry("raw", "Odd.raw")
    made = 0

    def certified(stock: Stock, data: bytes, verdict: str, output: Any) -> bytes:
        nonlocal made
        made += 1
        export = work / f"{made}.export"
        export.write_bytes(stock.made.export)
        code, word = entries.certificate(work / f"made-{made}", data, export, stock.made.own["checker"]["declaration"], verdict, output)
        if code:
            raise RuntimeError(f"no certificate: {word}")
        return (work / f"made-{made}/export").read_bytes()

    true = certified(balance, GOOD, *SAID)
    usual = answer(balance, GOOD, *SAID, true)
    fail = {"recheck.verdict": "fail", "verification.status": "failed"}

    def against(label: str, cause: str, reply: dict[str, Any], held: bytes | None = true, **more: Any) -> Case:
        """A re-check that ends with this cause + no pass."""
        return Case(label, balance, reply, held, 1, {**fail, "recheck.causes": [cause], "verification.causes": [cause]}, **more)

    def without(status: str) -> dict[str, Any]:
        return answer(balance, GOOD, *SAID, status=status)

    # One specification with two exports: which of them says what the checker is?
    own = {**balance.made.own, "targets": [balance.made.own["targets"][0], {**balance.made.own["targets"][0], "declaration": "Balance.total_eq"}]}
    exports = [balance.made.export, balance.made.export + b"\n"]
    files = balance.made.files[1:]
    whole = bundles.manifest(own, files, [bundles.export(text, real.AXIOMS) for text in exports], [0, 1])
    files = [("manifest.json", bundles.canonical(whole)), *files]
    split = Stock(real.Made(work, own, files, bundles.archive(files), exports[0], exports), balance.program)

    # A checker that is another one than the kit makes of it.
    text = entries.Export(balance.made.export)
    text.at["FvapiKit.check"]["value"] = text.at["FvapiKit.told"]["value"]
    forged = Stock(shop.bench.lay({**balance.made.own, "id": "vf.forged"}, balance.made.files[1:], text.text(), real.AXIOMS), balance.program)

    # A type in the export that keeps Lean's kernel busy for 2 ^ 60 numbers, each of them for a good while.
    endless = entries.Export((slow := shop.entry("busy", "Odd.busy")).made.export)
    longer = {"1003": "1060", "251": "2000005"}
    for line in endless.lines:
        if line.get("natVal") in longer:
            line["natVal"] = longer.pop(line["natVal"])
    if longer:
        raise RuntimeError(f"not in the export: {longer}")
    busy = Stock(shop.bench.lay(slow.made.own, slow.made.files[1:], endless.text(), real.AXIOMS), slow.program)
    hasty = ["--verify", "--profile", str(real.limited(work / "hasty.json", comparator_ms=20000))]

    exact = {"recheck.verdict": "pass", "recheck.causes": [], "recheck.accepted_by": real.KERNELS, "verification.status": "kernel_certificate",
             "verification.causes": None, "recheck.receipt.input_sha256": bundles.sha256(GOOD), "recheck.export.sha256": bundles.sha256(true)}
    many = 3 + len(balance.made.pieces)
    flat = {"recheck": None, "verification.causes": None}
    lone = {"recheck.causes": ["no_certificate"], "recheck.verdict": "fail"}
    return [
        Case("a pass", balance, usual, true, 0, exact, calls=many),
        Case("not looked at", balance, usual, true, 0, {**flat, "verification.status": "kernel_certificate"}, [], 1),
        Case("asked for alone", balance, usual, true, 0, {**flat, "verification.status": "kernel_certificate"}, ["--require-certificate"], 1),
        Case("none, not asked for", balance, without("compiled_evaluation"), None, 0, {**flat, "verification.status": "compiled_evaluation"}, [], 1),
        Case("none, asked for", balance, without("compiled_evaluation"), None, 1,
             {"recheck": None, "verification.status": "compiled_evaluation", "verification.causes": ["no_certificate"]}, ["--require-certificate"], 1),
        Case("none to verify", balance, without("compiled_evaluation"), None, 1, {**lone, "verification.status": "compiled_evaluation"}, calls=1),
        Case("the service's alarm", balance, without("failed"), None, 1, {**flat, "verification.status": "failed"}, [], 1),
        Case("the service's alarm, to verify", balance, without("failed"), None, 1, {**lone, "verification.status": "failed"}, calls=1),
        against("another byte in it", "bundle_mismatch", usual, true[:-2] + b" \n"),
        against("not there", "bundle_mismatch", usual, None),
        against("an empty one", "bundle_mismatch", answer(balance, GOOD, *SAID, b""), b""),
        against("a longer one than there is", "bundle_mismatch", answer(balance, GOOD, *SAID, long := b"x" * 16777217), long),
        against("of another input", "challenge_mismatch", answer(balance, GOOD, *SAID, one := certified(balance, OTHER, *SAID)), one),
        against("of another verdict", "challenge_mismatch", answer(balance, GOOD, "reject", {"rows": 1}, true)),
        against("of another output", "challenge_mismatch", answer(balance, GOOD, "accept", {"rows": 2}, true)),
        # It is false beside: the kernels say so too.
        Case("of another checker", balance, answer(balance, GOOD, *SAID, two := certified(raw, GOOD, *SAID)), two, 1,
             {**fail, "recheck.accepted_by": [],
              "recheck.causes": ["challenge_mismatch", "kernel_rejected", "kernel_crashed", "insufficient_independent_kernels"]}),
        against("another coverage", "bundle_mismatch", answer(balance, GOOD, *SAID, true, coverage="partial")),
        against("about other bytes", "input_mismatch", {**usual, "input_sha256": bundles.sha256(OTHER)}, calls=1),
        Case("about other bytes, not to verify", balance, {**usual, "input_sha256": bundles.sha256(OTHER)}, true, 1,
             {"recheck": None, "verification.status": "failed", "verification.causes": ["input_mismatch"]}, [], 1),
        Case("a lie", balance, answer(balance, GOOD, "reject", None, lie := certified(balance, GOOD, "reject", None)), lie, 1,
             {**fail, "recheck.accepted_by": []}),
        Case("two exports for one specification", split, answer(split, GOOD, *SAID, true), true, 1, {**fail, "recheck.causes": ["bundle_mismatch"]}),
        Case("another checker under the kit's name", forged, answer(forged, GOOD, *SAID, true), true, 1, {**fail, "recheck.causes": ["challenge_failed"]}),
        Case("a checker that the maker is never done with", busy, answer(busy, GOOD, "accept", None, true), true, 1,
             {**fail, "recheck.causes": ["challenge_failed"]}, hasty, seconds=300),
        Case("another entry", balance, {**usual, "entry": "vf.other"}, true, 5, {"error": "bad_response"}, calls=1),
        Case("another revision", balance, {**usual, "revision": 2}, true, 5, {"error": "bad_response"}, calls=1),
        Case("no verdict", balance, {**usual, "verdict": "maybe"}, true, 5, {"error": "bad_response"}, calls=1),
        Case("no checker", balance, (409, {"error": "no_checker", "detail": ""}), None, 5, {"error": "no_checker"}, calls=1),
        Case("too much to ask about", balance, usual, true, 2, {"error": "usage"}, calls=0, sent=b" " * 65537),
        Case("a partial one", partial := shop.entry("partial", "Balance.checker", "Balance.sound", "partial"),
             answer(partial, GOOD, *SAID, true), true, 7, {"coverage": "partial"}, [], 1),
    ]


def at(value: Any, path: str) -> Any:
    for name in path.split("."):
        value = value.get(name) if isinstance(value, dict) else None
    return value


def run(case: Case, bench: real.Bench, work: Path) -> tuple[list[str], float]:
    """What came of it otherwise than it has to."""
    work.mkdir()
    service = Service()
    service.lay(case.stock)
    status, value = case.reply if isinstance(case.reply, tuple) else (200, case.reply)
    service.reply = (status, value)
    if case.held is not None:
        service.objects[value["verification"]["certificate"]["path"]] = case.held
    data = GOOD if case.sent is None else case.sent
    (work / "input").write_bytes(data)
    (work / "key").write_text(KEY + "\n")
    own = case.stock.made.own
    bench = copy.copy(bench)
    bench.patience = case.seconds
    told = bench.ask("check", own["id"], work / "input", "--spec", own["targets"][0]["spec_id"], "--revision", "1", *case.more,
                     FVAPI_URL=f"http://127.0.0.1:{service.port}", FVAPI_KEY_FILE=str(work / "key"), FVAPI_CACHE=str(work / "cache"))
    service.server.shutdown()
    seen: dict[str, tuple[Any, Any]] = {"exit": (told.code, case.code)}
    seen |= {path: (at(told.value, path), want) for path, want in case.told.items()}
    if case.calls is not None:
        seen["calls"] = (len(service.calls), case.calls)
    if service.calls:
        spec = own["targets"][0]["spec_id"]
        seen["asked"] = (service.calls[0], (f"POST /v1/check/{own['id']}?spec={spec}&revision=1", data))
        seen["asked once"] = (sum(name.startswith("POST") for name, _ in service.calls), 1)
    if case.code == 1:
        seen["no receipt"] = (at(told.value, "recheck.receipt"), None)
    # Where the archive lies is told exactly where it was taken, whatever became of the re-check behind it (G5).
    kept = work / "cache/objects" / case.stock.name[:2] / case.stock.name[2:]
    if told.code != 5 and service.calls:
        seen["place"] = (at(told.value, "bundle.local_path"), str(kept) if kept.exists() else None)
        seen["taken"] = (kept.exists(), "--verify" in case.more and (case.calls is None or case.calls > 1))
    return [f"{name}: {got!r}, not {want!r}" for name, (got, want) in seen.items() if got != want] and [
        *[f"{name}: {got!r}, not {want!r}" for name, (got, want) in seen.items() if got != want],
        json.dumps(told.value)[:1500], told.words[-400:]], told.took


def main() -> int:
    chosen, failed = sys.argv[2:], 0
    with tempfile.TemporaryDirectory(prefix="check-caller-", dir=os.environ.get("CHECK_WORK")) as name:
        work = Path(name)
        shop = entries.Shop(work)
        runs = [case for case in cases(work, shop) if not chosen or case.label in chosen]
        act: Callable[[tuple[int, Case]], tuple[list[str], float]] = lambda one: run(one[1], shop.bench, work / f"run-{one[0]}")
        with ThreadPoolExecutor(2) as pool:
            for case, (wrong, took) in zip(runs, pool.map(act, enumerate(runs)), strict=True):
                failed += bool(wrong)
                print(f"{'FAIL' if wrong else 'ok'} {case.label} {took:.1f} s", *wrong, sep="\n  ", flush=True)
    print(f"check caller: cases={len(runs)} failed={failed}")
    return 1 if failed or not runs else 0


if __name__ == "__main__":
    sys.exit(main())
