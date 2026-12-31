"""One-change negative controls. A planted error must trip the production case's assertion."""
from __future__ import annotations

from collections.abc import Callable
from copy import deepcopy
from typing import Any

from TestsU8.cases_c import CALLER, TOKEN
from TestsU10.client import core, exit_code, pass_record, rejected
from TestsU10.common import COMPILED, FAILED, KERNEL, LABEL, THEOREM, Context, J, canon, case, same, sha
from TestsU10.fixture import Bundle, manifest
from TestsU10.kit import echo, judge, line
from TestsU10.maker import parts
from TestsU10.records import offers, stored_result
from TestsU10.service import BODY, check_status, log_answer, private
from TestsU10.standin import CERT, EXPORT


def catches(tag: str, check: Callable[..., Any], *args: Any) -> None:
    try:
        check(*args)
    except AssertionError:
        print("caught " + tag, flush=True)
        return
    raise AssertionError("control survived: " + tag)


@case("plant.reader", "A1-A3/B2/J1-J4", "kit.echo rejects mutants permitting duplicate keys, bad scalars and numbers, wrong order or depth")
def reader(c: Context) -> str:
    mutations = [("duplicate", br'{"a":0,"\u0061":1}', (0, line("accept", {"a": 1}))),
                 ("surrogate", br'"\ud800"', (0, line("accept", "�"))),
                 ("surrogate-pair", br'"\ud83e\udd8a"', (0, line("accept", "🦋"))),
                 ("overlong", b'"\xc0\xaf"', (0, line("accept", "/"))),
                 ("allow-negative-zero", b"-0", (0, line("accept", 0))),
                 ("unsafe-integer", b"9007199254740992", (0, line("accept", 9007199254740992))),
                 ("sort-output", b'{"z":0,"a":1}', (0, line("accept", {"a": 1, "z": 0}))),
                 ("drop-depth", b"["*32+b"]"*32, (0, line("reject", None))),
                 ("allow-33", b"["*33+b"]"*33, (1, b"")),
                 ("cut-at-1024", b" "*1022+b"true", (0, line("reject", None))),
                 ("omit-lf", b"1", (0, line("accept", 1)[:-1])),
                 ("raw-del", br'"\u007f"', (0, b'{"output":"\x7f","verdict":"accept"}\n'))]
    for tag, raw, wrong in mutations:
        judge(raw, echo(raw))
        catches("kit.echo/" + tag, judge, raw, wrong)
    return f"plants={len(mutations)}"


@case("plant.chunks", "A4/C2", "real.statement chunk identity changes at 1023, 1025, endian swap, dropped zero or empty chunk")
def chunks(c: Context) -> str:
    data = b"\x01" + b"\x00"*1023 + b"\x02\x00"
    expected = [(1024, 1), (2, 2)]
    same(parts(data), expected, "chunk control")
    for tag, wrong in [("short", parts(data, 1023)), ("long", parts(data, 1025)),
                       ("endian", [(n, int.from_bytes(k.to_bytes(n, "little"), "big")) for n, k in parts(data)]),
                       ("drop-zero", parts(data[:-1])), ("empty", parts(data)+[(0,0)])]:
        catches("real.statement/" + tag, same, wrong, expected, tag)
    return "plants=5"


def certified() -> J:
    return Bundle.make(manifest(EXPORT), EXPORT).reply(BODY, [False, 0], "accept", KERNEL, sha(CERT))


@case("plant.route", "B4/E1-E4/C04/C08/P17/F1", "live.route/lines/rooms and real.owner reject wrong refusal, wrong answer, missing descriptor or wrong order")
def route(c: Context) -> str:
    for code, status, wrong in [("unknown_entry", 409, 404), ("no_checker", 409, 500), ("busy", 503, 500), ("internal", 500, 200)]:
        value = {"error": code, "detail": ""}
        check_status(status, value, status, code)
        catches("live.route/" + code, check_status, wrong, value, status, code)
    answer = certified()
    good = stored_result(answer, BODY)
    for tag, bad in [("input", stored_result(answer, BODY+b"!")), ("coverage", dict(good, coverage="partial")),
                     ("verification", dict(good, verification={"status": COMPILED})),
                     ("output", stored_result(dict(answer, output=[0, 0]), BODY))]:
        catches("live.generated/" + tag, same, bad, good, tag)
    offered = offers(answer)
    same(len(offered), 2, "paired offer")
    for tag, bad_offers in [("omitted", offered[:1]), ("swapped", offered[::-1]),
                            ("export", [offered[0], {"bytes": len(CERT), "sha256": sha(CERT)}])]:
        catches("real.owner/" + tag, same, bad_offers, offered, tag)
    return "plants=11"


@case("plant.events", "B4/D4/E6/U7 C8", "live.event rejects missing timings, body/digest leaks and a suppressed failed status")
def events(c: Context) -> str:
    good = dict(event="request", route="check", status=200, verification=FAILED, body_bytes=len(BODY),
                credential_id=TOKEN[6:18].decode(), caller_id=CALLER, reply_bytes=7, at_ms=3, us=10,
                program_ms=1, certificate_ms=2, sent=True)
    log_answer(good, FAILED, len(BODY))
    private([good], BODY)
    for key in ("program_ms", "certificate_ms"):
        bad = dict(good)
        del bad[key]
        catches("live.event/" + key, log_answer, bad, FAILED, len(BODY))
    catches("real.liar/status", log_answer, dict(good, verification=COMPILED), FAILED, len(BODY))
    for tag, leak in [("body", "u10-raw-marker"), ("digest", sha(BODY))]:
        catches("live.event/" + tag, private, [dict(good, leak=leak)], BODY)
    return "plants=5"


@case("plant.client", "G2/G3/G5/G6", "cli.matrix/binding/judging catch wrong verdict, precedence, cause or hidden certificate requirement")
def client(c: Context) -> str:
    wire = certified()
    core(wire, wire)
    for key, wrong in [("entry", "other"), ("input_sha256", sha(b"")), ("revision", 2), ("coverage", "partial"),
                       ("verdict", "reject"), ("output", [0, 0])]:
        catches("cli.binding/" + key, core, dict(wire, **{key: wrong}), wire)
    for status, verdict, cov, req, wrong_rc in [(FAILED, "reject", "partial", False, 7), (COMPILED, "accept", "full", True, 0),
                                               (KERNEL, "reject", "partial", True, 4), (KERNEL, "reject", "full", True, 0)]:
        catches(f"cli.matrix/{status}-{verdict}-{cov}-exit-{wrong_rc}", same, wrong_rc, exit_code(status, verdict, cov, req), "G6")
    result = {"verification": {"status": FAILED, "label": LABEL[FAILED], "causes": ["forbidden_axiom"]},
              "recheck": {"verdict": "fail", "causes": ["forbidden_axiom"], "diagnostics": []}}
    rejected((1, result), "forbidden_axiom")
    for key in ("verification", "recheck"):
        bad = deepcopy(result)
        bad[key]["causes"] = []
        catches("cli.judging/swallowed-" + key, rejected, (1, bad), "forbidden_axiom")
    return "plants=12"


@case("plant.receipt", "G4-G5/U2 P1", "cli.matrix/real.client reject substituted challenge result, checker or export identity on a pass")
def receipt(c: Context) -> str:
    wire = certified()
    chk = {"declaration": "Synthetic.echo", "export_sha256": sha(EXPORT)}
    kernels = [{"name": n, "lineage": l, "status": "accept"} for n, l in [("leanchecker", "lean"), ("nanoda", "nanoda")]]
    profile = {"kernels": kernels, "id": "sha256:" + "1"*64, "comparator": {"sha256": "2"*64}}
    receipt = {"theorem": THEOREM, "checker": chk, "input_sha256": sha(BODY), "verdict": "accept", "permitted_axioms": [],
               "output_sha256": sha(canon(wire["output"])), "kernels": kernels, "export_sha256": sha(CERT), "build": "test",
               "challenge_sha256": "3"*64, "verification_profile": profile["id"], "comparator": "sha256:" + "2"*64,
               "at_ms": 1, "manifest": {"entry": {"id": "echo", "revision": 1}, "bundle_sha256": wire["bundle"]["sha256"]}}
    good = dict(wire, recheck={"verdict": "pass", "causes": [], "diagnostics": [], "receipt": receipt, "checker": chk,
                              "kernels": kernels, "accepted_by": ["leanchecker", "nanoda"], "axioms": {"permitted": []},
                              "export": {"sha256": sha(CERT), "bytes": len(CERT)}})
    pass_record(good, wire, chk, CERT, [], profile)
    for key, wrong in [("theorem", "Other"), ("checker", dict(chk, export_sha256=sha(CERT))),
                       ("input_sha256", sha(EXPORT)), ("output_sha256", sha(b"false")), ("export_sha256", sha(EXPORT)),
                       ("permitted_axioms", ["evil"]), ("kernels", kernels[:1]), ("verdict", "reject")]:
        bad = deepcopy(good)
        bad["recheck"]["receipt"][key] = wrong
        catches("cli.matrix/receipt-" + key, pass_record, bad, wire, chk, CERT, [], profile)
    return "plants=8"
