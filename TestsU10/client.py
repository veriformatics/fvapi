"""G1–G6: a real client against an independent service and synthetic P2 profile."""
from __future__ import annotations

import itertools
import json
import re
from pathlib import Path

from TestsU4.oracle import target
from TestsU9.tools import KERNELS, TEST_KEY, write_exec
from TestsU10.common import (AXIOMS, CAP, COMPILED, FAILED, KERNEL, LABEL, MAX_EXPORT, MAX_INT,
                            THEOREM, Context, J, canon, case, path_for, require, same, sha, verify)
from TestsU10.fixture import PIECE, SPEC, manifest
from TestsU10.kit import value
from TestsU10.service import BODY
from TestsU10.standin import CERT, CHALLENGE, EXPORT, REQUIRE, VERIFY, Mock, failure


def exit_code(status: str, verdict: str, coverage: str, required: bool) -> int:
    if status == FAILED or required and status != KERNEL:
        return 1
    if coverage == "partial":
        return 7
    return 0 if verdict == "accept" else 4


def core(reply: J, wire: J) -> None:
    for key in ("entry", "revision", "verdict", "output", "coverage", "input_sha256"):
        same(reply.get(key, object()), wire[key], "G5 " + key)
    same({k: v for k, v in reply["bundle"].items() if k != "local_path"}, wire["bundle"], "G5 bundle")


def rejected(result: tuple[int, J], reason: str, *, checked: bool = True, service: str = FAILED) -> J:
    rc, obj = result
    same(rc, 1, f"{reason}: {str(obj)[:260]}")
    expectation = dict(verify(service), causes=[reason])
    same(obj.get("verification"), expectation, "G2/G5 failed verification")
    if checked:
        r = obj["recheck"]
        same((r["verdict"], r["causes"]), ("fail", [reason]), "recheck failure")
        require("receipt" not in r, "receipt on failure")
        require(isinstance(r["diagnostics"], list), "diagnostics missing")
    else:
        require("recheck" not in obj, "unrequested recheck")
    return obj


def error(result: tuple[int, J], rc: int, code: str) -> None:
    got, obj = result
    same((got, obj.get("error")), (rc, code), f"CLI error: {str(obj)[:250]}")
    require(isinstance(obj.get("detail"), str) and "verdict" not in obj, "documented error record")


def pass_record(obj: J, wire: J, checker: J, cert: bytes, permitted: list[str], profile: J) -> None:
    core(obj, wire)
    same(obj["verification"], wire["verification"], "service verification after pass")
    r = obj["recheck"]
    same((r["verdict"], r["causes"]), ("pass", []), "caller accepted")
    require(isinstance(r["diagnostics"], list), "recheck diagnostics")
    same(r["checker"], checker, "G4 definition and export")
    same(r["export"], {"sha256": sha(cert), "bytes": len(cert)}, "G5 certificate info")
    same(sorted(r["axioms"]["permitted"]), sorted(permitted), "G5 permitted axioms")
    results = r["kernels"]
    same(sorted(x["name"] for x in results), sorted(x["name"] for x in profile["kernels"]), "P3 full kernel coverage")
    accepted = [k["name"] for k in profile["kernels"] if any(x["name"] == k["name"] and x["status"] == "accept" for x in results)]
    same(r["accepted_by"], accepted, "P1 accepting kernels")
    require("leanchecker" in accepted and bool(set(accepted) & {"con-leche", "con-ron", "nanoda"}), "independent acceptance")
    for k in results:
        require(k["status"] == "accept" or (k["status"] == "decline" and k.get("feature", "").strip()), "P1 acceptance")
        same(k["lineage"], "con" if k["name"].startswith("con-") else "nanoda" if k["name"] == "nanoda" else "lean", "lineage")
    receipt = r["receipt"]
    for k, want in {"theorem": THEOREM, "input_sha256": wire["input_sha256"], "verdict": wire["verdict"],
                    "output_sha256": sha(canon(wire["output"])), "checker": checker, "export_sha256": sha(cert),
                    "verification_profile": profile["id"], "comparator": "sha256:" + profile["comparator"]["sha256"],
                    "kernels": results}.items():
        same(receipt[k], want, "G5 receipt " + k)
    same(receipt["manifest"]["entry"], {"id": wire["entry"], "revision": wire["revision"]}, "receipt entry")
    same(receipt["manifest"]["bundle_sha256"], wire["bundle"]["sha256"], "receipt bundle")
    same(sorted(receipt["permitted_axioms"]), sorted(permitted), "receipt axioms")
    require(re.fullmatch("[0-9a-f]{64}", receipt["challenge_sha256"]) and type(receipt["at_ms"]) is int
            and 0 <= receipt["at_ms"] <= MAX_INT and re.fullmatch(r"[!-~]{1,256}", receipt["build"]), "receipt shape")


def passed(m: Mock, obj: J, permitted: list[str] = AXIOMS) -> None:
    assert m.tools is not None
    checker = {"declaration": m.bundle.doc["entry"]["checker"]["declaration"], "export_sha256": sha(m.bundle.export)}
    pass_record(obj, m.wire, checker, m.cert, permitted, m.tools.profile)
    same(obj["recheck"]["receipt"]["challenge_sha256"], sha(CHALLENGE), "caller challenge digest")
    same(Path(obj["bundle"]["local_path"]).read_bytes(), m.bundle.archive, "local archive")
    m.helper(permitted)
    # Comparator + all six kernels, each with exactly one canary and one challenge.
    comparisons = m.tools.cmp_records()
    same(sorted(row["is_canary"] for row in comparisons), [False, True], "comparator calls")
    comparison = next(x for x in comparisons if not x["is_canary"])
    same((comparison["solution_sha256"], comparison["challenge_sha256"]), (sha(m.cert), sha(CHALLENGE)), "D6 compared exports")
    same((comparison["solution_mode"], comparison["challenge_mode"]), ("0o444", "0o444"), "D6 read-only exports")
    same(comparison["config"]["theorem_names"], [THEOREM], "C2 target name")
    same(sorted(comparison["config"]["permitted_axioms"]), sorted(permitted), "C2 comparator allowlist")
    k = m.tools.kernel_records()
    for canary in (True, False):
        same(sorted(x["name"] for x in k if x["is_canary"] is canary), sorted(KERNELS), "D6 kernels")
    require(all(x["export_sha256"] == sha(m.cert) for x in k if not x["is_canary"]), "wrong bytes to kernel")
    require(TEST_KEY not in repr(comparisons + k), "key reached comparator or kernels")


def matrix_point(m: Mock, flags: tuple[str, ...]) -> None:
    wire = m.wire
    status = wire["verification"]["status"]
    result = m.invoke(flags)
    rc, record = result
    same(rc, exit_code(status, wire["verdict"], wire["coverage"], bool(flags)),
         f"G6 {flags} {status} {wire['coverage']} {wire['verdict']}: {str(record)[:230]}")
    core(record, wire)
    if "--verify" in flags and status == KERNEL:
        m.exchanged(gets=m.all_gets())
        passed(m, record)
    else:
        m.exchanged()
        if flags and status != KERNEL:
            rejected(result, "no_certificate", checked="--verify" in flags, service=status)
        else:
            same(record["verification"], wire["verification"], "G5 unchanged service status")
            require("recheck" not in record, "extra recheck")
        require("local_path" not in record["bundle"], "unfetched archive claims a local path")
        require(not m.helper_log.is_file(), "helper consulted where no re-check requested or possible")


@case("cli.matrix", "G1-G6/api exits", "All status, verdict, coverage and flag combinations; receipts, named kernels, calls and exit precedence")
def matrix(c: Context) -> str:
    errors = []
    with Mock(c, synth=True) as m:
        for st, cov, v, flags in itertools.product((COMPILED, FAILED, KERNEL), ("full", "partial"), ("accept", "reject"), ((), REQUIRE, VERIFY)):
            m.stage(status=st, coverage=cov, verdict=v, output={"α": [None, False, 0, "\x7f🐍"]})
            try:
                matrix_point(m, flags)
            except (AssertionError, KeyError) as exc:
                errors.append(f"{st}/{cov}/{v}/{flags} {exc}")
    require(not errors, f"{len(errors)}/36: {errors[:2]}")
    return "trials=36"


@case("cli.generated", "G1-G6", "Random inputs and J4 outputs cross statuses, flags, verdicts, coverage, preimage and receipt digests")
def generated(c: Context) -> str:
    rng = c.rng()
    n = (c.count+127)//128
    with Mock(c, synth=True) as m:
        for i in range(n):
            m.stage(data=rng.randbytes(rng.choice([0, 1, 1023, 1024, 1025, CAP, rng.randrange(CAP)])),
                    verdict=rng.choice(["accept", "reject"]), status=rng.choice([KERNEL, FAILED, COMPILED]),
                    coverage=rng.choice(["full", "partial"]), output=value(rng))
            try:
                matrix_point(m, rng.choice([VERIFY, (), REQUIRE]))
            except AssertionError as exc:
                raise AssertionError(f"trial={i}: {exc}") from exc
    return f"trials={n}"


@case("cli.usage", "G1/U9 A2,D4", "Before sending anything, enforce input limit, spec, revision, required arguments and caller allowlist")
def usage(c: Context) -> None:
    with Mock(c) as m:
        m.stage(data=b"x"*(CAP+1), status=COMPILED)
        error(m.invoke(), 2, "usage")
        m.exchanged(posts=0)
        m.stage(data=b"x"*CAP, status=COMPILED)
        matrix_point(m, ())
        base = ["echo", str(m.file)]
        for spec, rev in [("A", "1"), ("", "1"), ("x"*129, "1"), (".a", "1"), ("a.", "1"),
                          ("a", "0"), ("a", "+1"), ("a", "-1"), ("a", "01"), ("a", str(MAX_INT+1))]:
            error(m.invoke(args=[*base, "--spec", spec, "--revision", rev]), 2, "usage")
            m.exchanged(posts=0)
        for flags in (("--spec", "x"), ("--verify", "--verify"), ("--profile", str(m.file)), ("--axioms", "propext"),
                      ("--verify", "--axioms", "sorryAx"), ("--verify", "--axioms", "x,,y"), ("--unknown",)):
            error(m.invoke(flags), 2, "usage")
            m.exchanged(posts=0)
        for flags in ([], ["--revision", "1"], ["--spec", "a"]):
            error(m.invoke(args=base+flags), 2, "usage")
            m.exchanged(posts=0)


@case("cli.binding", "G2/G5/api wire", "Wrong entry, revision, digest, status, path and label; never fetch for an unrelated reply")
def binding(c: Context) -> None:
    with Mock(c) as m:
        for field, bad in [("entry", "other"), ("revision", 3), ("input_sha256", "X"*64),
                           ("coverage", "mixed"), ("verdict", "pass"), ("required_features", ["a", "a"]),
                           ("verification.status", "compiled"), ("verification.certificate", None),
                           ("verification.certificate.export_sha256", "x"*64),
                           ("verification.certificate.path", "/v1/bundles/"+"2"*64),
                           ("verification.label", LABEL[COMPILED]), ("bundle.path", "/elsewhere"),
                           ("bundle.sha256", "0"*64), ("bundle.packed_bytes", 0)]:
            wire = m.stage()
            ref = wire
            *parent, key = field.split(".")
            for k in parent:
                ref = ref[k]
            ref[key] = bad
            error(m.invoke(VERIFY), 5, "bad_response")
            m.exchanged()
        for key in list(m.stage()):
            del m.stage()[key]
            error(m.invoke(), 5, "bad_response")
            m.exchanged()
        m.stage()["required_features"] = ["next.release"]
        error(m.invoke(), 6, "unsupported")
        m.exchanged()
        for flags in ((), REQUIRE, VERIFY):
            m.stage()["input_sha256"] = sha(BODY + b" ")
            rejected(m.invoke(flags), "input_mismatch", checked=flags == VERIFY)
            m.exchanged()
        m.stage()["verification"]["future"] = {"name": "ignored"}
        rc, obj = m.invoke()
        same(rc, 0, "additive reply")
        same(obj["verification"]["status"], KERNEL, "status with additive member")
        m.exchanged()


@case("cli.retry", "G1/U9 B1-B5", "Only busy and pre-connection failures justify repeating a POST; speed-time 170 and key via stdin")
def retry(c: Context) -> None:
    with Mock(c) as m:
        # Record only non-secret properties of curl's invocation. No key on disk in this trace.
        shim = c.home / "shim"
        trace = c.home / "curl-trace"
        write_exec(shim / "curl", f'''#!/usr/bin/python3 -IB
import json,os,subprocess,sys
from pathlib import Path
data = sys.stdin.buffer.read()
trace = Path({str(trace)!r})
with trace.open("a") as f:
    f.write(json.dumps([sys.argv[1:] == ["-q", "--config", "-"], b'speed-time = "170"' in data.splitlines(), b'fvapi_' not in repr(os.environ).encode()]) + "\\n")
rc = int(Path({str(c.home / 'code')!r}).read_text())
if rc:
    sys.exit(rc)
sys.exit(subprocess.run(["/usr/bin/curl", *sys.argv[1:]], input=data).returncode)
''')
        m.env["PATH"] = str(shim) + ":" + m.env["PATH"]
        for rc, calls in ((6, 3), (7, 3), (18, 1), (28, 1), (35, 1), (52, 1), (55, 1), (56, 1)):
            trace.write_text("")
            (c.home / "code").write_text(str(rc))
            m.stage()
            error(m.invoke(), 5, "unreachable")
            m.exchanged(posts=0)
            same([json.loads(x) for x in trace.read_bytes().splitlines()], [[True]*3]*calls, "G1 curl options/retry count")
        (c.home / "code").write_text("0")
        for n in (1, 2, 3):
            m.stage(status=COMPILED)
            m.posts.extend([(503, failure("busy"))]*n)
            result = m.invoke()
            if n == 3:
                error(result, 5, "busy")
            else:
                same(result[0], 0, "busy then success")
            m.exchanged(posts=min(3, n+1))
        for status in (0, 502, 503, 504):
            m.stage()
            error(m.invoke(answer=(status, b"proxy")), 5, "unreachable")
            m.exchanged()
        for status, name in [(400, "malformed"), (401, "unauthorized"), (404, "unknown_entry"), (409, "no_checker"),
                             (409, "unknown_entry"), (413, "too_large"), (500, "internal")]:
            m.stage()
            error(m.invoke(answer=(status, failure(name, "redacted " + TEST_KEY))), 5, name)
            m.exchanged()


@case("cli.plain", "G3/G5/U9 F2", "Plain verdict, label, unchecked certificate and filtered output; no control or invisible text")
def plain(c: Context) -> None:
    with Mock(c) as m:
        for status in (COMPILED, KERNEL, FAILED):
            m.stage(status=status, output="left\x1b[2K\u202e\u00ad\u2028\u2029right", verdict="reject")
            rc, text = m.invoke(plain=True)
            same(rc, 1 if status == FAILED else 4, "plain exit")
            require(all(x in text for x in ("reject", LABEL[status], "left", "right")), f"G5 plain {text!r}")
            for ch in "\u202e\u00ad\u2028\u2029":
                require(ch not in text and f"<U+{ord(ch):04X}>" in text, f"U9 F2 {text!r}")
            require("\x1b" not in text, "terminal escape")
            if status == KERNEL:
                require("not checked here yet" in text, "unchecked certificate not identified")
            m.exchanged()


@case("cli.manifest", "G3/U8 B1,D3", "Archive agrees with the entry, revision, checker, spec, coverage and all matching targets share X")
def manifests(c: Context) -> None:
    with Mock(c, synth=True) as m:
        for field in ("id", "revision", "absent", "coverage", "spec", "target", "exports", "declaration",
                      "packed_bytes", "unpacked_bytes", "not_archive"):
            doc = manifest(EXPORT)
            e = doc["entry"]
            if field == "id":
                e["id"] = "another"
            if field == "revision":
                e["revision"] += 1
            if field == "absent":
                del e["checker"]
            if field == "coverage":
                e["checker"]["coverage"] = "partial"
            if field == "spec":
                e["checker"]["spec_id"] = "another"
            if field == "target":
                e["targets"][0]["spec_id"] = "another"
            if field == "exports":
                e["targets"] = sorted([target(SPEC, 1), target(SPEC, 2)], key=lambda t: t["statement_digest"])
                doc["proofs"].append({"export": 1, "axioms": []})
                doc["exports"].append(manifest(EXPORT + b"!")["exports"][0])
            if field == "declaration":
                e["checker"]["declaration"] = ""
            if field == "absent":
                m.stage()
                m.bundle = type(m.bundle).make(doc, EXPORT)
                m.wire["bundle"] = m.bundle.ref
                m.objects[m.bundle.ref["path"]] = 200, m.bundle.archive
            else:
                m.stage(doc=doc)
            m.wire.update(entry="echo", revision=1, coverage="full")
            if field in ("packed_bytes", "unpacked_bytes"):
                m.wire["bundle"][field] += 1
            if field == "not_archive":
                bad = b"!" + m.bundle.archive[1:]
                name = "/v1/bundles/" + sha(bad)
                m.wire["bundle"].update(path=name, sha256=sha(bad))
                m.objects[name] = (200, bad)
            try:
                rejected(m.invoke(VERIFY), "bundle_mismatch")
                m.exchanged(gets=[m.wire["bundle"]["path"]])
                require(not m.helper_log.exists(), "inconsistent manifest reached helper")
            except AssertionError as exc:
                raise AssertionError(f"{field}: {exc}") from exc
        # Two targets, different statements, *same* X. Duplicate proof use is legitimate.
        doc = manifest(EXPORT, checker="Other.definition")
        doc["entry"]["targets"] = sorted([target(SPEC, 1), target(SPEC, 2)], key=lambda t: t["statement_digest"])
        doc["proofs"] *= 2
        m.stage(doc=doc)
        matrix_point(m, VERIFY)


@case("cli.transfers", "G3/U9 D5,E1", "Unknown, shorter or corrupted archive, export, piece, certificate; missing object versus service failure")
def transfers(c: Context) -> None:
    with Mock(c, synth=True) as m:
        for index, fault in itertools.product(range(3), ("missing", "short", "changed", "internal")):
            m.stage()
            paths = m.all_gets()
            path = paths[index]
            good = m.objects[path][1]
            m.objects[path] = {"missing": (404, failure("unknown_bundle")), "short": (200, good[:-1]),
                               "changed": (200, b"!" + good[1:]), "internal": (500, failure("internal"))}[fault]
            result = m.invoke(VERIFY)
            try:
                if fault == "internal":
                    error(result, 5, "internal")
                else:
                    rejected(result, "bundle_mismatch")
                m.exchanged(gets=paths[:index+1])
                require(not m.helper_log.exists(), "unusable bytes reached helper")
            except AssertionError as exc:
                raise AssertionError(f"object {index} {fault}: {exc}") from exc
        for status, payload, cause in [(503, failure("busy"), "busy"), (502, b"proxy error", "unreachable")]:
            m.stage()
            m.objects[m.cert_path] = (status, payload)
            error(m.invoke(VERIFY), 5, cause)
            m.exchanged(gets=m.all_gets() + [m.cert_path]*2)
        doc = manifest(EXPORT)
        doc["exports"][0]["sha256"] = "1"*64
        m.stage(doc=doc)
        rejected(m.invoke(VERIFY), "bundle_mismatch")
        m.exchanged(gets=m.all_gets()[:2])


@case("cli.sizes", "G3/C5/U9 B3", "Certificate sizes zero, one, 16 MiB and 16 MiB plus one; enforce named bytes on both borders")
def sizes(c: Context) -> None:
    with Mock(c, synth=True) as m:
        for size in (0, 1, MAX_EXPORT, MAX_EXPORT+1):
            m.stage(cert=b"x" * size)
            if 1 <= size <= MAX_EXPORT:
                matrix_point(m, VERIFY)
            else:
                rejected(m.invoke(VERIFY), "bundle_mismatch")
                m.exchanged(gets=m.all_gets())


@case("cli.cache", "G3/U8 D1/U9 C1", "Multiple pieces, warm cache, same-length certificate damage and stale piece replacement")
def cached(c: Context) -> None:
    with Mock(c, synth=True) as m:
        export = b"-"*PIECE + b"+"*100
        m.stage(export=export)
        matrix_point(m, VERIFY)
        objects = [m.bundle.archive, *[export[:PIECE], export[PIECE:]], CERT]
        for raw in objects:
            f = path_for(m.cache / "objects", sha(raw))
            same(f.read_bytes(), raw, "cache object")
            same(f.stat().st_mode & 0o777, 0o600, "cache permissions")
        for raw in (None, *objects):
            m.stage(export=export, warm=True)
            if raw is not None:
                path_for(m.cache / "objects", sha(raw)).write_bytes(b"?" + raw[1:])
            rc, answer = m.invoke(VERIFY)
            same(rc, 0, "cache re-fetch")
            passed(m, answer)
            m.exchanged(gets=[] if raw is None else [m.all_gets()[objects.index(raw)]])


@case("cli.judging", "G3-G5/U9 D6-D9/U2 P1", "Reject, crash, timeout, blank and named decline, missing independent acceptance, comparator and canary causes")
def judging(c: Context) -> None:
    with Mock(c, synth=True, timeout=2400) as m:
        sp = m.tools
        assert sp is not None
        for mode, cause in [("reject", "kernel_rejected"), ("reject_with_crash_pattern", "kernel_crashed"),
                            ("crash_unmapped", "kernel_crashed"), ("decline_blank", "unnamed_unsupported"),
                            ("timeout", "kernel_timeout")]:
            m.stage()
            sp.set_kernels(kernels={"con-ron": {"mode": mode}})
            rejected(m.invoke(VERIFY), cause)
            m.exchanged(gets=m.all_gets())
        for k in (KERNELS[3:], ["leanchecker"]):
            m.stage()
            sp.set_kernels(kernels={name: {"mode": "decline:data" if name in k else "accept"} for name in KERNELS})
            rejected(m.invoke(VERIFY), "insufficient_independent_kernels")
        m.stage()
        sp.set_kernels(kernels={name: {"mode": "accept" if name in {"leanchecker", "nanoda"} else "decline:data"} for name in KERNELS})
        matrix_point(m, VERIFY)
        sp.set_kernels(kernels={name: {"mode": "accept"} for name in KERNELS})
        for mode, cause in [("challenge_mismatch", "challenge_mismatch"), ("forbidden_axiom", "forbidden_axiom"),
                            ("comparator_error", "comparator_error"), ("mutate_export", "export_failed")]:
            m.stage()
            sp.set_comparator(mode=mode)
            rejected(m.invoke(VERIFY), cause)
        m.stage()
        sp.set_comparator(mode="accept", canary_mode="accept")
        rejected(m.invoke(VERIFY), "canary_accepted")
        m.stage()
        sp.set_comparator(mode="accept", canary_mode="forbidden_axiom")
        sp.set_kernels(kernels={"con-ron": {"canary_mode": "accept"}})
        rejected(m.invoke(VERIFY), "canary_accepted")


@case("cli.challenge", "G3/C1-C4/U9 D3,D4", "Caller axioms not manifest axioms, no permit, wrong configuration, silent or malformed maker")
def challenge(c: Context) -> None:
    with Mock(c, synth=True) as m:
        for permit in ([], ["Classical.choice"], ["Quot.sound", "propext"]):
            doc = manifest(EXPORT)
            doc["proofs"][0]["axioms"] = ["Invented"]
            m.stage(doc=doc)
            rc, result = m.invoke((*VERIFY, "--axioms", ",".join(permit)))
            same(rc, 0, "caller permit")
            passed(m, result, permit)
            m.exchanged(gets=m.all_gets())
        faults = []
        for mode in ("silent", "two", "challenge", "canary", "challenge_failed"):
            m.stage()
            m.mode.write_text(mode)
            rc, answer = m.invoke(VERIFY)
            try:
                rejected((rc, answer), "challenge_failed")
                m.exchanged(gets=m.all_gets())
                assert m.tools is not None
                require(not m.tools.cmp_records() and not m.tools.kernel_records(), "invalid challenge reached tools")
            except AssertionError as exc:
                faults.append(f"{mode}: rc={rc} {answer.get('recheck', {}).get('verdict')} {str(exc)[:55]}")
        require(not faults, str(faults))


@case("cli.settings", "G1/G3/U9 A1,D7", "Explicit caller profile, both certificate flags and a changed executable before recheck")
def settings(c: Context) -> None:
    with Mock(c, synth=True) as m:
        sp = m.tools
        assert sp is not None
        m.stage()
        flags = (*VERIFY, *REQUIRE, "--profile", str(sp.profile_path))
        matrix_point(m, flags)
        m.stage()
        tool = sp.prefix / "bin" / "leanchecker"
        tool.write_bytes(tool.read_bytes() + b"\n# changed\n")
        rc, obj = m.invoke(flags)
        same(rc, 1, "profile mismatch is a verification failure")
        require("kernel_identity_mismatch" in obj["verification"]["causes"], "wrong executable went unnoticed")
        require("receipt" not in obj["recheck"] and not sp.kernel_records(), "unbound checker counted")
        m.exchanged(gets=m.all_gets())
