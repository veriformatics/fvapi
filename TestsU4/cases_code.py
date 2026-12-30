"""E-A86. Strict local shape; order, opaque text and complete addressed bytes survive."""

from __future__ import annotations

from dataclasses import replace
from random import Random
from typing import Any

from TestsU4.candidates import Candidates, Draft
from TestsU4.cases_checkpoints import MISSING, PAYLOAD, v00
from TestsU4.cases_codec import wide_entry
from TestsU4.cases_history_local import startup
from TestsU4.issue_fixture import FixtureWorld
from TestsU4.model import World, summary, with_world
from TestsU4.oracle import (
    BOUNDS, CODE_FREE_ENTRY_BOUND, FOUNDER, GENERIC, MAX, SCHEMAS, SHA_ZERO, Record,
    blob, canonical, codec_record, envelope, error, id128, record_bound,
    reference, replaced, sample_payloads, schema_bound,
)
from TestsU4.transport import Case, Harness, check, equal

J = dict[str, Any]
KIND = "entry-revision"
SOURCE = "E-A86/P00/P04/P06/P25/V00"
GENERIC_ERROR = error("corrupt", stage="generic_envelope")
HASH = "abcdef01" * 8
MIN_FUNCTION = {"fingerprint": "cf1:" + HASH, "things": "f0"}
FUNCTION = {**MIN_FUNCTION, "name": "counterfeit"}
MINIMAL = {"imports": 0, "data_bytes": 0, "functions": [MIN_FUNCTION]}
ALL: J = {"imports": 1, "data_bytes": 42, "segments": "41 1", "start": 2, "call_ctors": 3,
          "apply_data_relocs": 4, "initialize": 5, "functions": [FUNCTION]}
NUMBERS = ("imports", "data_bytes", "start", "call_ctors", "apply_data_relocs", "initialize")


def payload_cases() -> list[Case]:
    out: list[Case] = []
    base = sample_payloads()[KIND]

    def add(name: str, code: Any, defect: J | None = None, **fields: Any) -> None:
        p = {**base, "code": code, **fields}
        expected = {"ok": p} if defect is None else {"error": defect}
        out.append(Case("P-E-A86-" + name, "T1", SOURCE,
                        lambda h: v00(h, KIND, canonical(envelope(KIND, p)), expected)))

    add("minimal", MINIMAL)
    add("all", ALL)
    add("opaque", {**ALL, "segments": "not sizes", "functions": [{"things": "??", "fingerprint": "future:" + HASH}]},
        subject={"name": "no artifact"})
    add("no-artifact", ALL, subject={"name": "no artifact"})
    add("duplicate", {**ALL, "functions": [FUNCTION, FUNCTION]})
    add("reversed", {**ALL, "functions": [{**FUNCTION, "things": "f9", "fingerprint": "z:" + HASH},
                                         {**FUNCTION, "things": "f5"}, MIN_FUNCTION]})
    for level, path, record, required, optional in (
        ("code", (), ALL, ("imports", "data_bytes", "functions"), ("segments", *NUMBERS[2:])),
        ("function", ("functions", 0), FUNCTION, ("fingerprint", "things"), ("name",)),
    ):
        for label, value in (("extra", {**record, "extra": 0}), ("null", None), ("wrong-type", [])):
            add(f"{level}-{label}", replaced(ALL, path, value), PAYLOAD)
        for key in (*required, *optional):
            absent = {k: v for k, v in record.items() if k != key}
            add(f"{level}-missing-{key}", replaced(ALL, path, absent), PAYLOAD if key in required else None)
    add("function-extra-index", {**ALL, "functions": [{**FUNCTION, "index": 0}]}, PAYLOAD)
    for key in NUMBERS:
        for label, value, defect in (("zero", 0, None), ("max", MAX, None), ("negative", -1, PAYLOAD),
                                     ("above", MAX + 1, GENERIC_ERROR), ("bool", True, PAYLOAD),
                                     ("string", "0", PAYLOAD), ("null", None, PAYLOAD)):
            add(f"N-{key}-{label}", {**ALL, key: value}, defect)
    for key, low, high in (("segments", 1, 1024), ("name", 1, 256), ("things", 2, 3072)):
        path = (key,) if key == "segments" else ("functions", 0, key)
        if key == "things":
            add("text-things-utf8-low", replaced(ALL, path, "λ"))
        utf8 = "🙂" * (high // 4)
        for label, value, defect in (
            ("below", "x" * (low - 1), PAYLOAD), ("low", "x" * low, None), ("high", "x" * high, None),
            ("above", "x" * (high + 1), PAYLOAD), ("utf8", utf8, None), ("utf8-above", utf8 + "x", PAYLOAD),
            ("control", "\0\x7f\t\n", None), ("null", None, PAYLOAD), ("wrong-type", 0, PAYLOAD),
            ("J1-max", "a" * 65536, PAYLOAD), ("J1-above", "a" * 65537, GENERIC_ERROR),
        ):
            add(f"text-{key}-{label}", replaced(ALL, path, value), defect)
    for label, value, valid in (
        ("tag-1", "9:" + HASH, True), ("tag-16", "z9" * 8 + ":" + HASH, True), ("future", "cf2:" + HASH, True),
        ("tag-empty", ":" + HASH, False), ("tag-17", "a" * 17 + ":" + HASH, False),
        ("tag-upper", "Cf1:" + HASH, False), ("punctuation", "cf-1:" + HASH, False),
        ("separator", "cf1/" + HASH, False), ("several", "cf1::" + HASH, False),
        ("short", "cf1:" + HASH[1:], False), ("long", "cf1:" + HASH + "0", False),
        ("upper", "cf1:" + HASH.upper(), False), ("nonhex", "cf1:" + HASH[1:] + "g", False),
        ("null", None, False), ("wrong-type", 0, False),
    ):
        add("fingerprint-" + label, replaced(ALL, ("functions", 0, "fingerprint"), value), None if valid else PAYLOAD)
    for count in (0, 1, 32, 33):
        add(f"functions-{count}", {**ALL, "functions": [FUNCTION] * count}, None if 1 <= count <= 32 else PAYLOAD)
    add("functions-null", {**ALL, "functions": None}, PAYLOAD)
    add("functions-wrong-type", {**ALL, "functions": FUNCTION}, PAYLOAD)
    add("functions-bad-last", {**ALL, "functions": [FUNCTION] * 31 + [{**FUNCTION, "things": "x"}]}, PAYLOAD)
    return out


def absent(h: Harness) -> None:
    p = sample_payloads()[KIND]
    data = canonical(envelope(KIND, p))
    # Original fixture checked with jq -Sc before adding Code to the oracle.
    equal(blob(data), {"bytes": 852, "sha256": "08c07afd8c34974c50fe99cb6eee076eb094044d88bd47b8761549e888bbe7af"})
    v00(h, KIND, data, {"ok": p})


def precedence(h: Harness) -> None:
    p = {**sample_payloads()[KIND], "code": ALL}
    invalid = {**p, "code": {**ALL, "start": None}}
    # Same length, only a code byte differs. The old digest must not identify the new entry.
    old = reference(KIND, p)
    changed = canonical(envelope(KIND, {**p, "code": {**ALL, "imports": 2}}))
    equal(len(changed), old["bytes"])
    equal(h.codec(["record", KIND, "--ref", old["sha256"], str(old["bytes"])], changed),
          {"error": error("corrupt", stage="digest")})
    bad = canonical(envelope(KIND, invalid))
    future = canonical(envelope(KIND, invalid, requires=["future"]))
    duplicate = future.replace(b'"imports":1', b'"imports":1,"imports":1')
    check(duplicate != future, "nested duplicate inserted")
    for length, stage in ((len(duplicate) + 1, "length"), (len(duplicate), "digest")):
        ref = {"kind": KIND, "bytes": length, "sha256": SHA_ZERO}
        expected = {"error": error("corrupt", stage=stage)}
        equal(codec_record(duplicate, KIND, ref), expected)
        equal(h.codec(["record", KIND, "--ref", SHA_ZERO, str(length)], duplicate), expected)
    for data in (duplicate, future + b"\n"):
        v00(h, KIND, data, {"error": GENERIC_ERROR})
    v00(h, KIND, future, {"error": error("unsupported", declaration={"class": "feature", "value": "future"})})
    v00(h, "row-origin", bad, {"error": error("corrupt", stage="expected_kind")})
    v00(h, KIND, bad, {"error": PAYLOAD})


def wide(h: Harness) -> None:
    row = {"name": "\x7f" * 256, "fingerprint": "z9" * 8 + ":" + HASH, "things": "\0" * 3072}
    p = {**wide_entry(), "code": {**dict.fromkeys(NUMBERS, MAX), "segments": "\x01" * 1024, "functions": [row] * 32}}
    data = canonical(envelope(KIND, p))
    check(1048576 < len(data) <= BOUNDS[KIND], "P25 bounds the complete escaped envelope")
    v00(h, KIND, data, {"ok": p})


def generated(h: Harness) -> None:
    equal(record_bound(KIND), BOUNDS[KIND], "P25 complete format bound")
    rng = Random(0xEA86)
    for n in (1, 32, *rng.sample(range(2, 32), 14)):
        code: J = {key: rng.randint(0, MAX) for key in NUMBERS if key in NUMBERS[:2] or rng.getrandbits(1)}
        if rng.getrandbits(1):
            code["segments"] = " " * rng.randint(1, 1024)
        rows = []
        for i in range(n):
            tag = "".join(rng.choices("0123456789abcdefghijklmnopqrstuvwxyz", k=rng.randint(1, 16)))
            row = {"fingerprint": f"{tag}:{rng.getrandbits(256):064x}", "things": f"f{n-i} " + rng.choice("λ🙂\0\x7f")}
            if rng.getrandbits(1):
                row["name"] = f"f{i}"
            rows.append(row)
        code["functions"] = rows
        p = {**sample_payloads()[KIND], "code": code}
        data = canonical(envelope(KIND, p))
        check(len(data) <= BOUNDS[KIND], "P25 conservative bound")
        v00(h, KIND, data, {"ok": p})
        changed = replaced(p, ("code", "functions", rng.randrange(n), "index"), 0)
        v00(h, KIND, canonical(envelope(KIND, changed)), {"error": PAYLOAD})


def oracle_controls() -> None:
    schema = SCHEMAS[KIND]
    prior = Record(schema.required, {k: v for k, v in schema.optional.items() if k != "code"})
    equal(schema_bound(Record({**GENERIC.required, "payload": prior})), CODE_FREE_ENTRY_BOUND, "original P25")
    equal(record_bound(KIND), 4201182, "E-A86 P25 with all optional members present")
    for code, defect in ((MINIMAL, None), (ALL, None), ({**ALL, "imports": True}, PAYLOAD),
                         ({**ALL, "imports": MAX + 1}, GENERIC_ERROR), ({**ALL, "functions": [None]}, PAYLOAD)):
        p = {**sample_payloads()[KIND], "code": code}
        equal(codec_record(canonical(envelope(KIND, p)), KIND), {"error": defect} if defect else {"ok": p})


def restage(w: World | FixtureWorld, draft: Draft, **fields: Any) -> Draft:
    # The receipt still names the same tuple, targets, subject and archive. Only P06 moves.
    p = {**draft.entry, **fields}
    record = w.stage_record(KIND, p)
    equal(record, reference(KIND, p), "exact new entry address")
    check(record != draft.record, "changing P06 changes its address")
    return replace(draft, entry=p, record=record)


def entry_ref(draft: Draft) -> J:
    return {key: draft.entry[key] for key in ("id", "revision")}


def snapshot(draft: Draft) -> J:
    return {"record": draft.record, "payload": draft.entry}


def admit(w: World, coded: bool) -> None:
    facts = Candidates(w)
    facts.provision()
    old = facts.draft("alpha", 1)
    w.batch([facts.admit(old)])
    plain = facts.draft("alpha", 2)
    new = (restage(w, plain, code={**ALL, "segments": "?", "functions": [FUNCTION, FUNCTION]})
           if coded else restage(w, plain, title="title alone changed"))
    before = w.state.catalog
    equal(w.batch([facts.admit(new)]), [{"result": {"tag": "admitted", "entry": entry_ref(new), "admission": plain.receipt}}])
    equal(w.state.catalog, before + 1, "one catalog publication")
    equal(w.effect_records[-1], {"operation": w.state.operation, "generation": w.state.generation, "command": "admit",
                                 "caller_id": FOUNDER, "request": w.actual_audits[-1]["record"],
                                 "entry": new.record, "receipt": plain.receipt}, "C12 exact admission effect")
    pin = w.pin()
    revisions = [old, new]
    for draft in revisions:
        equal(w.object(pin, draft.record), canonical(envelope(KIND, draft.entry)), "published exact entry bytes")
    receipt = w.oracle.supplied(plain.receipt)
    assert isinstance(receipt, dict)
    equal(w.object(pin, plain.receipt), canonical(envelope("admission-receipt", receipt)), "P16 bytes unchanged")
    entries = [{"entry": entry_ref(d), "record": d.record} for d in revisions]
    equal(w.page(pin, "entries")["items"], entries)
    equal(w.page(pin, "entry-heads")["items"], entries[1:])
    for index, key, values, unrelated in (
        ("spec", "spec_id", [t["spec_id"] for t in new.entry["targets"]], FUNCTION["name"]),
        ("digest", "statement_digest", [t["statement_digest"] for t in new.entry["targets"]], FUNCTION["fingerprint"]),
        ("subject", "artifact_sha256", [new.entry["subject"]["artifact_sha256"]], HASH),
    ):
        for value in values:
            equal(w.page(pin, index, filter={key: value})["items"], [{key: value, "entry": entry_ref(d)} for d in revisions])
        equal(w.page(pin, index, filter={key: unrelated})["items"], [], "code supplies no posting")
    w.session.send({"op": "release", "pin": pin}).ok()


def catalog(w: World, coded: bool) -> None:
    facts = Candidates(w)
    facts.provision()
    old = facts.draft("alpha")
    w.batch([facts.admit(old)])
    plain = facts.draft("alpha", 2)
    # The code alone puts the head over budget. Same page assertions on a code-free control.
    head = (restage(w, plain, code={**ALL, "functions": [{**FUNCTION, "things": "\0" * 1024}, MIN_FUNCTION]})
            if coded else restage(w, plain, claim="\0" * 1024))
    tails = [facts.draft(key) for key in ("beta", "gamma")]
    w.batch([facts.admit(d) for d in (head, *reversed(tails))])
    w.close()
    equal(w.session.send({"op": "open"}).ok(), summary(w.state), "same committed view after open")
    pin = w.pin()
    for draft in (old, head, *tails):
        equal(w.object(pin, draft.record), canonical(envelope(KIND, draft.entry)), "reopened exact entry bytes")
    entropy = w.configuration["entropy"]
    cursor = entropy["cursors"][0]["bytes"]
    shared = {"collection": "catalog", "caller": FOUNDER, "filter": {}}
    meta = {**shared, "instance_id": entropy["instances"][1]["bytes"], "collection_id": id128(1),
            "total": 3, "snapshot": summary(w.state)}
    first = {**meta, "position": 0, "items": [snapshot(head)], "next_cursor": cursor}
    last = {**meta, "position": 1, "items": [snapshot(d) for d in tails]}
    budget = len(canonical(last))
    check(len(canonical(first)) > budget, "oversize first item required")
    equal(w.page(pin, "catalog", byte_budget=budget), first, "one complete oversize newest revision with continuation")
    w.session.send({"op": "release", "pin": pin}).ok()
    continued = w.session.send({"op": "page", "cursor": cursor, "limit": 1000, "byte_budget": budget, **shared}).ok()
    equal(continued, last, "all remaining heads exactly fill the budget, no false continuation")


def recovery(h: Harness, variant: str) -> None:
    w = FixtureWorld()
    facts = Candidates(w)
    facts.provision()
    draft = facts.draft()
    if variant != "legacy":
        draft = restage(w, draft, code=ALL if variant in ("valid", "edge") else {**ALL, "start": None})
    w.commit([facts.admit(draft)])
    if variant in ("valid", "legacy"):
        startup(h, w.image, None)
        return
    # Earlier descriptor > bad local code > missing receipt. S04 names pin the last acquired file.
    missing = w.effects[0]["descriptor"] if variant == "earlier" else draft.receipt
    path = w.image.path(missing)
    del w.image.files[path]
    w.image.special[path.rsplit("/", 1)[0]] = {"kind": "directory"}
    if variant == "entry":
        startup(h, w.image, PAYLOAD, draft.record)
    else:
        startup(h, w.image, MISSING, missing)


def cases() -> list[Case]:
    return [Case("P-E-A86-absent", "T1", SOURCE, absent), *payload_cases(),
            Case("P-E-A86-precedence", "T1", SOURCE, precedence),
            Case("P-E-A86-wide", "T1", SOURCE, wide), Case("P-E-A86-P25", "T1", SOURCE, generated),
            *[Case("C06-E-A86-" + name, "T2", "E-A86/P06/P16/P22/C06/C12/V11/V12",
                   lambda h, coded=coded: with_world(h, lambda w: admit(w, coded)))
              for name, coded in (("absent", False), ("admit", True))],
            *[Case("I4-E-A86-catalog-" + name, "T3", "E-A86/P06/P22/C24/V11/V12/V13/E-A9",
                   lambda h, coded=coded: with_world(h, lambda w: catalog(w, coded)))
              for name, coded in (("absent", False), ("reopen", True))],
            *[Case("R-E-A86-" + variant, "T4", "E-A86/P04d/P04e/P06/V15", lambda h, v=variant: recovery(h, v))
              for variant in ("legacy", "valid", "earlier", "entry", "edge")]]
