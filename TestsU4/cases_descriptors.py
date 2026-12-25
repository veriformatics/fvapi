"""E-A52/E-A61: a selected C09 descriptor binds the founder and all raw identities."""

from __future__ import annotations

import copy
from typing import Any

from TestsU4.candidates import Candidates, assert_identities
from TestsU4.cases_domains import rejected
from TestsU4.image import Image
from TestsU4.issue_fixture import FixtureWorld
from TestsU4.model import State, World, summary
from TestsU4.oracle import FOUNDER, canonical, configure, decode_canonical, id128, local_valid, sha
from TestsU4.transport import Case, Failure, Harness, check, equal

PROFILE = "verification-profile"


def document(w: World | FixtureWorld, version: int, *, stale: bool = False) -> dict[str, Any]:
    ref = Candidates(w).descriptors()[0]
    payload = copy.deepcopy(w.oracle.supplied(ref))
    raw = decode_canonical(w.oracle.supplied(payload["profile"]["blob"]))
    execution = decode_canonical(w.oracle.supplied(payload["execution"]["blob"]))
    equal([part["version"] for part in (payload["profile"], payload["execution"], payload["comparator"]["targets"])],
          [1, 1, 1], "P13 role versions do not follow the raw profile schema")
    raw["version"] = version
    if stale:
        # Only an inner source pin moves; all three IDs still agree with one another.
        raw["recheck"]["files_sha256"] = sha(b"different package files")
    else:
        del raw["id"]
        raw["id"] = execution["profile_id"] = payload["profile_id"] = "sha256:" + sha(canonical(raw))
    payload["profile"]["blob"] = w.stage_blob(canonical(raw))
    payload["execution"]["blob"] = w.stage_blob(canonical(execution))
    check(local_valid(PROFILE, payload), "local P13 remains valid")
    return w.stage_record(PROFILE, payload)


def provision(ref: dict[str, Any]) -> dict[str, Any]:
    return {"type": "provision", "caller_id": FOUNDER, "record": ref}


def on_command(h: Harness, version: int, stale: bool) -> None:
    with h.session() as s:
        w = World(s)
        ref = document(w, version, stale=stale)
        if version != 2 or stale:
            rejected(w, provision(ref), "caller_reference")
            pin = w.pin()
            s.send({"op": "read-object", "pin": pin, "reference": ref}).err("caller_reference")
            s.send({"op": "release", "pin": pin}).ok()
        else:
            w.batch([provision(ref), provision(ref)])
            equal(summary(w.state), summary(State(operation=1, generation=1)), "exact existing is a no-op")
            selected = Image.from_export(s.send({"op": "export"}))
            equal(selected.validate()["effects"], w.effect_records, "one authoritative profile")
            assert_identities(selected, ref)
        equal(w.batch([w.request()])[0]["result"]["row"]["payload"]["id"], id128(1), "provision consumes no semantic id")
        w.close()


def selected_image(kind: str, version: int, defect: str) -> tuple[Image, dict[str, Any]]:
    w = FixtureWorld()
    ref = document(w, version, stale=defect == "recheck") if kind == PROFILE else Candidates(w).descriptors()[1]
    w.commit([provision(ref)])
    image = w.image
    if defect in {"payload", "number", "child"}:
        control, g = image.selected()
        p = image.record(ref)
        p["caller_id"] = "not-the-founder"
        ref = image.put_record(kind, p)
        effect = {**w.effects[0], "descriptor": ref}
        g["authority"] = image.history({"name": "authority"}, [effect])
        for view in g["views"].values():
            view["tail_bytes"] = len(canonical(effect))
        control["generation"] = image.select(g)
        if defect in {"number", "child"}:
            control["number"] += 1
            image.files["CURRENT"] = canonical(control)
        if defect == "child":
            child = p["profile"]["blob"] if kind == PROFILE else p["challenge"]
            del image.files[image.path(child)]
    return image, ref


def open_image(h: Harness, kind: str, version: int, defect: str) -> None:
    image, ref = selected_image(kind, version, defect)
    with h.session() as s:
        s.send(configure()).ok()
        image.import_into(s)
        result = s.send({"op": "open"})
        if defect == "none" and version == 2:
            equal(result.ok(), summary(State(generation=1, operation=1)), "adopt one provision")
            exported = Image.from_export(s.send({"op": "export"}))
            equal(exported.closure(), image.closure(), "exact selected descriptor and backing bytes")
            equal(exported.files["CURRENT"], image.files["CURRENT"], "open does not migrate bytes")
            equal(s.send({"op": "batch", "commands": [provision(ref)]}).ok(),
                  {"snapshot": result.ok(), "effects": [], "results": [{"result": {"tag": "provisioned", "record": ref}}]},
                  "same selected provision on reopened store")
            s.send({"op": "close"}).ok()
        else:
            result.err("corrupt", stage={"number": "current", "child": "node"}.get(defect, "graph"))
        phases = [event["hook"] for event in s.send({"op": "observe"}).ok()["events"] if event["kind"] == "phase"]
        equal(phases.count("open.adopted"), int(version == 2 and defect == "none"), "adoption iff provenance and identity hold")


def role_versions(h: Harness) -> None:
    from TestsU4.oracle import codec_record, envelope, error

    image, ref = selected_image(PROFILE, 2, "none")
    payload = image.record(ref)
    equal(h.codec(["record", PROFILE], image.read(ref)), {"ok": payload}, "all three role versions are one")
    for key in ("profile", "execution", "targets"):
        altered = copy.deepcopy(payload)
        role = altered["comparator"][key] if key == "targets" else altered[key]
        role["version"] = 2
        data = canonical(envelope(PROFILE, altered))
        expected = {"error": error("corrupt", stage="payload")}
        equal(codec_record(data, PROFILE), expected, "raw schema number is not a legal role version")
        equal(h.codec(["record", PROFILE], data), expected, f"strict {key} role version")


def cases() -> list[Case]:
    out = [Case("A61-typed-roles", "T1", "E-A61/P13/P13a/P04d", role_versions)]
    for version, stale in ((1, False), (2, False), (3, False), (2, True)):
        tag = "recheck-stale-id" if stale else f"v{version}"
        out.append(Case(f"A61-provision-{tag}", "T2", "E-A61/P13a/C09",
                        lambda h, v=version, s=stale: on_command(h, v, s)))
        out.append(Case(f"A61-open-{tag}", "T4", "E-A61/P13a/P04e/K08",
                        lambda h, v=version, s=stale: open_image(h, PROFILE, v, "recheck" if s else "none")))
    for kind in ("challenge", PROFILE):
        for defect in ("none", "payload", "number", "child"):
            if kind == PROFILE and defect == "none":
                continue  # A61-open-v2 already covers the positive case.
            out.append(Case(f"A52-open-{kind}-{defect}", "T4", "E-A52/P04e/C09/K08",
                            lambda h, k=kind, d=defect: open_image(h, k, 2, d)))
    return out


def oracle_controls() -> None:
    for kind in ("challenge", PROFILE):
        good, _ = selected_image(kind, 2, "none")
        good.validate()
        image, ref = selected_image(kind, 2, "payload")
        image.closure()
        g = image.selected()[1]
        effect = image.stream(g["authority"], {"name": "authority"})[0]
        equal((effect["descriptor"], effect["caller_id"]), (ref, g["caller_id"]), "correct command and exact address")
        check(image.record(ref)["caller_id"] != g["caller_id"], "only the descriptor caller disagrees")
    for version, defect in ((1, "none"), (3, "none"), (2, "recheck")):
        image, ref = selected_image(PROFILE, version, defect)
        image.closure()
        p = image.record(ref)
        raw = decode_canonical(image.read(p["profile"]["blob"]))
        execution = decode_canonical(image.read(p["execution"]["blob"]))
        equal((p["profile_id"], execution["profile_id"]), (raw["id"], raw["id"]), "all profile ids agree")
        ident = raw.pop("id")
        equal("sha256:" + sha(canonical(raw)) == ident, defect != "recheck", "exactly one raw-profile defect")
        try:
            assert_identities(image, ref)
        except Failure as exc:
            check(("raw profile version" if defect == "none" else "root-id removal") in str(exc), "isolated identity guard")
        else:
            raise Failure(f"oracle accepted {version}/{defect}")
