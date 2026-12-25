"""Synthetic P13–P17 candidate graphs, derived from public U2 profile + U4 tables.

structural-test-v1 supplies owner facts. These bytes assert no real kernel run.
"""

from __future__ import annotations

import copy
import json
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from TestsU4.oracle import (
    COMPARATOR_TARGETS, EXECUTION_IDENTITY, FOUNDER, KERNELS, TERMS, accepts,
    canonical, decode_canonical, decode_json, envelope, reference, sha, target,
)
from TestsU4.transport import Failure, check, equal


@dataclass
class Draft:
    entry: dict[str, Any]
    record: dict[str, Any]
    receipt: dict[str, Any]
    evidence: list[dict[str, Any]]


class Candidates:
    def __init__(self, world: Any):
        self.w = world
        self.profile_ref: dict[str, Any] | None = None
        self.challenge_ref: dict[str, Any] | None = None
        self.source = b"synthetic independent challenge\n"
        self.kernel_order: list[str] = []

    def typed(self, fmt: str, data: bytes) -> dict[str, Any]:
        return {"format": fmt, "version": 1, "blob": self.w.stage_blob(data)}

    def descriptors(self) -> tuple[dict[str, Any], dict[str, Any]]:
        if self.profile_ref is not None and self.challenge_ref is not None:
            return self.profile_ref, self.challenge_ref
        raw = json.loads((Path(__file__).resolve().parents[1] / "verify" / "profile.json").read_bytes())
        self.kernel_order = [kernel["name"] for kernel in raw["kernels"]]
        equal(self.kernel_order, list(KERNELS), "source profile retains six-kernel order")
        runtime = self.w.stage_blob(b"synthetic public runtime distribution manifest\n")
        binary = self.w.stage_blob(b"synthetic public fvapi service binary\x00\xff")
        executable = self.w.stage_blob(b"synthetic public comparator executable\n")
        comparator_source = self.w.stage_blob(b"synthetic public comparator source\n")
        raw["runtime"]["sha256"] = runtime["sha256"]
        raw["comparator"]["sha256"] = executable["sha256"]
        raw["comparator"]["source_sha256"] = comparator_source["sha256"]
        raw.pop("id")
        profile_id = "sha256:" + sha(canonical(raw))
        raw["id"] = profile_id
        targets = sorted(set(raw["comparator"]["targets"]), key=lambda value: value.encode("utf-8"))
        target_descriptor = self.typed("fvapi.comparator-targets.v1", canonical({
            "format": "fvapi.comparator-targets.v1", "version": 1, "targets": targets,
        }))
        build = {"label": "synthetic-build-v1", "binary": binary, "runtime": runtime}
        comparator = {"label": "synthetic-comparator-v1", "executable": executable,
                      "source": comparator_source, "targets": target_descriptor}
        execution = {"format": "fvapi.execution-identity.v1", "version": 1, "profile_id": profile_id,
                     "build": {"label": build["label"], "binary": binary}, "runtime": runtime,
                     "comparator": {"label": comparator["label"], "executable": executable,
                                    "source": comparator_source, "targets": targets}}
        profile = {"caller_id": FOUNDER, "profile_id": profile_id,
                   "profile": self.typed("fvapi.verification-profile", canonical(raw)),
                   "execution": self.typed("fvapi.execution-identity.v1", canonical(execution)),
                   "build": build, "comparator": comparator, "recorded_ms": 0}
        self.profile_ref = self.w.stage_record("verification-profile", profile)
        source = self.w.stage_blob(self.source)
        challenge = {"caller_id": FOUNDER, "format": "synthetic.challenge.v1", "version": 1,
                     "challenge": self.w.stage_blob(b"synthetic independent challenge artifact\x00\xff"),
                     "expected_source": source, "snapshot_sha256": source["sha256"],
                     "provenance": "founder_provisioned", "provisioned_ms": 0}
        self.challenge_ref = self.w.stage_record("challenge", challenge)
        return self.profile_ref, self.challenge_ref

    def provision(self) -> None:
        profile, challenge = self.descriptors()
        self.w.batch([{"type": "provision", "caller_id": FOUNDER, "record": profile},
                      {"type": "provision", "caller_id": FOUNDER, "record": challenge}])

    def head(self, stream: dict[str, Any], items: list[dict[str, Any]]) -> dict[str, Any]:
        check(0 < len(items) <= 1024, "bounded nonempty fixture stream")
        segment = {"caller_id": FOUNDER, "stream": stream, "generation": self.w.state.generation + 1,
                   "first": 1, "last": len(items), "count": len(items), "items": items}
        segment_ref = self.w.stage_record("segment", segment)
        node = {"caller_id": FOUNDER, "stream": stream, "level": 0, "first": 1, "last": len(items),
                "count": len(items), "blocks": 1,
                "children": [{"first": 1, "last": len(items), "count": len(items), "blocks": 1, "object": segment_ref}]}
        return {"count": len(items), "blocks": 1, "level": 0, "root": self.w.stage_record("history-node", node)}

    def draft(self, entry_id: str = "synthetic", revision: int = 1, *, checker: bool = True,
              coverage: str = "full", targets: list[dict[str, Any]] | None = None,
              kernel_status: str = "accept") -> Draft:
        profile, challenge = self.descriptors()
        identity = {"id": entry_id, "revision": revision}
        targets = copy.deepcopy(targets or [target("a", 1), target("z", 2)])
        targets.sort(key=lambda t: tuple(t[key].encode() for key in ("spec_id", "statement_digest", "module", "declaration")))
        archive = self.w.stage_blob(f"synthetic public archive {entry_id} revision {revision}\n".encode())
        binding = {"subject": {"name": entry_id, "artifact_sha256": sha(("artifact:" + entry_id).encode())},
                   "targets": targets, "archive": archive, "unpacked_bytes": archive["bytes"] * 2}
        evidence_refs = []
        for i, claim in enumerate(targets, 1):
            evidence = {"caller_id": FOUNDER, "entry": identity, "target": claim, "profile": profile, "challenge": challenge,
                        "challenge_export": self.w.stage_blob(f"synthetic challenge export {i}\n".encode()),
                        "solution_export": self.w.stage_blob(f"synthetic solution export {i}\n".encode()),
                        "config": self.typed("fvapi.comparator-config.v1", b'{"synthetic":true}'),
                        "allowlist": self.typed("fvapi.axiom-allowlist.v1", b'["propext"]'),
                        "report": self.typed("fvapi.replay-report.v1", b"synthetic captured report\x00\xff"),
                        "kernels": [{"name": name, "status": kernel_status, "wall_ms": 0, "rc": 1 if kernel_status == "reject" else 0} for name in self.kernel_order],
                        "at_ms": 0}
            evidence_refs.append(self.w.stage_record("evidence", evidence))
        receipt = {"caller_id": FOUNDER, "entry": identity, "binding": binding, "challenge": challenge, "profile": profile,
                   "evidence": self.head({"name": "evidence", "entry": identity}, evidence_refs), "at_ms": 0}
        receipt_ref = self.w.stage_record("admission-receipt", receipt)
        p = {"caller_id": FOUNDER, **identity, "title": entry_id, "entry_kind": "checker" if checker else "theorem",
             "claim": "synthetic claim", "subject": binding["subject"], "targets": targets,
             "toolchain": "lean-4.35.0", "licence_spdx": "Apache-2.0", "terms": TERMS, "archive": archive,
             "unpacked_bytes": binding["unpacked_bytes"], "admission": receipt_ref, "admitted_ms": 0}
        if checker:
            p["checker"] = {"spec_id": targets[0]["spec_id"], "declaration": "Synthetic.check", "coverage": coverage}
        return Draft(p, self.w.stage_record("entry-revision", p), receipt_ref, evidence_refs)

    def admit(self, draft: Draft, *, row: dict[str, Any] | None = None) -> dict[str, Any]:
        body: dict[str, Any] = {"package": {"sha256": draft.entry["archive"]["sha256"], "path": "/synthetic/package"}}
        if row is not None:
            body["row"] = row["id"]
        command = {"type": "admit", "context": self.w.context("admit", canonical(body)),
                   "entry": draft.record, "receipt": draft.receipt, "expected_revision": draft.entry["revision"] - 1}
        if row is not None:
            command["row"] = row
        return command

    def issuance(self, context: dict[str, Any], entry: dict[str, Any], *, outcome: str,
                 answer: dict[str, Any] | None = None, certificate: dict[str, Any] | None = None,
                 at_ms: int | None = None) -> dict[str, Any]:
        route = "check" if outcome in ("accept", "reject", "verification_failed") else "lookup"
        audit = self.w.oracle.audit({"context": context}, route, 200, outcome)
        audit_ref = self.w.stage_record("request-record", audit)
        profile, _ = self.descriptors()
        actor = context["actor"]
        p: dict[str, Any] = {"caller_id": actor["caller_id"], "event": "reference_issued", "request": audit_ref,
             "entry": {"id": entry["id"], "revision": entry["revision"]}, "offered": [entry["archive"]],
             "terms": entry["terms"], "profile": profile,
             **{key: actor[key] for key in ("principal", "credential_id", "scope", "policy")},
             "at_ms": context["received_ms"] if at_ms is None else at_ms}
        if answer is not None:
            p["answer"] = answer
        if certificate is not None:
            p["offered"].append(certificate)
        return self.w.stage_record("delivery-receipt", p)

    def lookup(self, entry: dict[str, Any], keys: dict[str, str] | None = None) -> dict[str, Any]:
        keys = copy.deepcopy(keys or {"spec_id": entry["targets"][0]["spec_id"]})
        context = self.w.context("lookup", canonical(keys))
        return {"type": "lookup-hit", "context": context, "keys": keys,
                "entry": {"id": entry["id"], "revision": entry["revision"]}, "basis": self.w.state.basis(),
                "expected_catalog_revision": self.w.state.catalog,
                "issuance": self.issuance(context, entry, outcome="hit")}

    def check_answer(self, entry: dict[str, Any], *, status: str = "compiled_evaluation", verdict: str = "accept",
                     data: bytes = b"\x00\xff\x0a") -> dict[str, Any]:
        spec = entry["checker"]["spec_id"]
        context = self.w.context("check", data, route_captures={"id": entry["id"]},
                                 query=f"spec={spec}&revision={entry['revision']}".encode())
        verification: dict[str, Any] = {"status": status}
        certificate = self.w.stage_blob(b"synthetic certificate export\x00\xff") if status == "kernel_certificate" else None
        if certificate is not None:
            verification["certificate"] = certificate
        command = {"type": "check-answer", "context": context, "entry": {"id": entry["id"], "revision": entry["revision"]},
                   "spec_id": spec, "input": self.w.stage_blob(data),
                   "output": self.typed("fvapi.check-output.v1", canonical({"synthetic": verdict, "bytes": len(data)})),
                   "verdict": verdict, "coverage": entry["checker"]["coverage"], "verification": verification,
                   "basis": self.w.state.basis(), "expected_catalog_revision": self.w.state.catalog}
        answer_ref = None
        outcome = "verification_failed" if status == "failed" else verdict
        if certificate is not None:
            preview = copy.deepcopy(self.w.oracle)
            answer_id = preview.allocate()
            check(isinstance(answer_id, str), "fixture answer allocation precondition")
            audit = self.w.oracle.audit(command, "check", 200, outcome)
            audit_ref = self.w.stage_record("request-record", audit)
            answer = {"caller_id": FOUNDER, "id": answer_id, "at_ms": context["received_ms"], "request": audit_ref,
                      "basis": command["basis"], "result": {"operation": "check", **{key: command[key] for key in (
                          "entry", "spec_id", "input", "output", "verdict", "coverage", "verification")}}}
            answer_ref = self.w.stage_record("answer", answer)
        command["issuance"] = self.issuance(context, entry, outcome=outcome, answer=answer_ref, certificate=certificate)
        return command


def assert_identities(image: Any, profile_ref: dict[str, Any]) -> None:
    p = image.record(profile_ref)
    try:
        raw = decode_json(image.read(p["profile"]["blob"]))
        execution = decode_canonical(image.read(p["execution"]["blob"]))
        targets = decode_canonical(image.read(p["comparator"]["targets"]["blob"]))
    except (ValueError, RecursionError) as exc:
        raise Failure("profile identity blobs must satisfy their exact byte formats") from exc
    check(isinstance(raw, dict) and {"id", "version", "runtime", "comparator"} <= raw.keys(), "raw profile identity fields")
    equal(raw["version"], 2, "raw profile version")
    check(isinstance(raw["runtime"], dict) and "sha256" in raw["runtime"], "raw runtime identity")
    check(isinstance(raw["comparator"], dict) and {"sha256", "source_sha256", "targets"} <= raw["comparator"].keys(), "raw comparator identity")
    check(isinstance(raw["comparator"]["targets"], list) and all(isinstance(t, str) for t in raw["comparator"]["targets"]), "raw target array")
    check(accepts(EXECUTION_IDENTITY, execution), "execution identity strict schema")
    check(accepts(COMPARATOR_TARGETS, targets), "comparator target blob strict schema")
    rootless = {key: value for key, value in raw.items() if key != "id"}
    equal(p["profile_id"], "sha256:" + sha(canonical(rootless)), "profile id uses only root-id removal")
    equal(raw["id"], p["profile_id"], "raw id preserved")
    equal(p["build"]["runtime"]["sha256"], raw["runtime"]["sha256"], "runtime digest equality")
    equal(p["comparator"]["executable"]["sha256"], raw["comparator"]["sha256"], "comparator executable equality")
    equal(p["comparator"]["source"]["sha256"], raw["comparator"]["source_sha256"], "comparator source equality")
    equal(execution["profile_id"], p["profile_id"], "independent execution profile equality")
    equal(execution["build"], {key: p["build"][key] for key in ("label", "binary")}, "captured build equality")
    equal(execution["runtime"], p["build"]["runtime"], "captured runtime full ref equality")
    for key in ("label", "executable", "source"):
        equal(execution["comparator"][key], p["comparator"][key], "captured comparator equality")
    sorted_targets = sorted(set(raw["comparator"]["targets"]), key=lambda value: value.encode())
    equal(targets["targets"], sorted_targets, "target blob exact set")
    equal(execution["comparator"]["targets"], sorted_targets, "execution exact target set")
    equal(image.read(profile_ref), canonical(envelope("verification-profile", p)), "profile canonical bytes")
    equal(profile_ref, reference("verification-profile", p), "profile address independent of profile_id")
