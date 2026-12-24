#!/usr/bin/env python3
"""P7b R: what the judgment of a survivor (or of a declaration without mutation sites) binds, whose
review vouches for it, + what a reviewer still has to judge."""

import importlib.util
import json
from pathlib import Path
import re
import subprocess
from typing import Any

SPEC = importlib.util.spec_from_file_location("rulings_table", Path(__file__).with_name("mutation-table.py"))
if SPEC is None or SPEC.loader is None:
    raise ValueError("mutation table helper unavailable")
T = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(T)
K = T.K
SCHEMA = "fvapi.mutation.rulings.v3"
LEDGER = ".agent/review.md"
AUTHORITY = "verify/mutation/authority.json"
CONTRACTS = "docs/contracts"
REVIEWER = re.compile(r"(?:consultant|classifier|reviewer)-[A-Za-z0-9_-]+")
RULING = {"mutant", "subject", "verdict", "rationale", "citations", "reviewer", "ledger", "authority", "key"}
ZERO_SITE = {"id", "declaration_sha256", "covered_by", "covering_sha256", "rationale", "reviewer", "ledger"}


def load(path: Path) -> dict[str, Any]:
    document = T.read_document(path)
    if set(document) != {"schema", "rulings", "zero_sites"} or document["schema"] != SCHEMA:
        raise ValueError("rulings schema")
    for field, name in (("rulings", "mutant"), ("zero_sites", "id")):
        identities = [r[name] for r in document[field]]
        if identities != sorted(identities) or len(set(identities)) != len(identities):
            raise ValueError(f"duplicate/noncanonical {field} order")
    return document


def ruling_key(ruling: dict[str, Any]) -> str:
    return K.value_sha({name: value for name, value in ruling.items() if name != "key"})


def digests(document: dict[str, Any]) -> dict[str, str]:
    """What a review's ledger row vouches for = the rulings that name it; another review's stay out."""
    ruled = [*document["rulings"], *document["zero_sites"]]
    return {anchor: K.value_sha([r for r in ruled if r["ledger"]["anchor"] == anchor])
            for anchor in {r["ledger"]["anchor"] for r in ruled}}


def vouched(root: Path, anchor: str, reviewer: str, digest: str) -> None:
    """The ledger holds a passed review of exactly these bytes."""
    if not REVIEWER.fullmatch(reviewer):
        raise ValueError(f"no independent reviewer: {reviewer}")
    for line in (root / LEDGER).read_text().splitlines():
        fields = [p.strip().strip("`") for p in line.strip().strip("|").split("|")]
        if len(fields) == 4 and anchor in fields[:2] and fields[2] == "pass" and f"sha256={digest}" in fields[3] and \
                re.search(r"(?<![A-Za-z0-9_.-])" + re.escape(reviewer) + r"(?![A-Za-z0-9_.-])", fields[3]):
            return
    raise ValueError(f"current review-ledger pass missing: {anchor}/{reviewer}: sha256={digest}")


def source_text(root: Path, source: str) -> str:
    """A governing source: a file, or PATH#SECTION = one `## ` section of it."""
    path, _, section = source.partition("#")
    text = (root / K.relative(path)).read_bytes().decode()
    if not section:
        return text
    found = [part for part in re.split(r"(?m)^(?=## )", text) if part.split("\n", 1)[0] == "## " + section]
    if len(found) != 1:
        raise ValueError(f"authority section missing/ambiguous: {source}")
    return found[0]


def entries_of(text: str) -> dict[str, str]:
    """Top-level bullets of a section by their leading label (up to the first ':' or ' (')."""
    result: dict[str, str] = {}
    label = None
    for line in text.splitlines(keepends=True):
        if line.startswith("- "):
            label = re.split(r":| \(", line[2:], maxsplit=1)[0].strip()
            if not label or label in result:
                raise ValueError(f"authority entry label empty/duplicate: {label!r}")
            result[label] = line
        elif label is not None:
            result[label] += line
    return result


class Rulings:
    """The rulings document against today's inputs."""

    def __init__(self, root: Path, context: Any, document: dict[str, Any], cache: Path):
        self.root, self.context, self.store, self.cache = root, context, context.store, cache
        self.document, self.digests = document, digests(document)
        self.rulings = {r["mutant"]: r for r in document["rulings"]}
        self.citations: dict[str, str] = {}
        self.reviewed: dict[str, Any] | None = None

    # What a ruling binds.

    def bind(self, mutant: str, module: str) -> str:
        """R1 Σ: the mutant + every input its module's elaboration reads. Suites, adapters + the harness
        stay out: they decide whether a mutant survives, not what it means."""
        projection = self.context.projections["subject/" + module]
        files = K.staged(self.store, {"inputs": [], "helpers": []}, projection)
        environment = self.context.environments["facts"]
        return self.store.intern({
            "M": mutant, "source-context": files["sources"], "import-headers": K.value_sha(projection["headers"]),
            "Lake": K.value_sha(projection["lakefile"]), "build-elaboration-inputs": files["configuration"],
            "effective-owners": K.value_sha(projection["owners"]),
            **{name: environment[name] for name in ("rootfs", "toolchain-runtime")}})

    def subject(self, row: dict[str, Any]) -> str:
        return self.bind(row["mutant"], K.module_of(row["file"]))

    def cite(self, citation: str) -> str:
        """PATH = that file's bytes; PATH#DECLARATION = its whole elaboration context as well."""
        if citation not in self.citations:
            path, _, declaration = citation.partition("#")
            if declaration.split(".")[-1] not in (self.root / K.relative(path)).read_text():
                raise ValueError(f"cited declaration missing: {citation}")
            if not declaration:
                self.citations[citation] = self.store.inputs([path])
            elif "subject/" + K.module_of(path) in self.context.projections:
                self.citations[citation] = self.bind(K.value_sha({"citation": citation}), K.module_of(path))
            else:
                raise ValueError(f"declaration citation requires a production Lean source: {citation}")
        return self.citations[citation]

    def governing(self) -> dict[str, Any]:
        """The authority manifest, its review as current as the sources it read (F10): an edit anywhere
        in them, or a new contract, may newly govern a group, so it is judged once before any ruling
        rests on the old text."""
        document = self.reviewed
        if document is None:
            document = json.loads((self.root / AUTHORITY).read_bytes())
            if set(document) != {"schema", "reviewer", "sources", "outside", "groups"} or document["schema"] != 3 or \
                    not all(reason.strip() for reason in document["outside"].values()):
                raise ValueError("authority manifest schema")
            read = {source.partition("#")[0] for source in document["sources"]} | set(document["outside"])
            unread = {p.relative_to(self.root).as_posix() for p in (self.root / CONTRACTS).glob("*.md")} - read
            if unread:
                raise ValueError(f"contract no authority review has read: {sorted(unread)}")
            for source, digest in document["sources"].items():
                if K.sha(source_text(self.root, source).encode()) != digest:
                    raise ValueError(f"authority review is older than its source: {source}")
            vouched(self.root, "mutation-authority", document["reviewer"], K.value_sha(document))
            self.reviewed = document
        return document

    def authority(self, group: str) -> str:
        """R2: the governing text that leaves a behaviour open, by its selected bytes + every label
        that stands beside them."""
        document = self.governing()
        members = document["groups"][group]
        entries = {"membership": K.value_sha(members)}
        if not members or len({m["source"] for m in members}) != len(members):
            raise ValueError(f"empty/duplicate governing authority set: {group}")
        for member in members:
            source = member["source"]
            if source not in document["sources"] or set(member) - {"entries"} != {"source"}:
                raise ValueError(f"authority member schema: {group}: {source}")
            if "entries" not in member:
                entries["authority/" + source] = document["sources"][source]
                continue
            available = entries_of(source_text(self.root, source))
            entries["authority/" + source] = K.value_sha(sorted(available))
            for label in member["entries"]:
                if label not in available:
                    raise ValueError(f"authority entry missing: {source}: {label}")
                entries[f"authority/{source}/{label}"] = K.sha(available[label].encode())
        return self.store.intern(entries)

    # Today's rulings.

    def ruled(self, row: dict[str, Any]) -> dict[str, Any] | None:
        """A survivor's ruling, valid today; a decided mutant's as it stands."""
        ruling = self.rulings.get(row["mutant"])
        if ruling is None or row["outcome"] in T.DECISIVE:
            return ruling
        if set(ruling) != RULING:
            raise ValueError("ruling schema")
        if ruling["key"] != ruling_key(ruling):
            raise ValueError("corrupted ruling key")
        inventory = self.context.inventory[row["id"]]
        if ruling["subject"] != self.subject(inventory):
            raise ValueError(f"stale ruling subject: {row['id']}")
        verdict = ruling["verdict"]
        if verdict not in ("equivalent", "unspecified", "resource") or \
                (verdict == "resource" and row["outcome"] != "inconclusive"):
            raise ValueError(f"invalid survivor ruling verdict: {row['id']}")
        if ruling["authority"] != (self.authority(inventory["group"]) if verdict == "unspecified" else None):
            raise ValueError(f"stale ruling authority set: {row['id']}")
        for citation, digest in ruling["citations"].items():
            if self.cite(citation) != digest:
                raise ValueError(f"stale ruling citation: {row['id']}: {citation}")
        if not isinstance(ruling["rationale"], str) or not ruling["rationale"].strip():
            raise ValueError(f"ruling without a rationale: {row['id']}")
        self.sign(ruling)
        return ruling

    def sign(self, ruling: dict[str, Any]) -> None:
        if set(ruling["ledger"]) != {"path", "anchor"} or ruling["ledger"]["path"] != LEDGER:
            raise ValueError("ruling ledger link schema")
        anchor = ruling["ledger"]["anchor"]
        vouched(self.root, anchor, ruling["reviewer"], self.digests[anchor])

    def covering(self, path: str, name: str) -> str:
        """The suite or claim file that covers a declaration, holding the named case."""
        data = (self.root / K.relative(path)).read_bytes()
        if not name.strip() or name not in data.decode():
            raise ValueError(f"covering case not found: {path}: {name!r}")
        return K.sha(data)

    def zero_sites(self, declarations: list[dict[str, Any]]) -> int:
        """F9: a declaration no operator can change earns no kill, so a review names the case or claim
        that covers it; the ruling holds while both keep their bytes."""
        expected = {row["id"]: row["declaration_sha256"] for row in declarations if row["sites"] == 0}
        found = {ruling["id"]: ruling for ruling in self.document["zero_sites"]}
        missing, retired = sorted(set(expected) - set(found)), sorted(set(found) - set(expected))
        if missing or retired:
            raise ValueError(f"zero-site ruling inventory changed: missing={missing[:3]} ({len(missing)}), "
                             f"retired={retired[:3]} ({len(retired)})")
        for identity, declaration in expected.items():
            ruling = found[identity]
            if set(ruling) != ZERO_SITE or not ruling["rationale"].strip():
                raise ValueError(f"zero-site ruling schema: {identity}")
            if ruling["declaration_sha256"] != declaration or \
                    ruling["covering_sha256"] != self.covering(**ruling["covered_by"]):
                raise ValueError(f"stale zero-site ruling: {identity}")
            self.sign(ruling)
        return len(expected)

    # What a reviewer judges, + the review's verdicts on the way back.

    def packets(self, table: dict[str, Any]) -> list[dict[str, Any]]:
        """A survivor without a ruling, + (R3) each ruled mutant whose ruling or ruled inputs moved, with
        the old ruling + every change."""
        result = []
        for previous in table["rows"]:
            row, key = self.context.inventory.get(previous["id"]), previous["ruling"]
            if row is None or previous["outcome"] in T.DECISIVE:
                continue
            candidate = self.rulings.get(row["mutant"])
            packet = {"id": row["id"], "group": row["group"], "outcome": previous["outcome"], "edit": row["edit"],
                      "cells": {name: cell["status"] for name, cell in previous["cells"].items()}, "old_ruling": None}
            if key is None:
                if candidate is None:
                    result.append(packet)
                continue
            old = self.prior(key)
            now = {"subject": self.subject(row), "authority": self.authority(row["group"])
                   if old["verdict"] == "unspecified" else None}
            cited = {citation: self.cite(citation) for citation in old["citations"]}
            if candidate is not None and candidate["key"] == key and cited == old["citations"] and \
                    all(old[name] == value for name, value in now.items()):
                continue
            result.append({
                **packet, "old_ruling": old, "new_ruling": candidate,
                "ruling_diff": [] if candidate is None else [
                    {"field": name, "before": old.get(name), "after": candidate.get(name)}
                    for name in sorted(old.keys() | candidate.keys()) if old.get(name) != candidate.get(name)],
                "citation_diff": [{"citation": name, "before": value, "after": cited[name]}
                                  for name, value in old["citations"].items() if cited[name] != value],
                **{name + "_diff": [] if value is None else T.changed_inputs(old[name], value, table["manifests"],
                                                                             self.store.nodes)
                   for name, value in now.items()}})
        return result

    def rule(self, verdicts: dict[str, Any], declarations: list[dict[str, Any]]) -> dict[str, Any]:
        """One review's verdicts over the earlier ones, each bound to today's inputs; a ruling whose
        mutant or declaration is gone leaves."""
        if set(verdicts) != {"reviewer", "anchor", "rulings", "zero_sites"}:
            raise ValueError("verdicts: reviewer, anchor, rulings, zero_sites")
        signed = {"reviewer": verdicts["reviewer"], "ledger": {"path": LEDGER, "anchor": verdicts["anchor"]}}
        mutants = {row["mutant"] for row in self.context.inventory.values()}
        bare = {row["id"]: row["declaration_sha256"] for row in declarations if row["sites"] == 0}
        rulings = {m: r for m, r in self.rulings.items() if m in mutants}
        zero = {r["id"]: r for r in self.document["zero_sites"] if r["id"] in bare}
        for verdict in verdicts["rulings"]:
            row = self.context.inventory[verdict["id"]]
            ruling = {**signed, "mutant": row["mutant"], "subject": self.subject(row), "verdict": verdict["verdict"],
                      "rationale": verdict["rationale"],
                      "authority": self.authority(row["group"]) if verdict["verdict"] == "unspecified" else None,
                      "citations": {name: self.cite(name) for name in verdict["citations"]}}
            rulings[row["mutant"]] = {**ruling, "key": ruling_key(ruling)}
        for verdict in verdicts["zero_sites"]:
            covered = verdict["covered_by"]
            zero[verdict["id"]] = {**signed, "id": verdict["id"], "declaration_sha256": bare[verdict["id"]],
                                   "covered_by": covered, "covering_sha256": self.covering(**covered),
                                   "rationale": verdict["rationale"]}
        return {"schema": SCHEMA, "rulings": [rulings[m] for m in sorted(rulings)],
                "zero_sites": [zero[name] for name in sorted(zero)]}

    # Old rulings: a packet shows the text it replaces.

    def archive(self) -> None:
        directory = self.cache / "ruling-archive"
        directory.mkdir(parents=True, exist_ok=True)
        for ruling in self.rulings.values():
            if ruling["key"] != ruling_key(ruling):
                raise ValueError("corrupted ruling key")
            path, payload = directory / (ruling["key"] + ".json"), K.canonical(ruling)
            if path.exists() and path.read_bytes() != payload:
                raise ValueError(f"corrupt historical ruling: {ruling['key']}")
            path.write_bytes(payload)

    def prior(self, key: str) -> dict[str, Any]:
        """A ruling the table names: today's, the archived one, or the one a commit holds."""
        for ruling in self.rulings.values():
            if ruling["key"] == key:
                return ruling
        path = self.cache / "ruling-archive" / (key + ".json")
        if path.exists():
            ruling = json.loads(path.read_bytes())
            if ruling_key(ruling) != key:
                raise ValueError(f"corrupt historical ruling: {key}")
            return ruling
        name = "verify/mutation/rulings.json"
        revisions = subprocess.run(["git", "log", "--format=%H", "--", name], cwd=self.root, check=True,
                                   capture_output=True, text=True)
        for revision in revisions.stdout.splitlines():
            old = subprocess.run(["git", "show", f"{revision}:{name}"], cwd=self.root, capture_output=True, check=False)
            try:
                known = json.loads(old.stdout)["rulings"]
            except (ValueError, KeyError):
                continue
            for ruling in known:
                if ruling.get("key") == key and ruling_key(ruling) == key:
                    return ruling
        raise ValueError(f"prior ruling body unavailable: {key}; restore its committed/cached packet before reruling")
