#!/usr/bin/env python3
"""P7b plants on synthetic evidence: each check passes on its clean control, refuses its planted input
naming the cause, passes restored. The harness's own Context, Cells, table + rulings run; given facts
stand in for the toolchain, the capsule, Lake's projection, the engine's listing + the cells' work."""

import argparse
import contextlib
import copy
import importlib.util
import io
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from typing import Any

ROOT = Path(__file__).resolve().parent.parent


def helper(name) -> Any:
    spec = importlib.util.spec_from_file_location(name.replace("-", "_"), ROOT / "tools" / (name + ".py"))
    if spec is None or spec.loader is None:
        raise ValueError(f"missing helper {name}")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


D = helper("mutation")
K, T, Q, R, RUN, SCOPE = D.K, D.T, D.Q, D.R, D.RUN, D.SCOPE
SUBJECT, UPSTREAM = "Fvapi/Subject.lean", "Fvapi/Upstream.lean"
FILES = {
    SUBJECT: "import Fvapi.Upstream\ndef f (n : Nat) := n + 1\n", "Proofs.lean": "import Fvapi.Subject\n",
    UPSTREAM: "namespace A\ndef A.pick : Nat := 1\nend A\nopen A\ndef chosen : Nat := A.pick\n",
    "tests/Cases.lean": "import Fvapi.Subject\n", "tests/Helper.lean": "import Fvapi.Upstream\n",
    "adapter.py": "# adapter\n", "data/input": "fixed\n", "c/header.h": "/* native */\n",
    "docs/contract.md": "# Contract\n\n## Decisions\n\n- Subject (ruled): f adds.\n- Other: free.\n",
    "docs/extra.md": "# Additional authority\n", "docs/contracts/other.md": "# Another product\n",
    "lean-toolchain": "leanprover/lean4:v4.35.0\n", "lake-manifest.json": "{}\n", ".agent/review.md": "",
}
CLOSURE = {"facts": [SUBJECT, UPSTREAM], "build-cases": [SUBJECT, UPSTREAM, "tests/Cases.lean", "tests/Helper.lean"],
           "proofs": [SUBJECT, UPSTREAM, "Proofs.lean"], "subject/Fvapi.Subject": [SUBJECT, UPSTREAM],
           "subject/Fvapi.Upstream": [UPSTREAM]}
GROUPS, UNGRADED = {"subject": [SUBJECT, UPSTREAM]}, {"Proofs.lean": "proofs", "tests": "suites"}
CONTRACT, EXTRA = "docs/contract.md#Decisions", "docs/extra.md"


def build(order, targets, groups):
    return {"schema": 2, "kind": "build", "order": order, "targets": targets, "roots": targets, "inputs": [],
            "caps": {"deadline_s": 10, "memory_mib": 512}, "groups": groups}


def append(path):
    marks = {".lean": "\n-- changed\n", ".h": "\n/* changed */\n", ".py": "\n# changed\n"}
    path.write_text(path.read_text() + marks.get(path.suffix, "changed\n"))


class Fixture:
    def __init__(self, root: Path):
        self.root = root
        for name, text in FILES.items():
            (root / name).parent.mkdir(parents=True, exist_ok=True)
            (root / name).write_text(text)
        (root / "data/link").symlink_to("input")
        self.cache, self.scratch = root / ".lake/p7b", root / ".lake/scratch"
        self.cache.mkdir(parents=True)
        self.scratch.mkdir()
        os.environ["FVAPI_MUTATION_SCRATCH"] = str(self.scratch)
        self.stages: dict[str, dict[str, Any]] = {
            "facts": build(0, ["Fvapi"], []), "build-cases": build(0, ["cases"], []),
            "cases": {"schema": 2, "kind": "test", "order": 10, "build": "build-cases", "argv": ["python3", "adapter.py"],
                      "helpers": ["adapter.py"], "inputs": ["data", "absent"], "env": {}, "tools": ["python"],
                      "profile": "p7b-systemd-v1", "caps": {"deadline_s": 10, "memory_mib": 512},
                      "groups": ["subject"], "late": []},
            "proofs": build(20, ["Proofs"], ["subject"])}
        self.lakefile, self.given = "package fixture\n", {"rootfs": "r", "toolchain": "t", "python": "p", "engine": "e"}
        self.edits: list[dict[str, Any]] = [{
            "file": SUBJECT, "decl": "f", "op": "GIB", "k": 0, "orig": "n + 1", "repl": "0 + n", "line": 2,
            "edits": [{"start": 41, "stop": 42, "text": "0"}, {"start": 45, "stop": 46, "text": "n"}]}]
        self.sites = {"f": 1, "A.pick": 1, "chosen": 1}
        self.authority: dict[str, Any] = {
            "schema": 3, "reviewer": "reviewer-0", "sources": {CONTRACT: ""},
            "outside": {"docs/contracts/other.md": "no code of it here"},
            "groups": {"subject": [{"source": CONTRACT, "entries": ["Subject"]}]}}
        self.document: dict[str, Any] = {"schema": R.SCHEMA, "rulings": [], "zero_sites": []}
        self.review()

    def identity(self, name):
        return K.value_sha(self.given[name])

    def profile(self, tools, identity):
        def tree(name):
            return {"path": "/" + name, "sha256": self.identity(name)}
        return {"id": identity, "execution": RUN.CELL.PROFILES[identity], "rootfs": tree("rootfs"),
                "toolchain": tree("toolchain"),
                "tools": [{"name": name, "tree": tree(name), "target": "/opt/" + name} for name in tools or ["python"]]}

    def projection(self, name):
        sources = CLOSURE.get(name, ["Other.lean"])
        return {"sources": sources, "headers": {s: s for s in sources}, "lakefile": self.lakefile, "inputs": ["c"],
                "owners": {s: ["Fvapi"] for s in sources}, "targets": self.stages.get(name, {}).get("targets", []),
                "selected_targets": []}

    def listing(self, file):
        text = (self.root / file).read_text()
        commands = [{"start": len(text[:m.start()].encode()), "stop": len(text[:m.end()].encode()), "kind": "def",
                     "names": [m[1]]} for m in re.finditer(r"^def (\S+).*$", text, re.M)]
        return {"errors": [], "mutants": [e for e in self.edits if e["file"] == file], "commands": commands,
                "decls": [{"kind": "def", "name": c["names"][0], "sites": self.sites.get(c["names"][0], 1)}
                          for c in commands]}

    def context(self) -> Any:
        registry = self.root / "verify/mutation"
        (registry / "stages").mkdir(parents=True, exist_ok=True)
        for name, stage in self.stages.items():
            (registry / f"stages/{name}.json").write_text(json.dumps({"name": name, **stage}))
        (registry / "authority.json").write_text(json.dumps(self.authority))
        fixture = self

        class Given(RUN.Context):
            def project(self):
                names = [name for name, stage in self.stages.items() if stage["kind"] == "build"]
                names += [name for name in CLOSURE if name.startswith("subject/")]
                return {name: fixture.projection(name) for name in names}, {}

            def select(self, command, tree, *arguments):
                return {} if command == "skips" else fixture.listing(arguments[0])

        D.ROOT = RUN.ROOT = self.root
        RUN.CELL.make_profile = self.profile
        RUN.engine_manifest = lambda store, capsule: store.intern({"engine": self.identity("engine")})
        context = Given(SCOPE.source_files(self.root, GROUPS, UNGRADED), [], Path("/capsule"), self.cache)
        context.discover({"path": "/facts"})
        return context

    def table(self, context, *cells) -> Any:
        """A table whose one mutant holds the given (stage, status) cells."""
        table = T.empty_table()
        table["baselines"] = {name: evidence(expected, "pass") for name, expected in context.baselines.items()}
        for identity, row in context.inventory.items():
            held = {name: evidence(context.expect(row, name), status) for name, status in cells}
            table["rows"].append({"id": identity, "mutant": row["mutant"], "cells": held, "ruling": None,
                                  "outcome": T.outcome(held, context.applicable(row), table["baselines"],
                                                       context.baselines, identity)})
        return table

    def rulings(self, context) -> Any:
        return R.Rulings(self.root, context, self.document, self.cache)

    def rule(self, context, table, verdict="equivalent", citations=(), zero_sites=()):
        """Reviewed verdicts for every survivor, through the harness's own rule mode."""
        self.document = self.rulings(context).rule({
            "reviewer": "reviewer-0", "anchor": "probe", "zero_sites": list(zero_sites),
            "rulings": [{"id": row["id"], "verdict": verdict, "rationale": "control", "citations": list(citations)}
                        for row in table["rows"]]}, SCOPE.inventory(self.root, context.listings))
        self.sign(table)

    def review(self):
        """An independent reader has seen the governing sources as they stand."""
        for source in self.authority["sources"]:
            self.authority["sources"][source] = K.sha(R.source_text(self.root, source).encode())
        self.sign({"rows": []})

    def sign(self, table):
        keys = {}
        for ruling in self.document["rulings"]:
            ruling["key"] = keys[ruling["mutant"]] = R.ruling_key(ruling)
        digests = {**R.digests(self.document), "mutation-authority": K.value_sha(self.authority)}
        (self.root / ".agent/review.md").write_text("".join(
            f"| {anchor} | synthetic | pass | reviewer-0 sha256={digest} |\n" for anchor, digest in digests.items()))
        for row in table["rows"]:
            row["ruling"] = keys.get(row["mutant"])

    def check(self, table, context):
        return T.check_table(table, context, self.rulings(context).ruled)


def evidence(expected, status) -> dict[str, Any]:
    """A cell as the harness would store it."""
    cell = {"key": expected["key"], "status": status, "log": K.value_sha("log")}
    if expected["kind"] == "test" or expected["mutant"] is not None:
        cell["from"] = K.value_sha("tree")
    if status == "pass":
        if expected["kind"] == "build" and (expected["mutant"] is None or not expected["witness"]):
            cell["outputs"] = K.value_sha("tree")
        return cell
    cell["terminal"] = {"kind": "timeout", "rc": None} if status == "inconclusive" else {"kind": "exit", "rc": 1}
    if status != "inconclusive":
        test = expected["kind"] == "test"
        cell["witness"] = {"class": "test" if test else "proof" if status == "killed" else status,
                           "stage": expected["stage"], "killer": "control", "diagnostic": None if test else
                           {"file": SUBJECT, "line": 1, "column": 0, "kind": "theorem" if status == "killed" else "def"}}
    return cell


KILLED = (("build-cases", "pass"), ("cases", "killed"))
PROVED = (("proofs", "killed"),)
BROKEN = (("proofs", "unviable"),)
SURVIVED = (("build-cases", "pass"), ("cases", "pass"), ("proofs", "pass"))
UNDECIDED = (("build-cases", "inconclusive"), ("proofs", "pass"))


def refused(action, cause) -> str:
    try:
        action()
    except (ValueError, KeyError) as error:
        if cause not in str(error):
            raise ValueError(f"wrong cause, wanted {cause!r}: {error}") from error
        return str(error)[:160]
    raise ValueError(f"plant accepted, wanted {cause!r}")


# Currency: an edit → the stored evidence is refused for its cause, or (None) stays current.


def stage(f, name, **fields):
    f.stages[name] = {**f.stages[name], **fields}


def replace(f, name, old, new):
    text = (f.root / name).read_text()
    if old not in text:
        raise ValueError(f"plant anchor missing: {name}: {old}")
    (f.root / name).write_text(text.replace(old, new))


def second_edit(f):
    f.edits[0]["edits"][1]["text"] = "2"


def executable(f):
    (f.root / "data/input").chmod(0o755)


def host_modes(f):
    """What a sync tool or another umask leaves on the same checkout."""
    def digests():
        cells = RUN.Cells(f.context(), T.empty_table())
        return {name: cells.snapshot(name)["sha256"] for name in ("cases", "facts")}
    before = digests()
    for path in [f.root / "data", *(f.root / "data").iterdir(), f.root / "adapter.py", f.root / SUBJECT]:
        if not path.is_symlink():
            path.chmod(0o700 if path.is_dir() else 0o600)
    expect(digests(), before, "staged trees under two sets of modes")


def relink(f):
    (f.root / "data/link").unlink()
    (f.root / "data/link").symlink_to("other")


def unrelated_stage(f):
    f.stages.update({"build-other": build(0, ["other"], []),
                     "other": {**f.stages["cases"], "build": "build-other", "groups": ["elsewhere"]}})


def bytecode(f):
    (f.root / "data/__pycache__").mkdir()
    (f.root / "data/__pycache__/fixture.pyc").write_bytes(b"host cache")


CURRENCY = {
    "module-comment": (lambda f: append(f.root / SUBJECT), "stale cell"),
    "second-edit": (second_edit, "stale mutant identity"),
    "upstream": (lambda f: append(f.root / UPSTREAM), "stale cell"),
    "test-helper": (lambda f: append(f.root / "tests/Helper.lean"), "stale cell"),
    "exe-root": (lambda f: append(f.root / "tests/Cases.lean"), "stale cell"),
    "proof-source": (lambda f: append(f.root / "Proofs.lean"), "stale cell"),
    "stage": (lambda f: stage(f, "cases", argv=["python3", "adapter.py", "--changed"]), "stale cell"),
    "targets": (lambda f: stage(f, "build-cases", targets=["cases", "more"]), "stale cell"),
    "caps": (lambda f: stage(f, "cases", caps={"deadline_s": 11, "memory_mib": 512}), "stale cell"),
    "profile": (lambda f: stage(f, "cases", profile="p7b-systemd-pidns"), "stale cell"),
    "adapter-helper": (lambda f: append(f.root / "adapter.py"), "stale cell"),
    "fixture": (lambda f: append(f.root / "data/input"), "stale cell"),
    "chmod": (executable, "stale cell"),
    "host-modes": (host_modes, None),
    "symlink": (relink, "stale cell"),
    "empty-directory": (lambda f: (f.root / "data/empty").mkdir(), "stale cell"),
    "absent-path": (lambda f: (f.root / "absent").touch(), "stale cell"),
    "native-header": (lambda f: append(f.root / "c/header.h"), "stale cell"),
    "options": (lambda f: setattr(f, "lakefile", f.lakefile + "-- another option\n"), "stale cell"),
    "rootfs": (lambda f: f.given.update(rootfs="changed"), "stale cell"),
    "toolchain": (lambda f: f.given.update(toolchain="changed"), "stale cell"),
    "python": (lambda f: f.given.update(python="changed"), "stale cell"),
    "engine": (lambda f: f.given.update(engine="changed"), "stale cell"),
    "core": (lambda f: (f.root / "tools").mkdir() or (f.root / K.CORE[0]).write_text("changed"), "stale cell"),
    "scheduler": (lambda f: (f.root / "tools").mkdir() or (f.root / "tools/mutation-table.py").touch(), None),
    "unrelated-module": (lambda f: (f.root / "tests/Unrelated.lean").write_text("def unrelated := 1\n"), None),
    "unrelated-stage": (unrelated_stage, "baseline inventory: ['build-other', 'other']"),
    "uncited-doc": (lambda f: append(f.root / "docs/contract.md"), None),
    "bytecode-cache": (bytecode, None),
}


def currency(f, plant, cause):
    table = f.table(f.context(), *SURVIVED)
    f.rule(f.context(), table)
    f.check(table, f.context())
    plant(f)
    if cause is None:
        f.check(table, f.context())
        return "stays current"
    return refused(lambda: f.check(table, f.context()), cause)


# Integrity: a table that is no record of its cells. Each starts from the named evidence.


def cell(table, name) -> dict[str, Any]:
    return table["rows"][0]["cells"][name]


TABLES = {
    "duplicate-row": (KILLED, lambda t: t["rows"].append(copy.deepcopy(t["rows"][0])), "duplicate/noncanonical row"),
    "retired-row": (KILLED, lambda t: t["rows"].append({**t["rows"][0], "id": "retired"}), "retired/extra"),
    "missing-row": (KILLED, lambda t: t["rows"].clear(), "missing=1"),
    "corrupt-manifest": (KILLED, lambda t: t["manifests"].update({"0" * 64: {}}), "corrupted key manifest"),
    "baseline-missing": (KILLED, lambda t: t["baselines"].pop("facts"), "baseline inventory"),
    "baseline-failed": (KILLED, lambda t: t["baselines"]["cases"].update(
        status="killed", terminal={"kind": "exit", "rc": 1}, witness=cell(t, "cases")["witness"]), "no mutant evidence"),
    "setup-status": (KILLED, lambda t: cell(t, "cases").update(status="setup"), "setup/incomplete"),
    "setup-exit": (KILLED, lambda t: cell(t, "cases")["terminal"].update(rc=2), "requires assertion rc 1"),
    "setup-undecided": (KILLED, lambda t: (cell(t, "cases").pop("witness"), cell(t, "cases").update(
        status="inconclusive", terminal={"kind": "exit", "rc": 2})), "inconclusive cell terminal/witness"),
    "timeout-kill": (KILLED, lambda t: cell(t, "cases")["terminal"].update(kind="timeout"), "no ordinary nonzero exit"),
    "signal-build": (PROVED, lambda t: cell(t, "proofs")["terminal"].update(rc=137), "no ordinary nonzero exit"),
    "pass-with-witness": (SURVIVED, lambda t: cell(t, "cases").update(witness={}), "passing cell terminal/witness"),
    "witness-stage": (KILLED, lambda t: cell(t, "cases")["witness"].update(stage="proofs"), "typed witness"),
    "witness-class": (PROVED, lambda t: cell(t, "proofs")["witness"].update({"class": "unviable"}), "witness class"),
    "witness-outside": (PROVED, lambda t: cell(t, "proofs")["witness"]["diagnostic"].update(file="Other.lean"),
                        "outside the current build closure"),
    "witness-kind": (PROVED, lambda t: cell(t, "proofs")["witness"]["diagnostic"].update(kind="def"), "kind/class mismatch"),
    "witness-local": (BROKEN, lambda t: cell(t, "proofs")["witness"]["diagnostic"].update(file=UPSTREAM),
                      "kind/class mismatch"),
    "outcome-label": (KILLED, lambda t: t["rows"][0].update(outcome="survived"), "row outcome mismatch"),
    "test-without-build": (KILLED, lambda t: t["rows"][0]["cells"].pop("build-cases"), "without its passing mutant build"),
    "other-start": (KILLED, lambda t: cell(t, "build-cases").update({"from": "1" * 64}), "did not start from its producer"),
    "other-tree": (KILLED, lambda t: cell(t, "cases").update({"from": "1" * 64}), "did not start from its producer"),
    "other-baseline": (KILLED, lambda t: t["baselines"]["cases"].update({"from": "1" * 64}), "did not start from its build"),
    "tree-unrecorded": (KILLED, lambda t: cell(t, "build-cases").pop("outputs"), "artifact trees"),
    "retired-stage": (KILLED, lambda t: t["rows"][0]["cells"].update(gone=cell(t, "cases")), "retired/inapplicable stage"),
    "survivor-incomplete": (SURVIVED, lambda t: t["rows"][0]["cells"].pop("proofs"), "mismatch/incomplete"),
    "decisive-extra": (KILLED, lambda t: t["rows"][0]["cells"].update(proofs=dict(cell(t, "cases"))), "stale cell"),
    "unruled": (SURVIVED, lambda t: t["rows"][0].update(ruling=None), "unruled survivor"),
}


def integrity(f, cells, plant, cause):
    context = f.context()
    table = f.table(context, *cells)
    if table["rows"][0]["outcome"] not in T.DECISIVE:
        f.rule(context, table)
    f.check(table, context)
    plant(table)
    return refused(lambda: f.check(table, context), cause)


# Rulings: an edit → the ruling of a survivor whose cells are fresh is refused, or stays (None).


def second_review(f):
    """A verdict slipped in under a signed review."""
    f.document["zero_sites"].append({"id": "other", "ledger": {"path": ".agent/review.md", "anchor": "probe"}})


def ruled(f, **fields):
    f.document["rulings"][0].update(fields)


def reviewed(edit):
    def plant(f):
        edit(f)
        f.review()
    return plant


def new_member(f):
    f.authority["sources"][EXTRA] = ""
    f.authority["groups"]["subject"].append({"source": EXTRA})


RULINGS = {
    "ruling-context": (lambda f: replace(f, UPSTREAM, "open A", "open B"), "stale ruling subject"),
    "ruling-embedded": (lambda f: append(f.root / "c/header.h"), "stale ruling subject"),
    "ruling-option": (lambda f: setattr(f, "lakefile", f.lakefile + "-- option\n"), "stale ruling subject"),
    "ruling-toolchain": (lambda f: f.given.update(toolchain="changed"), "stale ruling subject"),
    "ruling-suite": (lambda f: append(f.root / "data/input"), None),
    "authority-unread": (lambda f: replace(f, "docs/contract.md", "free", "still free"), "review is older than its source"),
    "authority-unsigned": (new_member, "review is older than its source"),
    "authority-other-entry": (reviewed(lambda f: replace(f, "docs/contract.md", "free", "still free")), None),
    "authority-entry": (reviewed(lambda f: replace(f, "docs/contract.md", "f adds", "f subtracts")), "stale ruling authority"),
    "authority-new-entry": (reviewed(lambda f: append(f.root / "docs/contract.md") or replace(
        f, "docs/contract.md", "changed", "- New: maybe.")), "stale ruling authority"),
    "authority-member": (reviewed(new_member), "stale ruling authority"),
    "authority-reviewer": (reviewed(lambda f: f.authority.update(reviewer="author")), "no independent reviewer"),
    "authority-new-contract": (lambda f: (f.root / "docs/contracts/new.md").touch(), "no authority review has read"),
    "authority-swapped": (lambda f: f.authority["groups"]["subject"][0].update(entries=["Other"]), "review-ledger pass"),
    "ruling-citation": (lambda f: append(f.root / "docs/extra.md"), "stale ruling citation"),
    "ruling-verdict": (lambda f: ruled(f, verdict="resource"), "invalid survivor ruling verdict"),
    "ruling-rationale": (lambda f: ruled(f, rationale=" "), "without a rationale"),
    "ruling-reviewer": (lambda f: ruled(f, reviewer="author"), "no independent reviewer"),
    "ledger-anchor": (lambda f: ruled(f, ledger={"path": ".agent/review.md", "anchor": "elsewhere"}), "review-ledger pass"),
    "ledger-revoked": (lambda f: replace(f, ".agent/review.md", "| pass |", "| open |"), "review-ledger pass"),
    "ledger-digest": (second_review, "review-ledger pass"),
}


def rulings(f, plant, cause):
    table = f.table(f.context(), *SURVIVED)
    f.rule(f.context(), table, "unspecified", ["docs/extra.md", f"{SUBJECT}#f"])
    f.check(table, f.context())
    plant(f)
    for ruling in f.document["rulings"]:  # its own key is consistent: only its content can be at fault
        ruling["key"] = R.ruling_key(ruling)

    def judge():
        context = f.context()
        fresh = f.table(context, *SURVIVED)
        fresh["rows"][0]["ruling"] = f.document["rulings"][0]["key"]
        f.check(fresh, context)
    if cause is None:
        judge()
        return "stays current"
    return refused(judge, cause)


# Registry + scope: a configuration that would lose or repeat evidence.

REGISTRY = {
    "build-idle": (lambda f: f.stages.update(idle=build(0, ["idle"], [])), "serves no test"),
    "build-twice": (lambda f: f.stages.update(again=build(5, ["Proofs"], ["subject"])), "share one target set"),
    "test-on-witness": (lambda f: stage(f, "cases", build="proofs"), "needs a registered build"),
    "caps-open": (lambda f: stage(f, "cases", caps={"deadline_s": 0, "memory_mib": 1}), "stage fixed caps"),
    "stage-field": (lambda f: stage(f, "cases", retries=2), "stage registry schema"),
    "group-twice": (lambda f: stage(f, "cases", late=["subject"]), "stage argv/order/groups"),
    "no-stage": (lambda f: (stage(f, "cases", groups=["x"]), stage(f, "proofs", groups=["x"])), "no applicable stage"),
    "ungrouped": (lambda f: (f.root / "Fvapi/New.lean").write_text("def fresh := 1\n"), "declarations omitted"),
    "ungraded-tree": (lambda f: (f.root / "Client.lean").write_text("def fresh := 1\n"), "declarations omitted"),
    "ungraded-gone": (lambda f: (f.root / "Proofs.lean").unlink(), "ungraded tree without a source"),
    "wrapped": (lambda f: replace(f, SUBJECT, "def f", "mutual\n def f"), "declaration inventory mismatch"),
    "zero-missing": (lambda f: f.sites.update(chosen=0), "zero-site ruling inventory changed"),
}


def registry(f, plant, cause):
    def judge():
        context = f.context()
        f.rulings(context).zero_sites(SCOPE.inventory(f.root, context.listings))
    judge()
    plant(f)
    return refused(judge, cause)


# The orchestrator: which cells run, what a run may keep, what a replay compares.


class Scripted(RUN.Cells):
    """Executions that follow a script: stage → status of the mutant's cell; `marks` = its other bytes."""

    def __init__(self, context, table, script, marks):
        super().__init__(context, table)
        self.script, self.marks, self.ran = script, marks, []

    def execute(self, row, name, artifacts, output=None):
        expected = self.context.baselines[name] if row is None else self.context.expect(row, name)
        self.ran.append(name if row is not None else "baseline " + name)
        cell = evidence(expected, "pass" if row is None else self.script.get(name, "pass"))
        if artifacts is not None:
            cell["from"] = artifacts["sha256"]
        if output is not None and "outputs" in cell:
            output.mkdir()
            (output / "product").write_text(self.marks.get(self.ran[-1], name))
            cell["outputs"] = RUN.CELL.tree_sha256(output)
        self.record(expected, cell, T.cell_id(expected["mutant"], name))
        return cell


def run(f, table, script, *, every=False, marks=None) -> Any:
    """One update of the fixture's mutant: the table it would publish, the cells it ran, its errors."""
    context = f.context()
    cells = Scripted(context, table, script, marks or {})
    args = argparse.Namespace(group=None, match=None, workers=1, errors=9, seconds=60, all=every)
    with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()):
        kept, errors, _ = D.update(context, cells, table, args)
    baselines = {name: cells.known[None, name][expected["key"]] for name, expected in context.baselines.items()}
    return D.assemble(context, kept, baselines, f.rulings(context), {}), cells.ran, errors


def expect(observed, wanted, what):
    if observed != wanted:
        raise ValueError(f"{what}: {observed}, wanted {wanted}")


def pipeline_end(f):
    table, ran, _ = run(f, T.empty_table(), {"cases": "killed"})
    expect([n for n in ran if " " not in n], ["build-cases", "cases"], "cells of a mutant its first test kills")
    f.check(table, f.context())
    return "the first decisive cell ends the pipeline; its row checks"


def pipeline_survivor(f):
    table, ran, _ = run(f, T.empty_table(), {})
    expect([n for n in ran if " " not in n], ["build-cases", "cases", "proofs"], "cells of a survivor")
    return refused(lambda: f.check(table, f.context()), "unruled survivor")


def pipeline_undecided(f):
    table, ran, _ = run(f, T.empty_table(), {"build-cases": "inconclusive"})
    expect([n for n in ran if " " not in n], ["build-cases", "proofs"], "cells after an undecided build")
    expect(table["rows"][0]["outcome"], "inconclusive", "outcome after an undecided build")
    return refused(lambda: f.check(table, f.context()), "unruled survivor")


def pipeline_granular(f):
    (f.root / ".lake/mutation/exec").mkdir(parents=True)
    (f.root / ".lake/mutation/exec/stale.tsv").write_text("old\tnative\tkilled\ttest:cases\t0\n")
    table, _, _ = run(f, T.empty_table(), {})
    expect(run(f, table, {})[1], [], "cells run again without a change")
    append(f.root / "data/input")
    # The build is current; its tree lived as long as its pipeline.
    expect(run(f, table, {})[1], ["baseline cases", "build-cases", "cases"], "cells run after a suite edit")
    return "only the edited suite's cells (+ the build they start from) run again; the native cache is no source"


def pipeline_first(f):
    table, _, _ = run(f, T.empty_table(), {"proofs": "killed"})
    append(f.root / UPSTREAM)
    ran = [n for n in run(f, table, {"proofs": "killed"})[1] if " " not in n]
    expect(ran, ["proofs"], "cells of a stale mutant its proofs killed before")
    return "the previous killer runs first"


def drift(f, script, marks, cause):
    table, _, _ = run(f, T.empty_table(), {})
    again, _, errors = run(f, table, script, every=True, marks=marks)
    if len(errors) != 1 or cause not in errors[0] or again["rows"]:
        raise ValueError(f"drift kept its credit: {errors} {again['rows']}")
    _, _, later = run(f, table, {})
    if len(later) != 1 or "undiagnosed drift" not in later[0]:
        raise ValueError(f"a later run forgot the drift: {later}")
    (f.cache / "drift.jsonl").unlink()
    expect(run(f, table, {})[2], [], "errors once the drift is diagnosed")
    return errors[0][:120]


def drift_baseline(f):
    table, _, _ = run(f, T.empty_table(), {})
    refused(lambda: run(f, table, {}, every=True, marks={"baseline build-cases": "other bytes"}), "two build trees")
    return refused(lambda: D.undiagnosed(table, RUN.Cells(f.context(), table)), "undiagnosed drift: baseline/build-cases")


def journal(f, tail, cause):
    table, ran, _ = run(f, T.empty_table(), {})
    path = f.cache / "cells.jsonl"
    complete = path.read_bytes()
    expect(len(complete.splitlines()), len(ran), "durable records")
    path.write_bytes(complete + tail)
    if cause is None:
        expect(run(f, T.empty_table(), {})[1], [], "cells run beside a complete prefix")
        expect(path.read_bytes(), complete, "journal after an incomplete record")
        return "the durable prefix stays; the cut record leaves"
    return refused(lambda: run(f, T.empty_table(), {}), cause)


def replayed(f, selected, forge):
    """G4 over a table of many cells, one of them forged."""
    context = f.context()
    table = f.table(context, *SURVIVED)
    names = sorted(T.cells_of(table))

    class Replay:
        def replay(self, row, name):
            held = table["baselines"] if row is None else table["rows"][0]["cells"]
            return copy.deepcopy(held[name])

    D.replay_sample(table, K.canonical(table), context, Replay())
    for tries in range(200):
        forged = copy.deepcopy(table)
        forged["manifests"] = {str(tries): {}}  # any byte moves the sample
        target = T.cells_of(forged)[names[0]][2]
        forge(target)
        raw = K.canonical(forged)
        if (names[0] in T.sampler(names, raw)) == selected:
            if selected:
                return refused(lambda table=forged, raw=raw: D.replay_sample(table, raw, context, Replay()), "G4")
            D.replay_sample(forged, raw, context, Replay())
            return "outside the sample: left to the refresh (drift-status)"
    raise ValueError("no sample with the wanted membership")


def forged_status(cell):
    cell.update(status="inconclusive")


def tracked_write(f):
    D.ROOT = f.root
    subprocess.run(["git", "init", "-q"], cwd=f.root, check=True)
    subprocess.run(["git", "add", "."], cwd=f.root, check=True)
    before = D.tracked()
    D.assert_read_only(before, set())
    append(f.root / "data/input")
    D.assert_read_only(before, {"data/input"})
    return refused(lambda: D.assert_read_only(before, set()), "G5 tracked inputs changed")


def staged_inputs(f):
    """The checkout moved after its bytes were keyed, before a cell copied them."""
    context = f.context()
    cells = RUN.Cells(context, T.empty_table())
    cells.snapshot("cases")
    append(f.root / "data/input")
    return refused(lambda: RUN.Cells(context, T.empty_table()).snapshot("cases"), "staged inputs differ from their key")


def changed_label(f):
    table, _, _ = run(f, T.empty_table(), {})
    append(f.root / "adapter.py")
    context = f.context()
    output = io.StringIO()
    with contextlib.redirect_stderr(output):
        D.explain(table, context, RUN.Cells(context, table))
    expect(output.getvalue(), "mutation: stale cases: S/adapter-closure/fs/adapter.py\n", "the named change")
    return output.getvalue()


def ruling_defect(f):
    context = f.context()
    f.rule(context, f.table(context, *SURVIVED))
    return refused(lambda: f.check(f.table(context, *KILLED), context), "equivalent mutant killed")


def ruling_renewed(f):
    """R3: an amended ruling reaches its reviewer with the old text + every difference, even when the
    archive is lost; without any record of the old text it is refused."""
    context = f.context()
    table = f.table(context, *SURVIVED)
    f.rule(context, table)
    old = copy.deepcopy(f.document["rulings"][0])
    f.rulings(context).archive()
    ruled(f, rationale="amended")
    f.sign(f.table(context, *SURVIVED))
    current = f.rulings(context)
    expect(current.prior(old["key"]), old, "the archived ruling")
    packet, = current.packets(table)
    if packet["old_ruling"] != old or [d["field"] for d in packet["ruling_diff"]] != ["key", "rationale"]:
        raise ValueError(f"packet without the old text or its difference: {packet}")
    (f.cache / "ruling-archive" / (old["key"] + ".json")).unlink()
    subprocess.run(["git", "init", "-q"], cwd=f.root, check=True)
    subprocess.run(["git", "-c", "user.name=probe", "-c", "user.email=probe@invalid", "-c", "core.hooksPath=/dev/null",
                    "commit", "-q", "--allow-empty", "-m", "control"], cwd=f.root, check=True)
    return refused(lambda: current.prior(old["key"]), "prior ruling body unavailable")


def zero_site(f, plant, cause):
    f.sites["chosen"] = 0
    covered = {"path": "tests/Cases.lean", "name": "import Fvapi.Subject"}
    f.rule(f.context(), {"rows": []}, zero_sites=[
        {"id": f"{UPSTREAM}:chosen", "covered_by": covered, "rationale": "control"}])

    def judge():
        context = f.context()
        f.rulings(context).zero_sites(SCOPE.inventory(f.root, context.listings))
    judge()
    append(f.root / "docs/contract.md")
    judge()
    plant(f)
    return refused(judge, cause)


def qualified(f, plant, cause):
    context = f.context()
    record = {"checks": {name: {"signature": Q.check_signature(context, name), "log": "0" * 64} for name in Q.CHECKS},
              "stages": {name: {"signature": Q.signature(context, name), "log": "0" * 64, "key": "0" * 64,
                                "outputs": "0" * 64} for name in context.stages}}
    document = Q.empty()
    for platform in Q.PLATFORMS:
        document = Q.merge(document, {"platform": platform, **copy.deepcopy(record)}, context.stages)
    Q.validate(document, context)
    plant(f, document)
    return refused(lambda: Q.validate(document, f.context()), cause)


def edited_control(f, _document):
    (f.root / "tests/mutation").mkdir()
    (f.root / "tests/mutation/cell.py").touch()


def caps_ruled(f):
    f.context()
    measured = [{"stages": {"cases": {"wall_ms": wall, "memory_peak_bytes": peak << 20}}}
                for wall, peak in ((30_000, 100), (41_000, 900))]
    expect(Q.write_caps(f.root, measured), ["cases: {'deadline_s': 123, 'memory_mib': 1800}"], "caps of two hosts")
    expect(Q.write_caps(f.root, measured), [], "caps written twice")
    expect(K.load_stages(f.root)["cases"]["caps"], {"deadline_s": 123, "memory_mib": 1800}, "registry caps")
    return "3 x the largest wall, 2 x the largest peak over the hosts"


def sampler(f):
    gold = json.loads((ROOT / "verify/mutation/sampler-golden.json").read_bytes())
    for row in gold["cases"]:
        expect(T.sampler(row["identities"], row["table"].encode()), row["selected"], "sampler golden")
    return refused(lambda: T.sampler(["a", "a"], b""), "duplicate sampler cell")


def canonical(f):
    path = f.root / "table.json"
    path.write_bytes(K.canonical(T.empty_table()))
    T.read_document(path)
    path.write_text('{"schema":1,"schema":1}\n')
    refused(lambda: T.read_document(path), "duplicate JSON member")
    path.write_text(json.dumps(T.empty_table(), indent=2))
    return refused(lambda: T.read_document(path), "noncanonical encoding")


def umask(f):
    """Snapshot + cache modes are keyed inputs: the caller's mask must not reach them."""
    modes = set()
    for mask in (0o022, 0o077):
        previous = os.umask(mask)
        try:
            refused(lambda: D.main(["check", "--all"]), "only update takes a selection")
            (f.root / f"made-{mask}").touch()
        finally:
            os.umask(previous)
        modes.add((f.root / f"made-{mask}").stat().st_mode & 0o777)
    expect(modes, {0o644}, "file modes under two caller masks")
    return "both callers' files read 0644"


def script(path, *arguments):
    def judge(_f):
        result = subprocess.run([sys.executable, "-I", "-B", path, *arguments], cwd=ROOT, capture_output=True, text=True)
        if result.returncode:
            raise ValueError(result.stdout + result.stderr)
        return result.stdout.strip().splitlines()[-1]
    return judge


OTHER = {
    "pipeline-end": pipeline_end, "pipeline-survivor": pipeline_survivor, "pipeline-undecided": pipeline_undecided,
    "pipeline-granular": pipeline_granular, "pipeline-first": pipeline_first,
    "drift-status": lambda f: drift(f, {"cases": "killed"}, {}, "status/witness-class drift"),
    "drift-tree": lambda f: drift(f, {}, {"build-cases": "other bytes"}, "two build trees"),
    "drift-baseline": drift_baseline, "journal-tail": lambda f: journal(f, b'{"cut', None),
    "journal-corrupt": lambda f: journal(f, b"not-json\n", "corrupt journal"),
    "g4-selected": lambda f: replayed(f, True, forged_status), "g4-unselected": lambda f: replayed(f, False, forged_status),
    "g4-key": lambda f: replayed(f, True, lambda cell: cell.update(key="0" * 64)),
    "tracked-write": tracked_write, "ruling-defect": ruling_defect, "ruling-renewed": ruling_renewed,
    "caps-rule": caps_ruled,
    "zero-declaration": lambda f: zero_site(f, lambda f: replace(f, UPSTREAM, "Nat := A.pick", "Nat := id A.pick"),
                                            "stale zero-site ruling"),
    "zero-cover": lambda f: zero_site(f, lambda f: append(f.root / "tests/Cases.lean"), "stale zero-site ruling"),
    "zero-case": lambda f: zero_site(f, lambda f: replace(f, "tests/Cases.lean", "import Fvapi.Subject", "-- gone"),
                                     "covering case not found"),
    "staged-inputs": staged_inputs, "changed-label": changed_label, "sampler": sampler, "canonical": canonical, "umask": umask,
    "qualified-host": lambda f: qualified(f, lambda _, d: d["platforms"].pop("ci"), "incomplete: ci"),
    "qualified-stage": lambda f: qualified(f, lambda f, _: append(f.root / "adapter.py"), "stale S/E/X: vflab/cases"),
    "qualified-core": lambda f: qualified(f, lambda f, _: f.given.update(engine="other"), "incomplete: vflab/raw_status"),
    "qualified-control": lambda f: qualified(f, edited_control, "incomplete: vflab/boundary"),
    "qualified-tree": lambda f: qualified(f, lambda _, d: d["platforms"]["ci"]["stages"]["facts"].update(
        outputs="1" * 64), "two hosts, two build trees: facts"),
    "build-graph": script("tests/mutation/invalidation.py"), "source-pins": script("tests/mutation/renovate.py"),
    "probe-registry": script("tests/mutation/probe-registry.py"),
}
PROJECTION = ("direct", "helper", "unrelated", "owner", "claim-owner", "package", "input-file", "macro", "elab",
              "missing-import", "m7")


def projection(case):
    """K6 on the real Lake: control, plant, restored."""
    def judge(_f):
        runs = [subprocess.run([sys.executable, "-I", "-B", "tests/mutation/projection.py", case, *plant], cwd=ROOT,
                               capture_output=True, text=True) for plant in ([], ["--plant"], [])]
        want, cause = {"unrelated": (0, "current unrelated"), "macro": (2, "unsupported command kind"),
                       "elab": (2, "unsupported command kind"), "missing-import": (2, "unresolved project import")
                       }.get(case, (1, "stale"))
        planted = runs[1].stdout + runs[1].stderr
        if [r.returncode for r in runs] != [0, want, 0] or cause not in planted:
            raise ValueError(f"rc {[r.returncode for r in runs]}, wanted 0 {want} 0 naming {cause}: {planted}")
        return cause
    return judge


CASES = {
    **{name: lambda f, case=case: currency(f, *case) for name, case in CURRENCY.items()},
    **{name: lambda f, case=case: integrity(f, *case) for name, case in TABLES.items()},
    **{name: lambda f, case=case: rulings(f, *case) for name, case in RULINGS.items()},
    **{name: lambda f, case=case: registry(f, *case) for name, case in REGISTRY.items()},
    **OTHER, **{"projection-" + case: projection(case) for case in PROJECTION},
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", choices=(*CASES, "all", "list"))
    args = parser.parse_args()
    if len(CASES) != sum(map(len, (CURRENCY, TABLES, RULINGS, REGISTRY, OTHER, PROJECTION))):
        raise ValueError("two probes share a name")
    if args.case == "list":
        print("\n".join(CASES))
        return 0
    failed = 0
    for name in CASES if args.case == "all" else (args.case,):
        try:
            with tempfile.TemporaryDirectory(prefix="fvapi-mutation-probe-") as directory:
                detail = CASES[name](Fixture(Path(directory)))
            print(f"PROBE mutation-{name}: fired ({' '.join(detail.split())})", flush=True)
        except Exception as error:  # a probe that breaks is a probe that did not fire
            print(f"PROBE mutation-{name}: FAILED ({type(error).__name__}: {error})", flush=True)
            failed += 1
    print(f"mutation-probes: failed={failed} of {len(CASES) if args.case == 'all' else 1}")
    return int(failed > 0)


if __name__ == "__main__":
    sys.exit(main())
