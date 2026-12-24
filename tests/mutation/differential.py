#!/usr/bin/env python3
"""The harness end to end on a small package beside the pinned native engine: the same verdict for
every mutant whatever stale build the checkout holds, one verdict whatever order a build reports its
errors in, reviewers' rulings to a check that passes, and only stale cells executed again."""

import contextlib
import hashlib
import importlib.util
import io
import json
from pathlib import Path
import shutil
import subprocess

SPEC = importlib.util.spec_from_file_location("mutation_support", Path(__file__).with_name("support.py"))
if SPEC is None or SPEC.loader is None:
    raise ValueError("control support unavailable")
S = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(S)

DOWN = "import Fvapi.Subject\ndef ordinary : Fin Subject.bound := ⟨0, by decide⟩\n"
FILES = {
    ".gitignore": ".lake/\n.tools\nresults.tsv\nrulings.tsv\n",
    "lakefile.lean": "import Lake\nopen Lake DSL\n\npackage sample\n\nlean_lib Fvapi where\n"
                     "  roots := #[`Fvapi.Subject, `Fvapi.Down]\n\nlean_lib Proofs\n\n"
                     "lean_exe sample where\n  root := `Main\n",
    "lake-manifest.json": '{"version":"1.3.0","packagesDir":".lake/packages","packages":[],"name":"sample",'
                          '"lakeDir":".lake","fixedToolchain":false}\n',
    "Fvapi/Subject.lean": "namespace Subject\ndef inc (n : Nat) : Nat := n + 1\ntheorem inc_zero : inc 0 = 1 := rfl\n"
                          "def flag (x : Bool) : Bool := if x then true else false\n"
                          "def index : Fin 2 := ⟨1, by decide⟩\ndef bound : Nat := 1\ndef ignored : Nat := 3\n"
                          "def same (n : Nat) : Nat := n\nend Subject\n",
    "Fvapi/Down.lean": DOWN,
    "Proofs.lean": "import Fvapi.Subject\ntheorem downstream : Subject.bound = 1 := rfl\n",
    "Main.lean": "import Fvapi.Down\n\ndef main : IO UInt32 :=\n"
                 "  pure (if Subject.flag true && !Subject.flag false && Subject.index.val == 1 then 0 else 1)\n",
    "docs/contract.md": "# Sample\n\n## Behaviour\n\n- Ignored: its value is open.\n- Other (unselected): free.\n",
    ".agent/review.md": "",
}
GROUPS = {"subject": ["Fvapi/Subject.lean"], "rest": ["Fvapi/Down.lean", "Main.lean"]}
CAPS = {"deadline_s": 300, "memory_mib": 4096}
CONTRACT, BEHAVIOUR = "docs/contract.md", "docs/contract.md#Behaviour"
AUTHORITY = {"schema": 3, "reviewer": "reviewer-0", "outside": {}, "sources": {
    BEHAVIOUR: hashlib.sha256(("## Behaviour" + FILES[CONTRACT].split("## Behaviour")[1]).encode()).hexdigest(),
    CONTRACT: hashlib.sha256(FILES[CONTRACT].encode()).hexdigest()},
    "groups": {"subject": [{"source": BEHAVIOUR, "entries": ["Ignored"]}], "rest": [{"source": CONTRACT}]}}


def build_stage(order, targets, roots, groups):
    return {"schema": 2, "kind": "build", "order": order, "targets": targets, "roots": roots, "inputs": [],
            "caps": CAPS, "groups": groups}


STAGES = {
    "facts": build_stage(0, ["Fvapi"], ["Fvapi.Subject", "Fvapi.Down"], []),
    "build-sample": build_stage(0, ["sample"], ["Main"], []),
    "sample": {"schema": 2, "kind": "test", "order": 10, "build": "build-sample", "argv": [".lake/build/bin/sample"],
               "helpers": [], "inputs": [], "env": {}, "tools": [], "profile": "p7b-systemd-v1", "caps": CAPS,
               "groups": ["subject", "rest"], "late": []},
    "proofs-sample": build_stage(20, ["Proofs"], ["Proofs"], ["subject"]),
}
NATIVE = {
    "srcRoots": ["Fvapi/Subject.lean", "Fvapi/Down.lean", "Proofs.lean", "Main.lean"], "exclude": [],
    "exeRoots": ["Main"], "proofRoots": ["Proofs"], "exes": ["sample"], "shared": [], "keyFiles": [], "tools": [],
    "versions": [], "tests": [{"name": "sample", "cmd": [".lake/build/bin/sample"], "exeRoots": ["Main"], "files": []}],
    "groups": [{"name": name, "dirs": files, "reachFrom": [], "within": "",
                "stages": ["module", "exes", "test:sample", *(["proofs"] if name == "subject" else [])]}
               for name, files in GROUPS.items()],
    "results": "results.tsv", "rulings": "rulings.tsv", "cacheDir": ".lake/mutation", "workers": 1, "minLimit": 5,
    "spotChecks": 0, "memLimitMiB": 8192,
}


def run(argv, root, **options):
    result = subprocess.run(argv, cwd=root, stdin=subprocess.DEVNULL, capture_output=True, text=True, check=False,
                            **options)
    if result.returncode:
        raise ValueError(f"{argv[:3]} rc {result.returncode}: {(result.stdout + result.stderr)[-3000:]}")
    return result.stdout


def package(root, tools):
    names = subprocess.run(["git", "ls-files", "-co", "--exclude-standard", "-z", "tools"], cwd=S.ROOT,
                           capture_output=True, check=True).stdout.decode().split("\0")
    for name in [*names, "lean-toolchain", "verify/capsule.lock", "verify/profile.json"]:
        if (S.ROOT / name).is_file():  # a deleted file stays listed until the commit
            (root / name).parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(S.ROOT / name, root / name)
    (root / ".tools").symlink_to(tools)
    for name, text in FILES.items():
        (root / name).parent.mkdir(parents=True, exist_ok=True)
        (root / name).write_text(text)
    registry = root / "verify/mutation"
    (registry / "stages").mkdir(parents=True)
    documents = {
        "config.json": {"schema": 3, "exe_roots": ["Main"], "groups": GROUPS, "cache": ".lake/mutation/p7b",
                        "ungraded": {"lakefile.lean": "build", "Proofs.lean": "proofs", "tools": "harness"},
                        **{key: f"verify/mutation/{name}.json" for key, name in (
                            ("results", "table"), ("rulings", "rulings"), ("qualification", "qualification"))}},
        "table.json": {"schema": "fvapi.mutation.table.v3", "sampler": "sha256-rank-v1", "rows": [], "baselines": {},
                       "manifests": {}},
        "rulings.json": {"schema": "fvapi.mutation.rulings.v3", "rulings": [], "zero_sites": []},
        "qualification.json": {"schema": 3, "platforms": {}},
        "authority.json": AUTHORITY,
        **{f"stages/{name}.json": {"name": name, **stage} for name, stage in STAGES.items()}}
    for name, value in documents.items():
        (registry / name).write_text(json.dumps(value, sort_keys=True, separators=(",", ":")) + "\n")
    run(["git", "init", "-q"], root)
    run(["git", "add", "."], root)


def place(killer):
    """Where a verdict fell, without the native stage's name: FILE:LINE or the test."""
    return killer.split(" ", 1)[-1].removeprefix("test:")


def native_verdicts(root, capsule):
    (root / ".lake").mkdir(exist_ok=True)
    config = root / ".lake/native.json"
    config.write_text(json.dumps(NATIVE))
    result = subprocess.run(["lake", "env", str(capsule / "fva/.lake/build/bin/fvamut"), "fresh", "--config",
                             str(config)], cwd=root, stdin=subprocess.DEVNULL, capture_output=True, text=True, check=False)
    if result.returncode not in (0, 1):
        raise ValueError(f"native engine rc {result.returncode}: {(result.stdout + result.stderr)[-3000:]}")
    rows = [line.split("\t") for line in (root / "results.tsv").read_text().splitlines() if line and line[0] != "#"]
    return {row[0]: (row[2], None if row[2] == "survived" else place(row[3])) for row in rows}


def poison(root, context):
    """The checkout's own build, left stale: its Down holds a theorem on the line of the source's def."""
    source = root / "Fvapi/Down.lean"
    source.write_text("import Fvapi.Subject\ntheorem ordinary : 0 < Subject.bound := by decide\n")
    run(["lake", "build", "sample"], root)
    source.write_text(DOWN)
    facts = context.select("ranges", {"path": str(root / ".lake")}, '["Fvapi.Down"]', '["Fvapi.Down"]')
    if [row[2] for row in facts["Fvapi.Down"] if row[0] == 2] != ["theorem"]:
        raise ValueError(f"the stale build does not hold its plant: {facts}")


def orders(root, driver, context, work):
    """Two modules fail on their own: the verdict may not depend on which one Lake reports first."""
    listing = next(json.loads(path.read_bytes()) for path in (context.cache / "listings").iterdir()
                   if any(e["file"] == "Fvapi/Subject.lean" for e in json.loads(path.read_bytes())["mutants"]))
    edit = next(e for e in listing["mutants"] if e["decl"] == "Subject.bound")
    paths = {name: work / f"{name}.json" for name in ("listing", "ranges", "request")}
    paths["listing"].write_text(json.dumps(listing))
    paths["ranges"].write_text(json.dumps({"Fvapi.Down": [[2, 2, "def", "ordinary"]],
                                           "Proofs": [[2, 2, "theorem", "downstream"]]}))
    selector = driver.RUN.CELL.Selector([*context.lean, str(root / "tools/lean/MutRun.lean")],
                                        {**context.environment, "LEAN_PATH": context.engine_path()})
    errors = ["error: Fvapi/Down.lean:2:41: planted", "error: Proofs.lean:2:42: planted"]
    seen = []
    for lines in (errors, errors[::-1], errors[:1], errors[1:]):
        log = work / "build.log"
        log.write_text("\n".join([*lines, "error: build failed"]) + "\n")
        paths["request"].write_text(json.dumps({
            "stage": {"name": "order", "kind": "build"}, "terminal": {"kind": "exit", "rc": 1}, "mutant": edit,
            "log": str(log), "sources": str(root), "listing": str(paths["listing"]), "ranges": str(paths["ranges"])}))
        answer = selector.ask("classify", paths["request"])
        seen.append((answer["status"], (answer.get("witness") or {}).get("killer")))
    proof, broken = ("killed", "order Proofs.lean:2"), ("downstream-unviable", "order Fvapi/Down.lean:2")
    if seen != [proof, proof, broken, proof]:
        raise ValueError(f"classification follows the report order: {seen}")


def differential(work):
    root = work / "package"
    root.mkdir()
    package(root, S.ROOT / ".tools")
    capsule = Path(run(["bash", "tools/build-capsule.sh"], root).strip())
    native = native_verdicts(root, capsule)
    driver = S.load("package_mutation", root / "tools/mutation.py")
    config = json.loads((root / "verify/mutation/config.json").read_bytes())
    cache = root / config["cache"]
    cache.mkdir(parents=True)

    def expected():
        return driver.RUN.Context(driver.SCOPE.source_files(root, config["groups"], config["ungraded"]),
                                  config["exe_roots"], capsule, cache)

    context = expected()
    poison(root, context)
    journal = cache / "raw.jsonl"
    table_path = root / "verify/mutation/table.json"

    def harness(*argv, want=0):
        """One run of the orchestrator → its output + how many cells it executed."""
        before = len(journal.read_bytes().splitlines()) if journal.exists() else 0
        output = io.StringIO()
        with contextlib.redirect_stdout(output):
            rc = driver.main(list(map(str, argv)))
        if rc != want:
            raise ValueError(f"{argv}: rc {rc}, wanted {want}: {output.getvalue()[-3000:]}")
        return output.getvalue(), len(journal.read_bytes().splitlines()) - before

    harness("update", "--workers", "3", want=1)  # its survivors have no ruling yet
    rows = {row["id"]: row for row in json.loads(table_path.read_bytes())["rows"]}
    observed = {}
    for identity, row in rows.items():
        witness = next((cell["witness"] for cell in row["cells"].values() if "witness" in cell), None)
        observed[identity] = (row["outcome"], None if witness is None else place(witness["killer"]))
    if observed != native:
        raise ValueError("verdicts differ from the native engine: " + json.dumps(
            {i: [native.get(i), observed.get(i)] for i in sorted(native.keys() | observed.keys())
             if native.get(i) != observed.get(i)}))
    classes = {outcome for outcome, _ in native.values()}
    if classes != {"killed", "survived", "unviable", "downstream-unviable"}:
        raise ValueError(f"the package no longer reaches every verdict: {classes}")
    print(f"differential: {len(native)} mutants, verdicts of {sorted(classes)} equal the native engine's", flush=True)
    orders(root, driver, context, work)
    print("differential: one verdict for both report orders", flush=True)

    harness("packets", "--output", work / "packets.json")
    packets = json.loads((work / "packets.json").read_bytes())["packets"]
    survivors = {identity for identity, row in rows.items() if row["outcome"] == "survived"}
    if {packet["id"] for packet in packets} != survivors:
        raise ValueError(f"packets are not the survivors: {packets}")
    zero = json.loads(harness("list")[0])["zero_sites"]
    (work / "verdicts.json").write_text(json.dumps({
        "reviewer": "reviewer-0", "anchor": "sample", "rulings": [
            {"id": name, "verdict": "unspecified" if "ignored" in name else "equivalent", "rationale": "control",
             "citations": ["docs/contract.md", "Fvapi/Subject.lean#Subject.inc"]} for name in sorted(survivors)],
        "zero_sites": [{"id": name, "covered_by": {"path": "Main.lean", "name": "Subject"}, "rationale": "control"}
                       for name in zero]}))
    signed = {"mutation-authority": driver.K.value_sha(AUTHORITY)}

    def sign():
        (root / ".agent/review.md").write_text("".join(
            f"| {anchor} | synthetic | pass | reviewer-0 sha256={digest} |\n" for anchor, digest in signed.items()))

    sign()
    signed.update(json.loads(harness("rule", work / "verdicts.json")[0]))
    sign()
    _, executed = harness("update")
    if executed:
        raise ValueError(f"a ruling made {executed} cells execute again")
    context = expected()
    for platform in driver.Q.PLATFORMS:
        record = work / f"{platform}.json"
        harness("qualify", "--platform", platform, "--no-checks", "--output", record)
        evidence = json.loads(record.read_bytes())
        evidence["checks"] = {name: {"signature": driver.Q.check_signature(context, name), "log": "0" * 64}
                              for name in driver.Q.CHECKS}
        record.write_bytes(driver.K.canonical(evidence))
        harness("merge", record)
    report, executed = harness("check")
    if executed < 3:
        raise ValueError(f"the check replayed {executed} cells")
    print("differential: rulings, qualification + a full check pass: " + report.strip(), flush=True)

    harness("list")
    (root / "docs/unrelated.md").write_text("no stage names this file\n")
    _, silent = harness("update")
    (root / "Proofs.lean").write_text(FILES["Proofs.lean"] + "-- a comment\n")
    _, executed = harness("update")
    owed = 1 + sum("proofs-sample" in row["cells"] for row in rows.values())
    if silent or executed != owed:
        raise ValueError(f"executed again: {silent} cells after an unrelated file, {executed} after a proof file "
                         f"that {owed} depend on")
    print(f"differential: an edited proof file re-executes its {owed} cells alone", flush=True)


if __name__ == "__main__":
    raise SystemExit(S.main(differential))
