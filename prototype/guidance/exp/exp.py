#!/usr/bin/env python3
"""PROTOTYPE guidance experiment (distant relatives): does material retrieved from OTHER fva subjects
help an agent prove a held-out lemma of one subject? Protocol = ../README.md "Experiment".
  exp.py tasks  [--n N] [--seed S]    sample tasks from the public fva clone → HOME/tasks.json
  exp.py verify                       each task: the stub must fail, the original proof must pass
  exp.py run TASK ARM [--model M] [--tag pilot-]   one agent run (ARM = bare | guided) → HOME/runs/[TAG]TASK-ARM/
  exp.py summary                      table over HOME/runs (void-* dirs skipped)
  exp.py --set module …               the harder set: a module's helper lemmas removed, its last theorem =
                                      the goal (tasks → verify --prune N → run → summary; HOME/runs-module)
HOME = ~/.cache/fvapi-guidance-exp (outside every repository: an agent run must not see a CLAUDE.md);
fva = HOME/fva (git clone of https://github.com/veriformatics/fva at COMMIT). No LLM in retrieval."""

import argparse
import base64
import json
import math
import os
import random
import re
import shutil
import subprocess
import sys
import time
from collections import Counter
from pathlib import Path

COMMIT = "0f4683bd30c4f3ce8f3a765760258a77ee85dbb1"
HOME = Path(os.environ.get("FVAPI_EXP_HOME", Path.home() / ".cache/fvapi-guidance-exp"))
ROOT = Path(__file__).resolve().parents[3]
TARGET, SUBJECTS = "EdgerCpm", "FVATest/Subjects"
DECL = re.compile(r"(?:private |protected )?(?:theorem|lemma) (\S+)")
WORD = re.compile(r"[A-Za-z_][A-Za-z0-9_.']*")
FORBIDDEN = re.compile(r"\b(sorry|admit|axiom|native_decide|implemented_by|extern|unsafe|debug\.skipKernelTC)\b")
MIN_PROOF, MAX_PROOF, TOP_K, MAX_TURNS, WALL = 10, 60, 5, 40, 1500
# module set: per module the theorem with the heaviest in-module helper closure = the goal; that closure
# (statements + proofs) is removed, the file is cut after the goal, the other theorems stay
MODULE = {"min_removed": 2, "min_lines": 60, "top_files": 2, "file_cap": 300, "max_turns": 80, "wall": 2700}
MARK = "-- Helper lemmas go between this line and the theorem below."
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
SET = "lemma"
TOOLS = ["Bash", "Read", "Edit", "Write", "Grep", "Glob"]


def theorems(path):
    """(name, start, proof_start, end) per theorem whose statement ends a line with `:= by`."""
    lines = path.read_text().split("\n")
    for i, line in enumerate(lines):
        m = DECL.match(line)
        if not m:
            continue
        end = next((j for j in range(i + 1, len(lines)) if lines[j] and not lines[j][0].isspace()), len(lines))
        by = next((j for j in range(i, end) if lines[j].rstrip().endswith(":= by")), None)
        if by is not None:
            while end > by + 1 and not lines[end - 1].strip():
                end -= 1
            yield m.group(1), i, by + 1, end, lines


def decl_top(lines, start):
    """A declaration's first line including its attribute line + docstring block."""
    if start and lines[start - 1].startswith("@["):
        start -= 1
    if start and lines[start - 1].rstrip().endswith("-/"):
        k = start - 1
        while k >= 0 and not lines[k].startswith("/--"):
            k -= 1
        start = k if k >= 0 else start
    return start


def fva():
    root = HOME / "fva"
    head = subprocess.run(["git", "-C", str(root), "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
    if head != COMMIT:
        sys.exit(f"exp: {root} is not fva@{COMMIT[:12]} (git clone https://github.com/veriformatics/fva + checkout)")
    return root


def corpus(root):
    docs = []
    for path in sorted((root / SUBJECTS).glob("*/*.lean")):
        if path.parent.name == TARGET or path.name == "Lifted.lean":
            continue
        for name, start, _, end, lines in theorems(path):
            text = "\n".join(lines[start:end])
            docs.append({"where": f"{path.relative_to(root)}:{start + 1}", "name": name, "text": text, "tokens": Counter(WORD.findall(text))})
    return docs


def retrieve(statement, docs):
    """BM25 (k1 1.2, b 0.75) of the statement's identifiers against each library theorem (statement + proof)."""
    query = set(WORD.findall(statement))
    n, avg = len(docs), sum(sum(d["tokens"].values()) for d in docs) / len(docs)
    df = Counter(t for d in docs for t in d["tokens"] if t in query)
    scored = []
    for d in docs:
        size = sum(d["tokens"].values())
        score = sum(math.log(1 + (n - df[t] + 0.5) / (df[t] + 0.5)) * d["tokens"][t] * 2.2 / (d["tokens"][t] + 1.2 * (0.25 + 0.75 * size / avg))
                    for t in query if d["tokens"][t])
        scored.append((score, d["where"], d))
    return [d for _, _, d in sorted(scored, key=lambda x: (-x[0], x[1]))[:TOP_K]]


def cmd_tasks(args):
    root, pool = fva(), []
    for path in sorted((root / SUBJECTS / TARGET).glob("*.lean")):
        if path.name in ("Lifted.lean", "Spec.lean", "Contract.lean"):
            continue
        for name, start, proof, end, lines in theorems(path):
            if MIN_PROOF <= end - proof <= MAX_PROOF:
                pool.append({"file": str(path.relative_to(root)), "name": name, "start": start, "proof": proof, "end": end})
    random.Random(args.seed).shuffle(pool)
    docs, tasks = corpus(root), []
    for k, t in enumerate(pool[:args.n]):
        lines = (root / t["file"]).read_text().split("\n")
        head = "\n".join(lines[:t["proof"]]) + "\n"
        related = retrieve("\n".join(lines[t["start"]:t["proof"]]), docs)
        tasks.append({**t, "id": f"t{k + 1:02d}", "proof_lines": t["end"] - t["proof"], "head": head,
                      "reference": head + "\n".join(lines[t["proof"]:t["end"]]) + "\n",
                      "related": [{"where": d["where"], "name": d["name"], "text": d["text"]} for d in related]})
    HOME.mkdir(parents=True, exist_ok=True)
    (HOME / "tasks.json").write_text(json.dumps({"commit": COMMIT, "seed": args.seed, "pool": len(pool), "library_theorems": len(docs), "tasks": tasks}, indent=1))
    print(f"pool {len(pool)} theorems ({MIN_PROOF}–{MAX_PROOF} proof lines), library {len(docs)} theorems, sampled {len(tasks)} (seed {args.seed})")
    for t in tasks:
        print(f"  {t['id']} {t['file']}:{t['start'] + 1} {t['name']} ({t['proof_lines']} proof lines) ← {', '.join(r['name'] for r in t['related'])}")


def tasks_path():
    return HOME / ("tasks.json" if SET == "lemma" else f"tasks-{SET}.json")


def runs_dir():
    return HOME / ("runs" if SET == "lemma" else f"runs-{SET}")


def tasks():
    return {t["id"]: t for t in json.loads(tasks_path().read_text())["tasks"]}


def imports(path):
    return {m.group(1) for m in re.finditer(r"(?m)^import (\S+)", path.read_text())}


def downstream(root, target):
    """Modules of the target subject that import `target`, transitively (they show how its lemmas are used)."""
    files = {p: imports(p) for p in (root / SUBJECTS / TARGET).glob("*.lean")}
    name = lambda p: ".".join(p.relative_to(root).with_suffix("").parts)
    hit, grew = {name(target)}, True
    while grew:
        grew = False
        for p, deps in files.items():
            if name(p) not in hit and deps & hit:
                hit.add(name(p))
                grew = True
    return {p.name for p in files if name(p) in hit}


def file_corpus(root):
    docs = []
    for path in sorted((root / SUBJECTS).glob("*/*.lean")):
        if path.parent.name == TARGET or path.name == "Lifted.lean":
            continue
        lines = path.read_text().split("\n")
        text = "\n".join(lines[:MODULE["file_cap"]]) + ("\n-- (cut)" if len(lines) > MODULE["file_cap"] else "")
        docs.append({"where": str(path.relative_to(root)), "name": path.stem, "text": text, "tokens": Counter(WORD.findall(text))})
    return docs


def cmd_tasks_module(args):
    root, pool = fva(), []
    docs = file_corpus(root)
    for path in sorted((root / SUBJECTS / TARGET).glob("*.lean")):
        if path.name in ("Lifted.lean", "Spec.lean", "Contract.lean"):
            continue
        found = list(theorems(path))
        if len(found) < MODULE["min_removed"] + 1:
            continue
        lines = found[0][4]
        # deps[i] = earlier theorems of the module that theorem i mentions (by last name component)
        short = [name.split(".")[-1] for name, *_ in found]
        text = ["\n".join(lines[s:e]) for _, s, _, e, _ in found]
        deps = [{j for j in range(i) if re.search(r"(?<![\w.'])" + re.escape(short[j]) + r"(?![\w'])", text[i])} for i in range(len(found))]
        closure = []
        for i in range(len(found)):
            closure.append(set().union(*(closure[j] | {j} for j in deps[i])) if deps[i] else set())
        weight = lambda i: sum(found[k][3] - found[k][2] for k in closure[i] | {i})
        g = max(range(len(found)), key=lambda i: (weight(i), -i))
        if len(closure[g]) < MODULE["min_removed"] or weight(g) < MODULE["min_lines"]:
            continue
        gone = set(closure[g])
        for k in range(g):  # earlier theorems outside the closure that lean on a removed one go too
            if k not in gone and deps[k] & gone:
                gone.add(k)
        goal_name, goal_start, goal_proof, goal_end, _ = found[g]
        helpers = [found[k] for k in sorted(gone)]
        cut = [(decl_top(lines, start), end) for _, start, _, end, _ in helpers]
        removed_lines = weight(g)
        dropped = {i for a, b in cut for i in range(a, b)}
        gs = decl_top(lines, goal_start)
        prefix = re.sub(r"\n{3,}", "\n\n", "\n".join(l for i, l in enumerate(lines[:gs]) if i not in dropped)) + "\n" + MARK + "\n"
        goal = "\n".join(lines[gs:goal_proof]) + "\n"
        pool.append({"file": str(path.relative_to(root)), "name": goal_name, "helpers": len(closure[g]), "also_removed": len(gone) - len(closure[g]), "proof_lines": removed_lines,
                     "prefix": prefix, "goal": goal, "head": prefix + goal,
                     "reference": "\n".join(lines[:goal_end]) + "\n",
                     "hide": sorted(downstream(root, path)),
                     "related": [{"where": d["where"], "name": d["name"], "text": d["text"]} for d in retrieve(prefix + goal, docs)[:MODULE["top_files"]]]})
    random.Random(args.seed).shuffle(pool)
    for k, t in enumerate(pool):
        t["id"] = f"m{k + 1:02d}"
    HOME.mkdir(parents=True, exist_ok=True)
    tasks_path().write_text(json.dumps({"commit": COMMIT, "seed": args.seed, "pool": len(pool), "library_files": len(docs), "tasks": pool}, indent=1))
    print(f"candidates {len(pool)} modules (goal closure ≥ {MODULE['min_removed']} helper lemmas, ≥ {MODULE['min_lines']} proof lines with the goal's), library {len(docs)} files (seed {args.seed}); run verify --prune")
    for t in pool:
        print(f"  {t['id']} {t['file']} goal {t['name']}: {t['helpers']} helpers, {t['proof_lines']} proof lines removed, hides {len(t['hide'])} modules ← {', '.join(r['where'].split('/', 2)[2] for r in t['related'])}")


def check(text, name=None):
    """(passed, output): elaborated on vflab; the forbidden-token scan runs here. `name` adds the
    axiom audit of that theorem (appended `#print axioms`, allowlist = Lean's three standard axioms)."""
    bad = FORBIDDEN.search(re.sub(r"--.*", "", text))
    if bad:
        return False, f"forbidden token: {bad.group(1)}"
    if name:
        text += f"\n#print axioms {name}\n"
    r = subprocess.run([str(ROOT / "tools/vflab-run"), "bash", "prototype/guidance/exp/check-on-vflab.sh", base64.b64encode(text.encode()).decode()],
                       cwd=ROOT, capture_output=True, text=True)
    out = (r.stdout + r.stderr).strip()
    if r.returncode == 0 and name:
        m = re.search(r"depends on axioms: \[([^\]]*)\]", out)
        used = {a.strip() for a in m.group(1).split(",")} if m else set()
        if not (m or "does not depend on any axioms" in out) or not used <= AXIOMS:
            return False, f"axiom audit failed: {sorted(used - AXIOMS) or 'no audit line'}\n{out[-400:]}"
    return r.returncode == 0, out


def cmd_verify(args):
    bad, tasks_seen = 0, {}
    for t in tasks().values():
        r = subprocess.run([str(ROOT / "tools/vflab-run"), "bash", "prototype/guidance/exp/check-on-vflab.sh", base64.b64encode((t["head"] + "  sorry\n").encode()).decode()], cwd=ROOT, capture_output=True, text=True)
        ok, out = check(t["reference"], t["name"])
        t["verified"] = r.returncode == 1 and "sorry" in r.stdout and "error" not in r.stdout and ok
        verdict = "ok" if t["verified"] else "BAD"
        bad += verdict == "BAD"
        tasks_seen[t["id"]] = t["verified"]
        print(f"{t['id']} stub rc {r.returncode} reference {'pass' if ok else 'FAIL'} → {verdict}" + ("" if verdict == "ok" else f"\n{r.stdout[-600:]}\n{out[-600:]}"))
    if args.prune:
        spec = json.loads(tasks_path().read_text())
        seen = tasks_seen
        spec["tasks"] = [t for t in spec["tasks"] if seen[t["id"]]][:args.prune]
        spec["pruned_to"] = [t["id"] for t in spec["tasks"]]
        tasks_path().write_text(json.dumps(spec, indent=1))
        print(f"kept {spec['pruned_to']}")
        return
    sys.exit(1 if bad else 0)


PROMPT = """Target.lean ends with a theorem whose proof is `sorry`. Replace that `sorry` with a complete Lean 4 proof.
Rules: change nothing above the `sorry` (statement, imports and earlier lemmas stay byte-identical); no sorry, admit, axiom or native_decide.
Check your work with the shell command `./check` (exactly that, no arguments): it elaborates Target.lean with Lean 4.35 + Mathlib + the FVA library and prints the errors, or OK. Each check takes up to a minute. No other shell command is available.
ctx/ holds the sources of the FVA library and of the modules Target.lean imports (read-only reference).
{extra}Stop when ./check prints OK, or when you cannot make progress."""
PROMPT_MODULE = """Target.lean ends with a theorem whose proof is `sorry`. Prove it in Lean 4.
The proof is long: state and prove your own helper lemmas first. Put them between the comment line "{mark}" and the theorem.
Rules: everything above that comment line and the theorem's statement stay byte-identical; no sorry, admit, axiom or native_decide.
Check your work with the shell command `./check` (exactly that, no arguments): it elaborates Target.lean with Lean 4.35 + Mathlib + the FVA library and prints the errors, or OK. Each check takes up to a minute. No other shell command is available.
ctx/ holds the sources of the FVA library and of the modules Target.lean imports, including Lifted.lean, the decoded program (read-only reference).
{extra}Stop when ./check prints OK, or when you cannot make progress."""
GUIDED_MODULE = "related.md holds proof modules that a proof library returned as related to yours (they are about other programs; they may or may not help).\n"
GUIDED = "related.md holds proved theorems, with their proofs, that a proof library returned as related to your theorem (they are about other programs; they may or may not help).\n"


def cmd_run(args):
    t, root = tasks()[args.task], fva()
    run = runs_dir() / f"{args.tag}{args.task}-{args.arm}"
    work, module = run / "work", SET == "module"  # the agent sees work/ alone; logs stay beside it
    if run.exists():
        sys.exit(f"exp: {run} exists (a run is never overwritten)")
    (work / "ctx").mkdir(parents=True)
    shutil.copytree(root / "FVA", work / "ctx/FVA")
    for path in (root / SUBJECTS / TARGET).glob("*.lean"):
        if path.name != Path(t["file"]).name and path.name not in t.get("hide", []):
            shutil.copy(path, work / "ctx" / path.name)
    # Lifted.lean = fva lift's output (the program the proofs are about), not in fva's repository:
    # copied once from the built project on vflab, its one-line byte literal cut (unreadable, 190 KB).
    lifted = HOME / "Lifted.lean"
    if not lifted.exists():
        text = subprocess.run(["ssh", "vflab", "cat", f".cache/fvapi-guidance/exp-project/{SUBJECTS}/{TARGET}/Lifted.lean"], capture_output=True, text=True, check=True).stdout
        lifted.write_text("\n".join("-- (byte literal cut)" if len(line) > 5000 else line for line in text.split("\n")))
    shutil.copy(lifted, work / "ctx/Lifted.lean")
    (work / "Target.lean").write_text(t["head"] + "  sorry\n")
    if args.arm == "guided":
        (work / "related.md").write_text("\n\n".join(f"## {r['name']} ({r['where']})\n\n```lean\n{r['text']}\n```" for r in t["related"]) + "\n")
    script = work / "check"
    script.write_text(f"#!/usr/bin/env bash\ncd {ROOT} && exec tools/vflab-run bash prototype/guidance/exp/check-on-vflab.sh \"$(base64 -w0 {work}/Target.lean)\"\n")
    script.chmod(0o755)
    # --restricted + an allow rule still ran any shell command (pilot-t01-bare, kept) ⇒ a PreToolUse
    # hook refuses every Bash call except `./check`.
    guard = HOME / "guard.sh"
    guard.write_text("#!/usr/bin/env bash\n[[ $(jq -r .tool_input.command) == ./check ]] && exit 0\necho 'Only the command ./check is available.' >&2\nexit 2\n")
    guard.chmod(0o755)
    prompt = (PROMPT_MODULE if module else PROMPT).format(extra=(GUIDED_MODULE if module else GUIDED) if args.arm == "guided" else "", mark=MARK)
    turns, wall_cap = (MODULE["max_turns"], MODULE["wall"]) if module else (MAX_TURNS, WALL)
    excludes = [str(p) for p in (Path.home() / ".claude").rglob("CLAUDE.md")] + [str(Path.home() / "CLAUDE.md")]
    argv = ["claude", "-p", prompt, "--model", args.model, "--restricted", "--tools", ",".join(TOOLS),
            "--allowedTools", "Bash(./check)", "Read", "Edit", "Write", "Grep", "Glob",
            "--settings", json.dumps({"claudeMdExcludes": excludes, "hooks": {"PreToolUse": [{"matcher": "Bash", "hooks": [{"type": "command", "command": str(guard)}]}]}}), "--max-turns", str(turns),
            "--output-format", "stream-json", "--verbose", "--no-session-persistence"]
    (run / "meta.json").write_text(json.dumps({"task": args.task, "arm": args.arm, "model": args.model, "argv": argv, "prompt": prompt}, indent=1))
    start = time.time()
    with (run / "stream.jsonl").open("w") as out, (run / "stderr.log").open("w") as err:
        try:
            rc = subprocess.run(argv, cwd=work, stdout=out, stderr=err, stdin=subprocess.DEVNULL, timeout=wall_cap).returncode
        except subprocess.TimeoutExpired:
            rc = 124
    wall = round(time.time() - start)
    final = (work / "Target.lean").read_text()
    intact = final.startswith(t["prefix"]) and t["goal"] in final[len(t["prefix"]):] if module else final.startswith(t["head"])
    passed, output = check(final, t["name"]) if intact else (False, "the protected text was changed")
    events = [json.loads(line) for line in (run / "stream.jsonl").read_text().splitlines() if line.startswith("{")]
    result = next((e for e in reversed(events) if e.get("type") == "result"), {})
    calls = [c for e in events if e.get("type") == "assistant" for c in e["message"]["content"] if c.get("type") == "tool_use"]
    bash = [c["input"].get("command", "") for c in calls if c["name"] == "Bash"]
    outside = [c["input"].get(k) for c in calls for k in ("file_path", "path") if isinstance(c["input"].get(k), str) and c["input"][k].startswith("/") and not c["input"][k].startswith(str(work))]
    usage = result.get("usage", {})
    record = {"task": args.task, "arm": args.arm, "model": args.model, "solved": bool(passed), "intact": intact, "agent_rc": rc, "wall_s": wall,
              "turns": result.get("num_turns"), "checks": sum(b.strip() == "./check" for b in bash),
              "other_bash": [b for b in bash if b.strip() != "./check"], "paths_outside_workdir": outside,
              "cost_usd": result.get("total_cost_usd"), "input_tokens": usage.get("input_tokens"), "cache_read": usage.get("cache_read_input_tokens"),
              "cache_write": usage.get("cache_creation_input_tokens"), "output_tokens": usage.get("output_tokens"),
              "stop": result.get("subtype"), "graded": args.tag.startswith("r"), "tag": args.tag, "grade_output": output[-800:]}
    (run / "result.json").write_text(json.dumps(record, indent=1))
    print(json.dumps({k: v for k, v in record.items() if k != "grade_output"}))


def cmd_regrade(args):
    """Grade every stored final Target.lean again (after a grader fix); the first verdict stays as solved_v1."""
    ts = tasks()
    for p in sorted(runs_dir().glob("r[0-9]*-*/result.json")):
        r, t = json.loads(p.read_text()), None
        t = ts[r["task"]]
        final = (p.parent / "work/Target.lean").read_text()
        intact = final.startswith(t["prefix"]) and t["goal"] in final[len(t["prefix"]):] if SET == "module" else final.startswith(t["head"])
        passed, output = check(final, t["name"]) if intact else (False, "the protected text was changed")
        r.setdefault("solved_v1", r["solved"])
        changed = "" if bool(passed) == r["solved_v1"] else f"  (was {r['solved_v1']})"
        r.update(solved=bool(passed), intact=intact, grade_output=output[-800:])
        p.write_text(json.dumps(r, indent=1))
        print(f"{p.parent.name}: solved {r['solved']}{changed}")


def cmd_summary(args):
    rows = [json.loads(p.read_text()) for p in sorted(runs_dir().glob("*/result.json")) if not p.parent.name.startswith("void-")]
    print("tag    task arm     solved wall_s turns checks cost_usd  in+cache_read/out  flags")
    for r in rows:
        flags = (f"refused-shell×{len(r['other_bash'])} " if r["other_bash"] else "") + ("outside-read " if r["paths_outside_workdir"] else "") + ("" if r["intact"] else "head-changed")
        print(f"{r.get('tag', ''):7}{r['task']}  {r['arm']:7} {str(r['solved']):6} {r['wall_s']:6} {str(r['turns']):5} {r['checks']:6} {r['cost_usd'] or 0:8.3f}  {(r['input_tokens'] or 0) + (r['cache_read'] or 0)}/{r['output_tokens']}  {flags}")
    for arm in ("bare", "guided"):
        sub = [r for r in rows if r["arm"] == arm and r.get("graded")]
        if sub:
            per = Counter()
            for r in sub:
                per[r["task"]] += r["solved"]
            print(f"GRADED {arm}: solved {sum(r['solved'] for r in sub)}/{len(sub)} runs; per task {dict(sorted(per.items()))}; cost $ {sum(r['cost_usd'] or 0 for r in sub):.2f}")
        sub = [r for r in rows if r["arm"] == arm]
        if sub:
            print(f"{arm}: solved {sum(r['solved'] for r in sub)}/{len(sub)}, cost $ {sum(r['cost_usd'] or 0 for r in sub):.2f}, wall {sum(r['wall_s'] for r in sub)} s")


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--set", default="lemma", choices=("lemma", "module"))
    sub = p.add_subparsers(dest="cmd", required=True)
    s = sub.add_parser("tasks"); s.add_argument("--n", type=int, default=12); s.add_argument("--seed", type=int, default=20261208)
    s = sub.add_parser("verify"); s.add_argument("--prune", type=int, default=0, help="keep the first N verified tasks")
    s = sub.add_parser("run"); s.add_argument("task"); s.add_argument("arm", choices=("bare", "guided")); s.add_argument("--model", default="claude-haiku-5-5"); s.add_argument("--tag", default="", help="run-directory prefix (pilot-)")
    sub.add_parser("summary")
    sub.add_parser("regrade")
    args = p.parse_args()
    global SET
    SET = args.set
    globals()["cmd_tasks_module" if (args.cmd, SET) == ("tasks", "module") else f"cmd_{args.cmd}"](args)


if __name__ == "__main__":
    main()
