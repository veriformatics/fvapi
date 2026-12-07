#!/usr/bin/env python3
"""PROTOTYPE guidance experiment (distant relatives): does material retrieved from OTHER fva subjects
help an agent prove a held-out lemma of one subject? Protocol = ../README.md "Experiment".
  exp.py tasks  [--n N] [--seed S]    sample tasks from the public fva clone → HOME/tasks.json
  exp.py verify                       each task: the stub must fail, the original proof must pass
  exp.py run TASK ARM [--model M] [--tag pilot-]   one agent run (ARM = bare | guided) → HOME/runs/[TAG]TASK-ARM/
  exp.py summary                      table over HOME/runs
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


def tasks():
    return {t["id"]: t for t in json.loads((HOME / "tasks.json").read_text())["tasks"]}


def check(text):
    """(passed, output): elaborated on vflab; the forbidden-token scan runs here."""
    bad = FORBIDDEN.search(re.sub(r"--.*", "", text))
    if bad:
        return False, f"forbidden token: {bad.group(1)}"
    r = subprocess.run([str(ROOT / "tools/vflab-run"), "bash", "prototype/guidance/exp/check-on-vflab.sh", base64.b64encode(text.encode()).decode()],
                       cwd=ROOT, capture_output=True, text=True)
    return r.returncode == 0, (r.stdout + r.stderr).strip()


def cmd_verify(args):
    bad = 0
    for t in tasks().values():
        r = subprocess.run([str(ROOT / "tools/vflab-run"), "bash", "prototype/guidance/exp/check-on-vflab.sh", base64.b64encode((t["head"] + "  sorry\n").encode()).decode()], cwd=ROOT, capture_output=True, text=True)
        ok, out = check(t["reference"])
        verdict = "ok" if r.returncode == 1 and "sorry" in r.stdout and ok else "BAD"
        bad += verdict == "BAD"
        print(f"{t['id']} stub rc {r.returncode} reference {'pass' if ok else 'FAIL'} → {verdict}" + ("" if verdict == "ok" else f"\n{r.stdout[-600:]}\n{out[-600:]}"))
    sys.exit(1 if bad else 0)


PROMPT = """Target.lean ends with a theorem whose proof is `sorry`. Replace that `sorry` with a complete Lean 4 proof.
Rules: change nothing above the `sorry` (statement, imports and earlier lemmas stay byte-identical); no sorry, admit, axiom or native_decide.
Check your work with the shell command `./check` (exactly that, no arguments): it elaborates Target.lean with Lean 4.35 + Mathlib + the FVA library and prints the errors, or OK. Each check takes up to a minute. No other shell command is available.
ctx/ holds the sources of the FVA library and of the modules Target.lean imports (read-only reference).
{extra}Stop when ./check prints OK, or when you cannot make progress."""
GUIDED = "related.md holds proved theorems, with their proofs, that a proof library returned as related to your theorem (they are about other programs; they may or may not help).\n"


def cmd_run(args):
    t, root = tasks()[args.task], fva()
    work = HOME / "runs" / f"{args.tag}{args.task}-{args.arm}"
    if work.exists():
        sys.exit(f"exp: {work} exists (a run is never overwritten)")
    (work / "ctx").mkdir(parents=True)
    shutil.copytree(root / "FVA", work / "ctx/FVA")
    for path in (root / SUBJECTS / TARGET).glob("*.lean"):
        if path.name != Path(t["file"]).name:
            shutil.copy(path, work / "ctx" / path.name)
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
    prompt = PROMPT.format(extra=GUIDED if args.arm == "guided" else "")
    excludes = [str(p) for p in (Path.home() / ".claude").rglob("CLAUDE.md")] + [str(Path.home() / "CLAUDE.md")]
    argv = ["claude", "-p", prompt, "--model", args.model, "--restricted", "--tools", ",".join(TOOLS),
            "--allowedTools", "Bash(./check)", "Read", "Edit", "Write", "Grep", "Glob",
            "--settings", json.dumps({"claudeMdExcludes": excludes, "hooks": {"PreToolUse": [{"matcher": "Bash", "hooks": [{"type": "command", "command": str(guard)}]}]}}), "--max-turns", str(MAX_TURNS),
            "--output-format", "stream-json", "--verbose", "--no-session-persistence"]
    (work / "meta.json").write_text(json.dumps({"task": args.task, "arm": args.arm, "model": args.model, "argv": argv, "prompt": prompt}, indent=1))
    start = time.time()
    with (work / "stream.jsonl").open("w") as out, (work / "stderr.log").open("w") as err:
        try:
            rc = subprocess.run(argv, cwd=work, stdout=out, stderr=err, stdin=subprocess.DEVNULL, timeout=WALL).returncode
        except subprocess.TimeoutExpired:
            rc = 124
    wall = round(time.time() - start)
    final = (work / "Target.lean").read_text()
    intact = final.startswith(t["head"])
    passed, output = check(final) if intact else (False, "the text above the proof was changed")
    events = [json.loads(line) for line in (work / "stream.jsonl").read_text().splitlines() if line.startswith("{")]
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
              "stop": result.get("subtype"), "grade_output": output[-800:]}
    (work / "result.json").write_text(json.dumps(record, indent=1))
    print(json.dumps({k: v for k, v in record.items() if k != "grade_output"}))


def cmd_summary(args):
    rows = [json.loads(p.read_text()) for p in sorted((HOME / "runs").glob("*/result.json")) if not p.parent.name.startswith("void-")]
    print("task arm     solved wall_s turns checks cost_usd  in+cache_read/out  flags")
    for r in rows:
        flags = (f"refused-shell×{len(r['other_bash'])} " if r["other_bash"] else "") + ("outside-read " if r["paths_outside_workdir"] else "") + ("" if r["intact"] else "head-changed")
        print(f"{r['task']}  {r['arm']:7} {str(r['solved']):6} {r['wall_s']:6} {str(r['turns']):5} {r['checks']:6} {r['cost_usd'] or 0:8.3f}  {(r['input_tokens'] or 0) + (r['cache_read'] or 0)}/{r['output_tokens']}  {flags}")
    for arm in ("bare", "guided"):
        sub = [r for r in rows if r["arm"] == arm]
        if sub:
            print(f"{arm}: solved {sum(r['solved'] for r in sub)}/{len(sub)}, cost $ {sum(r['cost_usd'] or 0 for r in sub):.2f}, wall {sum(r['wall_s'] for r in sub)} s")


def main():
    p = argparse.ArgumentParser()
    sub = p.add_subparsers(dest="cmd", required=True)
    s = sub.add_parser("tasks"); s.add_argument("--n", type=int, default=12); s.add_argument("--seed", type=int, default=20261208)
    sub.add_parser("verify")
    s = sub.add_parser("run"); s.add_argument("task"); s.add_argument("arm", choices=("bare", "guided")); s.add_argument("--model", default="claude-haiku-5-5"); s.add_argument("--tag", default="", help="run-directory prefix (pilot-)")
    sub.add_parser("summary")
    args = p.parse_args()
    globals()[f"cmd_{args.cmd}"](args)


if __name__ == "__main__":
    main()
