# Guidance — feasibility probes (PROTOTYPE, disposable)

Question (`Decisions` → Roles, Purpose): on a lookup miss, does related library material speed up the caller's own proof search? Measured before any build.

## Probe 1 — version port, no agent (2026-12-08)

Miss = row `r-000019`: edgeR 5.1.3 `edgeR.so` (sha256 35444b08…9814, R-universe); nearest library entry = `fva.edger-cpm` (edgeR 4.99.10, e3943431…88fb).

- Binary distance (`wasm-tools print`, both builds): `calc_cpm_raw` = 142 lines each, 4 differ (function index 160 → 165, type index 17 → 14, one call target 207 → 216); the callee `get_row` = 220 lines, body identical. Module: imported functions 74 → 78, data segment 20,236 → 109,552 B.
- Old proof unchanged against the new binary (`port-probe.sh EDGER_SO`): `fva lift` rc 0; 10 of 34 modules build; 2 fail (`BodySupport` type lookup of `Lifted.func86`, `LoaderData` data length), 22 sit behind them.
- Port = 8 numeric substitutions in 14 files, 0 proof-step edits: `func86 → func87`, `func133 → func138`, `160 → 165`, `207 → 216`, `20236 → 109552`, loader store addresses `74 → 78`, `75 → 79`, `76 → 80`. Result: 34 of 34 modules build (Lean kernel); 3 build cycles, ≈ 6 min wall, by this session's model with the old proof at hand.
- `fva trust` on the port = FAIL: leanchecker accepted (184 s), con-leche **crashed** (82 s) ⇒ no kernel outside Lean's lineage accepted ⇒ no admissible answer (`Answer guarantee`). Cause not diagnosed (no OOM line in vflab's kernel journal as the login user; the export carries a 5× larger data segment). Row stays unanswered.
- The reviewed surface moves with the port: `Contract.lean` names function 207 + `Lifted.func86` / `func133` ⇒ a ported claim = a new statement the caller reviews, not the old one re-used.
- Reading: for a near neighbour (same function, another build) the old proof carries almost the whole cost; a with/without agent experiment there has no open outcome (3,050 proof lines from scratch vs 8 substitutions). Open = distant neighbours (another function or subject), and how often a miss has a near neighbour.

- Near-match answer built on this (`fvapi related FILE`, `POST /v0/related`, `prototype/fvapi/API.md` Related): the fingerprint `cf0` of `calc_cpm_raw` is equal in both builds (77 of 143 common exports keep theirs); its change list names 7 of the 8 substitutions (missing: the start code's call target `76 → 80`, implied by the imported-function count 74 → 78).

Limits: one subject, one version pair, one port by one model that also read the diff first; not a controlled experiment; no claim about other functions or larger code changes.

## Experiment — distant relatives (protocol fixed before the first run)

Question: does material retrieved from OTHER subjects' proofs raise an agent's success on a held-out lemma? (Probe 1 settled the near neighbour.)

- Library stand-in = public fva@0f4683bd (`FVATest/Subjects/*` minus EdgerCpm: 265 theorems with proofs). Held-out tasks = EdgerCpm theorems with 10–60 proof lines outside `Lifted` / `Spec` / `Contract` (pool 46), 12 sampled by seed 20261208 (`exp/exp.py tasks`). A task = its file cut after the target theorem, the proof replaced by `sorry`; the earlier lemmas of the file + the subject's other modules + `FVA/` stay visible (the caller's own work in progress).
- Arms: `bare` | `guided` = bare + `related.md`: the 5 library theorems (statement + proof) ranked highest by BM25 over the target statement's identifiers (no LLM). Prompt identical but for one sentence naming `related.md`.
- Agent = `claude -p --restricted`, tools Read / Edit / Write / Grep / Glob + the one shell command `./check` (elaboration on vflab, ≈ 6 s), ≤ 40 turns, ≤ 1,500 s wall, user + project instruction files excluded, work dir outside every repository. Same model in both arms.
- Solved = the text above the proof byte-identical + no `sorry` / `admit` / `axiom` / `native_decide` / `implemented_by` / `extern` / `unsafe` token + `lake env lean` rc 0 without a sorry warning, graded outside the agent (`exp.py verify`: every stub fails, every original proof passes). A PreToolUse hook refuses every shell command but `./check` (attempts are counted); a read outside the work dir = flagged, excluded.
- Primary = solved per arm, paired by task (exact sign test on discordant pairs); secondary = checks, turns, wall, cost. One run per cell ⇒ 24 graded runs; a 12-task sample resolves only a large effect (≥ 6 discordant pairs all one way for p < 0.05): a smaller difference = "no detectable effect at this size", never "no effect".
- Pilot (ungraded, dirs `pilot-*`): t01 + t02 × both arms on Haiku 5.5 → mechanics + the cost figure the user rules the graded set on (model, task count).
- Threats: EdgerCpm's own earlier lemmas may dominate any library material (that is a result); fva was written by one author family ⇒ shared idiom inflates relatedness vs a third-party library; the retrieval rule is one cheap choice; a weak model can floor both arms, a strong one ceiling both; contamination: fva postdates the models' training data (assumed, unverified).

### Pilot (2026-12-08, Haiku 5.5, ungraded; `exp.py summary`)

| task (proof lines) | arm | solved | wall s | turns | checks | cost $ |
|---|---|---|---|---|---|---|
| t01 must_free (11) | bare | yes | 45 | 13 | 3 | 0.010 |
| t01 | guided | yes | 27 | 10 | 1 | 0.008 |
| t02 copy_start (15) | bare | yes | 320 | 40 | 9 | 0.150 |
| t02 | guided | yes | 349 | 49 | 8 | 0.210 |
| t04 column_step (47) | bare | yes | 395 | 45 | 9 | 0.320 |
| t04 | guided | no (turn limit) | 358 | 41 | 11 | 0.275 |

- Cost: 6 runs = $0.97 at Haiku's API rates, mean $0.16 per run (range 0.01–0.32) ⇒ the registered 24 runs ≈ $4, ≈ 1.5–2.5 h sequential; Sonnet 5.5 ≈ 20×, Opus 5.5 ≈ 40×, Fable 5.2 ≈ 80× by list price (unmeasured).
- Reading (n = 3 pairs, no inference): the cheapest model solved all 3 tasks bare, the 47-line one included ⇒ the solve rate sits near its ceiling on this pool; a guidance effect could show in cost alone, and the pilot shows none (guided cheaper on t01, dearer on t02, unsolved at the turn limit on t04). A harder pool is needed for the primary metric to move.
- Mechanics: `--restricted` + an allow rule did not confine the shell (first t01 run, kept as `void-t01-bare-nohook`: 6 free shell commands) ⇒ the PreToolUse guard; with it every other shell command is refused (2–3 attempts per run). `--max-turns 40` let runs reach 41–49 counted turns. `exp.py verify` caught a grader hole before any run (Lean prints the sorry warning with backticks: every stub passed).

## Experiment 2 — harder set (user ruling after the lemma pilot: "Build a harder task set first"; protocol fixed before its first run)

- Lemma-scale tasks hand the agent the proof's decomposition (every helper statement stays) ⇒ the harder task removes it: per EdgerCpm module, goal = the theorem with the heaviest in-module helper closure (helpers found by name mention, transitively); that closure is removed, statements + proofs, with every earlier theorem leaning on it; the file is cut after the goal; other theorems + all definitions stay; modules downstream of the target are hidden from `ctx/`. Eligible = closure ≥ 2 helpers + ≥ 60 proof lines with the goal's ⇒ 7 tasks m01–m07 (68–154 proof lines removed; `exp.py --set module tasks`, seed 20261208); `verify` rc 0 (stub fails by sorry alone, original passes + axiom audit).
- The agent writes its own helper lemmas between a marker line and the goal; protected = everything above the marker + the goal statement, byte-identical.
- Arms: `bare` | `guided` = + `related.md`: the 2 library modules (other subjects, first 300 lines each) ranked highest by BM25 against the task's protected text. Same agent, tools + guard as experiment 1; ≤ 80 turns, ≤ 2,700 s.
- Solved = protected text intact + forbidden-token scan + elaboration without sorry + `#print axioms GOAL` ⊆ {propext, Classical.choice, Quot.sound}.
- Primary = solved per arm, paired by task; secondary = cost, turns, checks. 7 pairs ⇒ only a near-uniform effect can reach p < 0.05 (≥ 6 discordant pairs one way); the result is read as a direction + sizes, with that limit stated. More tasks = other subjects as targets (each needs its build on vflab): a later extension.
- Pilot (ungraded, `pilot-*`): m01 + m05 × both arms on Haiku 5.5 → floor / ceiling + cost before the graded set is ruled.

### Pilot 2 (Haiku 5.5, ungraded) + the graded set, fixed before its first run

- Pilot, 4 runs (`void-prefix-pilot-*`, before the two fixes below): m01 bare solved ($0.23), m01 guided gave up after 22 turns without a check (it judged the statement unprovable: `Lifted.func86` was not in `ctx/`), m05 bare unsolved at the turn limit ($0.78), m05 guided solved ($0.73) ⇒ off the ceiling, mean $0.48 per run.
- Fixes from the pilot: `Lifted.lean` (fva lift's output, absent from fva's repository) joins `ctx/`; the run's transcript + logs moved out of the agent's work dir (one agent had opened `stream.jsonl`). Re-pilot m01 guided: solved, 55 turns, $0.58.
- Graded set: m01–m07 × {bare, guided} × 2 replicates (`r1-`, `r2-`) = 28 runs, Haiku 5.5, order shuffled by seed 20261208, 4 at a time (`exp/run-graded.sh`); expected ≈ $14–17, ≈ 1–1.5 h. Outcome per task + arm = runs solved of 2; comparison = the 7 paired differences (sign test; counts + per-task table reported whatever the test says). A run stopped by a usage limit is discarded + rerun once; nothing else is rerun.

### Result — graded set (2026-12-08, Haiku 5.5, 28 runs, 0 discarded, 0 flagged)

| task (goal, proof lines removed) | bare solved | guided solved | bare $ | guided $ |
|---|---|---|---|---|
| m01 row_loop (68) | 2/2 | 1/2 | 0.79 | 0.72 |
| m02 allocator (154) | 2/2 | 2/2 | 0.50 | 0.57 |
| m03 caller_data (115) | 2/2 | 2/2 | 0.16 | 0.12 |
| m04 get_row_type2 (104) | 0/2 | 0/2 | 1.38 | 0.04 |
| m05 allocation_prefix (98) | 2/2 | 1/2 | 1.62 | 0.98 |
| m06 column_loop (90) | 2/2 | 2/2 | 1.65 | 2.59 |
| m07 memory_init (96) | 2/2 | 2/2 | 0.41 | 0.38 |
| total | 12/14 | 10/14 | 6.52 | 5.40 |

- Paired differences guided − bare = [−1, 0, 0, 0, −1, 0, 0]: 0 tasks better with material, 2 worse, 5 equal; sign test p = 0.5 ⇒ no detectable effect at this size, and no sign of a benefit. Not shown: that distant material never helps (7 tasks, one subject, one model, one retrieval rule, 2 replicates).
- Every unsolved run but one stopped by its own choice with `sorry` left (guided: 19–23 turns; one bare run hit the turn limit); the two guided losses (m01, m05) are such early stops. The $0.04 for m04 guided (two runs, 42 turns) is implausibly low against its neighbours ⇒ the cost column is the CLI's own figure, unaudited.
- Grading correction (recorded, not a rerun): the first grading failed 3 guided runs with `axiom audit failed: no audit line` — linter warnings pushed the `#print axioms` line past the check output's 4,000-byte cut. Fix = the audit line printed first; `verify` rc 0 again; `exp.py regrade` graded all 28 stored final files anew: those 3 → solved (first verdicts kept as `solved_v1`: guided 7/14, p = 0.125), nothing else changed.
- Reading for the product: with the subject's own definitions + the FVA library in reach, the cheapest current model proves most 60–150-line goals unaided, and library material about other programs did not raise that. Together with probe 1: guidance pays where the library holds the same code in another build (near match), not through loosely related proofs. Owed: an independent scientist pass on this design + result (a `claude` session).

## Run

- `bash prototype/guidance/port-probe.sh EDGER_SO` (desktop → vflab through `tools/vflab-run`; needs `prototype/dogfood/run.sh` run once: reuses its fva checkout + built project in `~/.cache/fvapi-dogfood`, works in `~/.cache/fvapi-guidance/port`) → modules built unchanged / not built + first errors.
- Experiment: `git clone https://github.com/veriformatics/fva ~/.cache/fvapi-guidance-exp/fva` at 0f4683bd → `tools/vflab-run bash prototype/guidance/exp/check-on-vflab.sh --setup` → `python3 prototype/guidance/exp/exp.py tasks | verify | run TASK ARM [--tag pilot-] | summary` (runs + task files live in `~/.cache/fvapi-guidance-exp`, outside git; each run spends Claude usage).
- `… EDGER_SO OVERLAY_DIR keep [trust]` = build with edited subject files from OVERLAY_DIR on the previous copy; `trust` adds `fva trust`. Ported files = library content: they live outside git (`.scratch/`), never committed (`Decisions`: "Library content stays out of git").
