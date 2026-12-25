---
paths:
  - "tests/store/tierb/m4-*"
  - "tests/store/tierb/M4ReaderProbe.lean"
  - "tests/store/tierb/M4MeaningProbe.lean"
  - "tests/store/tierb/state-diff.py"
  - "tests/store/tierb/pair-diff.py"
  - "tests/store/tierb/native-records.sh"
---

# Tier B M4 runners (contract `docs/contracts/U4A-tierb-m4.md`: §0 harnesses, §7 qualification, §8 rulings)

- Run on vflab from the repo root (`tools/vflab-run`): one observer job per workspace, best without a build beside it
  (counts are per process and do not depend on load; load can make an attach or the last row fail = no verdict, rerun);
  driver-only jobs (`state-diff.py`, `pair-diff.py`) may overlap. Exit maps = each runner's header: 0
  pass, 1 finding / failed / incomplete cell, 2 usage; `m4-run.sh`, `native-records.sh` + `m4-qual.sh` never reset an
  earlier failure.
- `m4-probe.py` = D + RP over `tests/store/model/hist-probe.py` (imported unchanged; f1/f2 + V5 keep its law). D =
  the §2 shape registry (`SHAPES`: setup → measured batch → effects; roles writer/reader/alloc/iter; per-phase minima E/F/R):
  model sessions = programs A/B/C + count programs, pure sessions = program P with PARENT `dispatchOperation` (the
  observer refuses PARENT = START). An arm passes `--symbols FILE` (its census-resolved roles + registered traces; a
  `minima` key → rc 2: floors live in the grader), recorded before its first graded run. Role `iter` = HIT points
  `SYM+OFF` (`.claude/rules/observer.md`): one count program per point (hitn per phase + `count iter total E,F,R`),
  each pinned to its instruction by `Shape.pins` (objdump text, whitespace-collapsed; census + count print `pin … ok|
  FAIL`, FAIL = bad) ⇒ a rebuild that moves code fails closed; rebind offsets + pins from the new disassembly.
  A shape's `levels` (X → exact per-pin increments (E, F − E, R − F); `None` = a phase left ungraded: a shared
  pin whose other callers drive it) grade inside `count` (`count level KEY have want ok|FAIL`; an absent pin =
  FAIL); `grade-log SHAPE X LOG` grades a kept `count` log against them (rc 0 all
  equal, 1 a level differs or a pin line is absent (`have=None`), 2 NO-LEVELS | NO-LINES | usage); `fire SHAPE X
  DRIVER BLIND SELECT` = plant detection: each of the shape's forbidden scans on DRIVER that fully matches the ERE
  SELECT, probed alone at X → `FIRED | quiet` per symbol (rc 1 iff any fired, 0 all quiet, 2 NONE selected |
  INCOMPLETE | PROBLEM | usage).
  `--profile lazy-alloc` (M4 §9
  R14; default `stock`) = the arm's allocator floors: alloc role exactly [U `allocatedHas`, B `allocatedHas___boxed`]
  (else rc 1), per-entry U|B floors f1r (0,1,1)|(0,1,1), W3 (0,1,1)|(0,2,2), f3c (0,0,0)|(0,2,2), f1r-pure P 1|1,
  f3c-pure P 0|2; `census` binds U + B = present, distinct addresses, no direct call/jmp between them (a nested entry
  counts twice); rebind after any codegen change. `hist f1|f2 H … --hist-symbols FILE` = hist-probe's count run +
  exact roles (writer 4, reader 10, alloc 6 | stock 3) + trace = the map's PREDICTED trace (arm map
  `m4-arm-hist.json`: the S2 spike record); a mismatch = a matrix error → ruling, never a refit. RP = `rp
  n2s|n3s|t1err` over `fvapi-store-m4-reader-probe`: the probe's final
  status line (`--status`) = the plain run's line + `rc=0`, checked on the observed run — bpftrace's own exit never
  carries the probe's.
- `M4ReaderProbe.lean`: one exported `@[noinline]` function per region, called twice through ref'd closures (cold,
  then warm graded); every input + callback result is built before the region (an `Attempt` built inside cost the
  stock evolve region 64 B: §8 R5); export names stay fixed across arms (an arm swaps the attempt representation).
- Model backend capacity: one ≤ 1,024-name temporaries tape per session (`DevConfig.lean:26`) ⇒ model grids stop at
  f3 n 64, f4 A 64; past it a setup batch answers `known_not_committed` / `stopped` (the World's committed-counters
  check stops the cell) or the measured batch `error:stopped`; larger grids = `-pure` cells (§8 R1).
- `state-diff.py` (§6a: `gen`, `corrupt`, `build`, `cycle`, `diff`, `feasibility`): an import frame carries one
  attachment per stored file, ≤ 1,024 (`DevProtocol.lean:59`) ⇒ every image fits one frame (fit loop, §8 R6); cycle
  sessions draw ids from 1,000,001; the bound World's counters = the open summary's; a corrupted record outside the
  opened closure still opens ⇒ World seeding skips unparsable records. Corpus of record `~/gate/fvapi-sd-corpus-192774d9`
  (`build DIR STOCK BLIND 100 512`, MANIFEST 4c413a7b…); mini `~/gate/fvapi-sd-mini` (`build DIR STOCK BLIND 4 80`,
  MANIFEST b672655b…).
- `pair-diff.py STOCK BLIND_STOCK CAND BLIND_CAND [--valid N] [--top N] [--workers N]` = the same corpus + cycles for
  two drivers whose index records differ in layout: each builds every image itself from the same seeds, equality = by
  logical identity (its header: lines, exit map). Both sides must provision the same profile bytes, and stock 192774d9
  reads raw profile version 1 alone ⇒ a candidate past E-A61 is compared as its own tree with the constant of
  `profileRaw?` set back to 1, built apart (the constant itself = graded by the blind suite). Record (U4A's
  closing driver, version-1 build 7b10a566, 4 workers, 95 min): 200 images, 121 accepted, 79 rejected, 0 differing,
  0 vacuous, 0 incomplete, corpus f0d845446d5061aa. Firing
  record (`--valid 6 --top 80 --floor 1` on the variants of `section-a-mutants.py`; of 12 images): startpos 3, startent 4,
  startidx 7 (an index that startup leaves empty) differ in the cycles; noidem, count, oldest, ordinal while an image is built; quiet:
  seallast, newest, startnone (that runner kills them).
- `native-records.sh`: builds `fvapi` + `fvapi-store-input-probe` first (a failed build = exit 1 before any child);
  c8b children take their identity env from the caller (`.claude/rules/c8b.md`); absent ⇒ no `c8b` line ⇒ that child
  fails.
- Qualification = `m4-qual.sh STOCK BLIND PROBE PLANT MINI ARM ARMPLANT OUT MPROBE`: 65 checks, each `qual NAME rc want
  ok|FAIL` (a `qg` row also needs an ERE on its log: an exit alone cannot tell a crash or a usage error
  from the graded outcome); PLANT = STOCK's tree with `attemptCount` + 1 (`Fvapi/Store/Model.lean`), kept built at
  `~/gate/fvapi-sd-plant-d0c6b4e` (identity = sha256 prefix 446fbcdd; no SHA256SUMS); ARM = the frozen arm driver;
  MPROBE = a `fvapi-store-m4-meaning-probe` build (frozen `~/gate/fvapi-a6probe-SHA16`: SHA256SUMS + SOURCE);
  ARMPLANT = ARM's tree + `m4-armplant.py apply` (both allocators gate `candidate == "f"×32 && used candidate`: valid
  hex outside the fixture tape, U + B stay compiled + reachable, never entered; built with `lake build fvapi` alone,
  restore = the tree's files, rebuilt driver = ARM's hash; `check` confirms the gate in both files); R14 plants grade
  the log's named cause through `m4-qual-logs.py` (`skip`, `forward`, `trace`), not the exit alone.
  Separate jobs: the full §6a stock-vs-stock diff + the full `native-records.sh` run (c8b env).
- Firing record (first lane e6560a5; re-fired at 236ce32 = qualification #5 and at c936bc0 = qualification #7, PROBE =
  the frozen arm probe 2cfbf32f; stock 192774d9, PLANT 446fbcdd, MINI b672655b): `m4-qual fails=0`, 33/33 at the
  expected exit, each for its named cause: rp-clean = an N2s region at exact=0 (count 0, evolve 0, latest 16, shape
  32 B; §9 R12); the t1err plants run on {10², 900}; d-minimum = latestAttempt E 0 < 1; d-unresolved = the planted symbol's E 0 < 1; d-trace +
  run-trace = subn ≠ the registered trace; rp-exit/-first = the probe status rc=3 (every size | the first); rp-once =
  1 call; rp-region = the driver as PROBE (observer exit 2, the plain run's usage exit 2, no FINAL row); run-first =
  repeat:f1r's trace mismatch, then a clean rp:t1err ⇒ m4-run bad=1; run-verdict + nr-verdict = no verdict line (a
  fake python3); nr-child + nr-first = c8b:stock without PS; nr children = resident-views (c8-frames grades against
  the recorded stock IR ⇒ red on any non-stock build); sd-plant = 4 differing; sd-first = 1 differing + 1
  rejection; sd-floor = 4 < 100. Qualification #8 (lane c3eda97; ARM 06a8a520, ARMPLANT 0974e1bb): `m4-qual
  fails=0`, 55/55: d-minima-key = rc 2 (`minima` key refused); l-census = U@1e43e0 B@1e44d0 distinct, crossing 0;
  l-bind-u + l-bind-x = the boxed route FAIL + `lazy-alloc binding` PROBLEM; h-skip = ARMPLANT alloc 0 ≠ 6; fwd-clean
  = no `bad window`; fwd-trace = f1's `subn … want` line, none on f2; p-count-* (f1r, W3, f3c, f3c-pure) = U = B = 0 +
  exactly the positive floors FAIL, tags + digests = ARM's (`skip ok`); stock counts rc 0 with f3c-pure allocatedIds
  P 2 ≥ 2 (§9 R14 (c)). R14 (h) on a3b56f8f: the five lazy-alloc counts = the floors exactly, hist f1/f2 H 100 = the
  predicted traces. Qualification #9 (lane 41c772e; same STOCK, PLANT, MINI, ARM, ARMPLANT): `m4-qual fails=0`, 55/55.
  Pin firing (census = nm + objdump alone): a copy of driver 45b270a2 with SCAN+0x4e's ModRM byte 0x76 → 0x7e
  (`%r14` → `%r15`, same length) → census QA-arev rc 1 naming that pin alone, clean rc 0; `insn` at a mid-instruction
  offset = "". Gate stages python + shell clean; a shellcheck directive carries its reason on the
  line above it. Full §6a corpus stock vs stock rc 0 (§8 R6). T1 shapes close + reopen after the measured batch
  (`m4 NAME X=x reopen ok|<decision>:<error>`, a refusal = exit 1 = plant (iii)'s second detector): stock
  T1/T1-op/T1-by at 236ce32 = the stock record byte for byte + `reopen ok` at every X; at c936bc0 stock T1 + T1@4 +
  T1-opN red, T1-opC green (1,120 ×4), the T1-op pair contrast [12,787,712, 1,120] = the record.
- Region symbols: each §2/§3 region = a compiled symbol the census resolves on that binary. `@[noinline]` stops
  Lean's inliner alone: clang -O3 inlines a thin wrapper (one call + allocations) and `--gc-sections` drops it
  (leanc: `-ffunction-sections`, hidden visibility, no LTO) ⇒ `nm` the driver + probe for every region symbol before
  a graded run; a region function carries its work (`refreshViews` = its 8 kinds written out, = the fold by
  `refreshViews_fold`).
- An arm's sweep needs its registered traces (`--symbols FILE` key `trace`; missing ⇒ rc 2 "no registered … trace
  (record it with count)"): count mode on the frozen arm driver records them first. `m4-run.sh DRIVER BLIND PROBE OUT
  [--symbols F] [--profile P] [--hist-symbols HF] [CELL…]` forwards the options to every cell; cells `census:S`,
  `count:S` (the grid's first point), `histcount:f1|f2` beside `sweep:S`, `repeat:S`, `hist:f1|f2`, `rp:…`; the closing
  record (§9 R14 (f)) = one driver's count receipts + census + byte/repeat cells; hist sweeps R = 1 per H, hist repeat
  ×2. Arm driver of record =
  `~/gate/fvapi-arm-06a8a520/{fvapi, fvapi-store-m4-reader-probe, fvapi-store-hist-reader-probe, SHA256SUMS, SOURCE}`
  (lane c3eda97's build; `sha256sum -c` before each use); its matrix of record (default cell set, `--symbols
  m4-arm.json --profile lazy-alloc --hist-symbols m4-arm-hist.json`) = 114 cells, 113 pass, the one fail = sweep:N6-A
  (A k0/k1 NOT-GROWING = the N6 contract's record, declared before the run); hist:f1 + hist:f2 flat on the arm.
  Superseded: a3b56f8f (lane b2526c3; matrix kmx 59/66).
- Strata + cohorts (M4 §9 R10/R11): a `SHAPE@N` cell = one fixed-NEW-width stratum, flat within, never compared across
  (T1 {100, 400, 900} / T1@4 {1000, 1010, 1020}; rp:t1err {10², 900} / rp:t1err@4 {1000, 1020}); T1-opN / T1-opC =
  fixed-branch cohorts (X = 100·H + t; RV − BC exactly flat within each); the original T1-op pair = expect `pair`
  (semantic + reopen check, RV − BC recorded); `graded()` gives `pair` the RV/BC/C windows of `tail-op`.
- §9 controls (b2526c3 tree, workspace-only `Seal.lean` patches; `plantKeep` = an opaque `@[noinline]` consumer that
  keeps the planted work in the emitted C; archive `.scratch/u4/w3/tierb-preflight/kp-job.tgz`), each prediction
  declared before its run and met: tailcopy + reencode → T1, T1-opN, T1-opC, T1-by rc 1; ckptonly → T1-opN rc 0, T1-opC +
  T1-by rc 1; wholehist → T1 + both cohorts rc 1 (flat in t, +2·192·ΔH B); preguard → rp:t1err + @4 rc 1 (+24·ΔH B,
  `.corrupt .graph` kept); total1 → c2-check build rc 1 + reopen `.corrupt .graph` ⇒ T1 rc 1; sealhoist → T1 rc 0, and
  the §4 G3 seal-boundary row rejects it (blind review: both hoisted seals fail NO-OLD, both clean seals pass).
- SW-A3 post-fix cells (lane eaa54d44): QA-obp-fix (R open misses), QA-coal-fix (k coalesces, m = 1), QA-coalm-fix
  (m pads, k = 1; in-part search ≤ 1,024 items = proved by K2Parts.apply_shape, not measured), QA-arev-fix (k, a = 2),
  QA-H-fix (H unrelated rows; grades A3's lookups alone) = `m4-run.sh` cells census:S + countsweep:S (no sweep/repeat:
  their allocation is not flat by design). `countsweep` = `count` per X + every role's per-phase entry increments equal
  across X. `forbid_re` = full-match regexes over the driver's `nm` (spec suffixes drift across builds): every match
  probed and held at 0 entries, no match = absent = 0. QA-arevB (B fresh misses + one claim) = a measurement: `measure`
  roles strictly increasing over X + `predict`'s exact pre-registered per-phase values (the batch-base NEW authority
  walk = SW-N6a's charged Q term). Minima = ≥ 1 on the unboxed lookup symbol in each phase where it is entered (the
  `___boxed` twin forwards into it). Firing record (frozen drivers ~/gate/fvapi-a3b-ad2aba4a clean,
  ~/gate/fvapi-s0-8f78609 pre-A3, ~/gate/fvapi-a3plant-{obp,coal,latest,arev} = workspace-only scan-restoring plants):
  clean all six pass + QA-arevB [0,54,54] at B = 8 and [0,594,594] at B = 32 = predicted; pre-A3 all six FAIL with the
  old scans entered; plant coal = countsweep NOT-FLAT (rowIsCurrentScan 32 → 128, Keys_decEqFast) + forbid FAIL; plant
  arev = forbid_re present + entered FAIL (the clean driver prints `absent ok`); plants obp + latest fail exactly their
  cells; each plant's predicted-pass cell passes. The red shapes QA-obp / QA-coal / QA-arev = the red record (lanes
  fef5b85, f7eb4bd, 41c772e); on A3 drivers they fail by design. Qualification #10 (lane eaa54d44; same STOCK,
  PLANT, MINI, ARM, ARMPLANT): `m4-qual fails=0`, 55/55.
- SW-A2 post-fix cells (lane f1ffee5a): QA-replay-fix (h keyed requests; a fresh keyed request), QA-replay-hit-fix
  (a replay of the oldest keyed request: no id draw ⇒ the measured batch runs in phase E alone), QA-alloc-fix (h
  answers; a key-free request), QA-collide-{o,x,a}-fix (per-X `config` id tape: the first candidate = the oldest
  origin id | another caller's | the oldest answer id, then a fresh one), QA-noalloc-fix (off-route: a claim) =
  census:S + countsweep:S, grid 8,32. forbid_re = the frozen replay scan (both passes) + `allocatedHas` in every
  cell, + the A2 lookup the measured command must not reach. Minima = ≥ 1 per entered phase (collisions:
  `PointSidecars_allocated` = 2). A2 drivers keep `allocatedHasA2` + `A3Overlay_observe` as `___boxed` alone (bodies
  inlined) ⇒ these roles name the boxed symbols. Firing record (frozen drivers ~/gate/fvapi-a2-b3dd2ba3 clean,
  ~/gate/fvapi-a3b-ad2aba4a pre-A2, ~/gate/fvapi-a2plant-{idem,alloc} = the a3Oracle field back to the frozen scan):
  clean all seven pass, every count equal at h = 8 and 32; pre-A2 all seven FAIL (A2 roles absent; six enter a
  frozen scan, noalloc none: its red = absent roles alone, an off-route control); plant idem = replay-fix +
  replay-hit-fix FAIL, plant alloc = replay-fix, alloc-fix, collide-o/x/a FAIL (the frozen scan entered; + the minimum
  on the A2 lookup the plant drops); a plant's off-route cells grade INCOMPLETE, not pass: its binary drops the A2
  lookup it bypasses and a count run fails closed on an absent role. No forbid or minimum check failed there (the
  runner prints every failing check, beside INCOMPLETE roles too); the forbid on the dropped lookup = vacuous there.
  The red shapes QA-replay / QA-alloc = the red record (lane 3694acc8, qualification #11 55/55). Qualification #12
  (lane f1ffee5a; same STOCK, PLANT, MINI, ARM, ARMPLANT): `m4-qual fails=0`, 55/55.
- SW-A4 post-fix cells (lane 7ca4ba73): QA-ovf-fix (h fresh requests, then one more), QA-ovfn-fix (claim + attempt
  over n OLD revisions), QA-ovfa-fix (claim + attempt over a attempts, N = 40), QA-ovfB-fix (measurement: b creates,
  then an update; `predict` (0, b+1, b+1)) = census:S + countsweep:S, grid 8,32. Roles `A4_READ` =
  `overflowingNewFast` + `anyFirst___redArg` + the five `overflowingNew___lam__N___boxed` predicates (each entered once
  per walked element ⇒ entry counts = the walks' lengths); `appendedAny` + `appendedCount` stay out (inlined and
  linker-dropped on a plant's build). forbid_re `OLD_A4` = the frozen check's route (`overflowChecks` lam6–10,
  `overflowingFast`, its `List.find?` spec; startup replay keeps it compiled). A plant that leaves a binder unused
  makes the compiler emit `___redArg` copies with renamed closures and the linker drop the originals ⇒ each plant
  keeps every binder used, and `nm` checks each plant for every role before a graded run. Firing record (frozen
  drivers ~/gate/fvapi-a4-b9ebbd02 clean, ~/gate/fvapi-a2-b3dd2ba3 pre-A4, ~/gate/fvapi-a4plant-{outer,nested} =
  in-twin cost plants): clean all four pass at the frozen values (ovfB-fix (0,9,9) → (0,33,33)); pre-A4 all four FAIL
  (A4 roles absent; `overflowingFast` entered); outer (`newCount` = every revision) = ovf-fix + ovfn-fix NOT-FLAT +
  ovfB-fix prediction missed, ovfa-fix pass (not its axis); nested (the NEW row's every attempt) = ovfa-fix NOT-FLAT
  alone. QA-ovf0-fix (k = 0, lane 66e8a43f: a keyed request K, then a row with a attempts = the state's newest
  revision; measured = a replay of K, no NEW revision = the nested plant's route no other cell measures): clean
  overflowingNewFast (1,0,0) + anyFirst (5,0,0), lam0–4 0, flat; nested lam3–4 (8,0,0) → (32,0,0) NOT-FLAT; outer
  lam0–2 (10,0,0) → (34,0,0) NOT-FLAT; forbid 0 on all three; pre-A4 b3dd2ba3 FAIL (A4 roles INCOMPLETE; the frozen
  check, `overflowingFast` + its find? spec entered once each). The red shapes QA-ovf / QA-ovfn / QA-ovfa /
  QA-ovfB = the red record (lane 59f32b6b, qualification #13 55/55). Qualification #14 (lane 7ca4ba73; same STOCK,
  PLANT, MINI, ARM, ARMPLANT): `m4-qual fails=0`, 55/55.
- SW-A7 red shapes (lane 66e8a43f; `expect="grow"`, count at X = 8, 32 on the pre-A7 driver
  ~/gate/fvapi-a4-b9ebbd02): QA-atte (number 1 with a versions via claims (1, v, v); measured = version a + 1 = a
  head hit), QA-atth (numbers 1..a; measured = version 2 of number 1 = non-head), QA-attn (numbers 1..a; measured =
  number a + 1 = a miss). Roles `A7_READ` = `attemptAppendDecidable___boxed`, `attemptEvolutionDecidable`,
  `rowShapeDecidable`, `attemptShapeDecidable___boxed`, `eventsChain`, `rowValue`, `attemptCount`,
  `Attempt_shapeFast`; HIT pins attemptEvolutionDecidable+0x7e (latestAttempt's find, per element walked), +0x1ee
  (the none-arm fold, per attempt), eventsChain+0x3e (per event), attemptCount+0x3a (per attempt). Row.Shape's
  ∀-attempt walk = the generic Hist ∀ instance applying the static closure `attemptShapeDecidable___boxed` (its sole
  user) per attempt ⇒ an entry role, no pin. Red record (phase E increments, F = R = 0; X = 8 | 32): ASD 9 | 33,
  eventsChain+0x3e 9 | 33, Attempt_shapeFast 10 | 34, attemptCount+0x3a 18 | 66 in all three; +0x7e atte 1 | 1,
  atth 8 | 32, attn 8 | 32; +0x1ee attn 8 | 32 (0 in atte + atth); flat: updateRow 2, AAD = AE = RS = EVC 1,
  rowValue = attemptCount 2 (abbreviations = m4-probe.py's role constants). SW-A7 drivers fail these by design;
  the post-fix cells = the next bullet. Qualification #15 (lane 66e8a43f; same STOCK, PLANT, MINI, ARM, ARMPLANT):
  `m4-qual fails=0`, 55/55.
- SW-A7 post-fix cells (lane 9e2713ff; `m4-run.sh` grid 8,32 + aorder): QA-atte-fix / QA-atth-fix / QA-attn-fix
  (the red shapes' setups over a; measured = the same update), QA-attk-fix (k attempt-free revisions,
  `qa_arev`; a = 2 fixed), QA-attx-fix (`qa_attx`: numbers 1..a; measured = number 1 at version 3 with the
  right ordinal → error:invalid), QA-attR-e / QA-attR-n (measurement: the checker's R15 meaning fold, `predict`
  (a + 1, 0, 0)) = census:S + countsweep:S; QA-attD (`A7_DIR` = `attemptHeadBy`, `historyHeadBy`,
  `appendDirectory`'s fold, `writeDirectory` + its fold; writer `updateRow` = UR) = a two-driver equality of
  counts, outside `m4-run.sh`. Roles `A7_FIX_READ` = `attemptAppendA7` (AA7) + `updateShapeA7` (US7) (+
  `___boxed`), `rowValueWith` (RVW), `AttemptFacts_countAfter` (CNT), `AttemptFacts_push` (PUSH) + its foldl
  spec (PUSHF), SFAST, RVAL, AC; `A7_FACT_PINS` = PUSHF+0x6c + the `attemptCount` foldl spec +0x3a (sole caller
  CNT) = one hit per element folded (Hist's dropLoop has 20+ callers: no pin); forbid_re `OLD_A7` = AAD, AE,
  RS, ASD, EVC + `latestAttempt` (LA) (abbreviations = m4-probe.py's role constants; the red-shapes bullet
  names the rest). Firing record (~/gate/fvapi-a7-08a57500 clean, ~/gate/fvapi-a4-b9ebbd02 pre-A7,
  ~/gate/fvapi-a7plant-{decide,shape,build,cursor2}): census clean = missing 0 ×7; census pre-A7 = the five
  A7_FIX_READ cells missing 10 (8 roles absent + both pins unbound), attR 0 (their red = the forbid in count
  mode); countsweep clean = every frozen value (UR 2, AA7 1, US7 1, RVW 1, CNT 1, PUSH 3, SFAST 2, RVAL 1, AC
  1, pins 3 + 1; attx AA7 1 + SFAST 1, error:invalid; attR 9 | 33); pre-A7 all seven FAIL (A7 roles INCOMPLETE;
  the frozen chain entered: AAD 1, AE 1, RS 1, ASD a + 1, EVC 1; attx AAD + AE alone; attR by forbid alone,
  attemptCount+0x3a 18 = 2(a + 1)); decide (the oracle's attemptAppend back to the frozen decision) = the five
  flat cells INCOMPLETE + AAD + AE, attR forbid; shape (updateShape back to Row.Shape) = atte/atth/attn/attk
  INCOMPLETE + RS, ASD a + 1, EVC, attx INCOMPLETE alone, attR forbid; build (the driver's build sites back to
  prepareRecordsA3) = the five flat cells INCOMPLETE (RVW + CNT absent, the CNT-fold pin's symbol with them),
  attR MISSED 18 | 66 = 2(a + 1); cursor2 (the facts writer + CNT refold the whole history; `x - x`: an `x * 0`
  plant folds to 0 and CNT compiles as `___redArg`) = atte/atth/attn NOT-FLAT on the pins 27 | 99 + 9 | 33,
  attk + attx + attR pass (not their axis); the build plant reaches the flat cells by role absence alone, its
  cost = the attR cells; QA-attD clean = pre-A7 at 8 and 32 (UR 2, attemptHeadBy 1, historyHeadBy 2,
  appendDirectory fold 4, writeDirectory 1). Qualification #16 (the m4-probe.py edit alone) + #17 (lane
  9e2713ff: + this registration; same STOCK, PLANT, MINI, ARM, ARMPLANT): `m4-qual fails=0`, 55/55 each.
- SW-A6 meaning probe (lane a4650119; `tests/store/tierb/M4MeaningProbe.lean`, exe `fvapi-store-m4-meaning-probe`;
  `m4-probe.py mp REGION FAMILY CASE X… PROBE`): per family a synthetic step (X OLD items + one NEW item appended by
  `extend`) whose World binds the NEW root's ref to its exact payload (pos), a wrong payload of the right kind (bad:
  the NEW witness fails), no record (none), a wrong-kind ref (kind) or, for descriptors alone, an absent ref (absent:
  a synthetic control); region `m4_mp_meaning` = the frozen `logicalMeaningBy`, called twice under `m4_mp_run`; one
  observer window per pin (HIT = the family loop's per-element head load; the window stays open across both calls ⇒
  per call = (cold, warm − cold), required equal); `MP_CELLS` asserts each pin's level (flat K | S·X + C, 0 included).
  Pins `MP_PIN`: audit, origin, answer, entry = `meaning_spec__{4,1,5,0}`, row = `meaningBy_spec__0`, admission,
  delivery, descriptor = loops clang inlined into `meaning` (+0x1418, +0x15aa, +0x87a), bound on the driver 08a57500
  and in the probe (the same object code). The frozen `Hist` scans run newest-first ⇒ a reached step meets its NEW
  item first: positive routes read 1 at every X (no driver red ∝ OLD on a positive route: measured at A6c, no
  positive cell NOT-FLAT on 08a57500; a reached refusal with a caller-staged mismatch walks the false tail:
  QA-meanxe's entries pin X + 1 on 08a57500); the cost = the false tail. Red record (probe
  ~/gate/fvapi-a6probe-ec6ab61d, X = 8,
  32, 128): bad = X + 1 for audit, origin, row, entry, answer, admission, delivery; pos = 1 for all eight; none + kind
  = 0; descriptor bad = 1 (membership precedes the founder check: no false tail), none = 0, absent = X + 1 (the step's
  X OLD + the NEW descriptor scanned; a frozen X was a form miss). Qualification #18 (60/60) + #19 (lane a4650119,
  after the absent level edit; same STOCK, PLANT, MINI, ARM, ARMPLANT; MPROBE = the frozen probe): `m4-qual fails=0`,
  60/60; plants mp-clean 0, mp-level 1 (every level + 1), mp-exit 1, mp-once 1, mp-usage 2.
- SW-A6 post-fix cells (lane ec73ff31; `m4-run.sh` grid 8,32 + aorder): QA-meanq (`qa_replay`: a fresh keyed
  request = audit, origin + row roots), QA-meana (`qa_meana`: h lookup misses with fresh keys; + answer), QA-meanr
  (`qa_arev`: an update), QA-meanf (f3a: admit then issue = entry, admission, audit, delivery), QA-meand (f3b: two
  provisions = descriptor + the held provision's empty delta), QA-meanxe (`qa_meanxe`: an admit whose staged entry
  names R′ = R with its first evidence record's first kernel `wall_ms` + 1 while the command carries R →
  error:caller_reference), QA-meanxd (`qa_meanxd`: the descriptor founder test → error:caller_reference),
  QA-attR6-e / QA-attR6-n (measurement: the row arm's R15 items check, `predict` (a + 1, 0, 0) on `R15_PINS` = the
  attempts-map foldl meaning_spec__2+0x5e + relatedLists+0x7f) = census:S + countsweep:S. Roles `A6_READ` =
  constructionValidA6K (A6K), logicalMeaningStep (LMS), meaningStep (MS); iter = `A6_PINS` (audit, origin, answer,
  entry = the frozen `meaning`'s own specialized loops, which the twin reuses = shared pins; row
  `meaningStep_spec__0`, admission, delivery, descriptor = distinct; QA-meand + QA-meanxd unpinned: the descriptor
  loop is shared with the provision guard's membership scan); forbid_re `OLD_A6` = logicalMeaningBy, meaningBy,
  constructionValidStepK, meaning (+ OLD_A7 + attemptCount on QA-attR6). Firing record (~/gate/fvapi-a6-d06d0ce9
  clean, ~/gate/fvapi-a7-08a57500 pre-A6, ~/gate/fvapi-a6plant-{eager,tail,frozen,rel2} + their probes): clean all
  nine pass (q A6K (0,1,1) LMS + MS (0,3,3); a (0,1,1) + (0,4,4); r (1,0,0) + (2,0,0); f (2,0,0) + (4,0,0); d
  (2,0,0) + (1,0,0); xe (1,0,0) + (2,0,0); xd (1,0,0) + (1,0,0); twin pins 1; attR6 9 | 33); pre-A6 all nine FAIL
  (A6 roles INCOMPLETE + the frozen chain entered; QA-meanxe entries X + 1 = the driver reach of the legacy false
  tail; attR6 by forbid); eager (`drop (n - n)`: every list arm walks OLD first) = q/a/r/f + xe NOT-FLAT at the
  pins; tail (a rescan after a failed NEW check) + frozen (the fallback = meaningBy) = xe X + 2 (frozen: + xd and
  xe forbid entered), positive cells pass (near-head successes: non-discriminating); rel2 (the items comparison
  twice) = attR6 relatedLists 2(a + 1) MISSED, q/a/r fail closed on the moved row pin. QA-attR-e/-n stay in the
  aorder, failing by design on SW-A6 drivers (their fold left the checker; firing = `count` X = 8 on d06d0ce9 with
  the exploration runner 2185dc33; `.agent/review.md` row 71). Aorder on d06d0ce9 (34 cells): 26 pass (9 SW-A6 +
  17 earlier) / the 6 SW-A3 cells INCOMPLETE (row 71: the unboxed observe is absent from b3dd2ba3 on) / those 2.
  Probe: region `m4_mp_step` = logicalMeaningStep over the step's prestate (count = attemptCount), case `headbad`
  (row: the payload exact, its attempts head nonempty with an absent root), `MP_TWIN` pins, `mp_step` levels (the
  twin pin + each distinct frozen pin at 0) = 66 cells; clean ea41c777 failed 0 (frozen region = the red record +
  headbad X + 1; step 1 | 0); plant probes × the 33 step cells: eager 18 FAIL (bad + pos at X + 1), tail 10
  (bad/headbad/absent at X + 2), frozen 10 (shared pins X + 2; distinct: the frozen pin > 0). Qualification #20 (the
  graded tree) + #21 (lane ec73ff31; same STOCK, PLANT, MINI, ARM, ARMPLANT; MPROBE
  ~/gate/fvapi-a6probe-ea41c7771f2210ce): `m4-qual fails=0`, 60/60 each.
- SW-A1 red shapes (lane 38e167b4; `count` at X = 8, 32 on ~/gate/fvapi-a6-d06d0ce9): axis A = X admitted entries
  and no deliveries (`a1_entries`), axis B = one entry + X receipts (`a1_receipts`). QA-enthit / QA-entchk /
  QA-entchkc (lookup | check noncertificate | certificate arm on the oldest entry e_1 → answer), QA-enthitn (lookup
  on the newest entry → answer), QA-entmiss (an unadmitted identity → error:missing_entry), QA-entadm (e_1 revision
  2) + QA-entadmn (a new id) → admitted, QA-entdup ((e_1, 1) again, expected 1 → error:duplicate), QA-issold
  (issue-reference for e_1 → issued), QA-issmiss (an unretained entry → error:caller_reference), QA-rcptnew (a new
  receipt → issued), QA-rcptdup (the oldest receipt again → error:duplicate). Roles `A1_READ` (11); HIT pins
  `A1_PINS` (7) = each loop's head load: ENT = `Hist_findScan…entryAt_spec__0` +0x4e (findScan) + +0xda (the
  inlined `oldest` pass after a first match); LER = `latestEntryRevision` +0x4a + LER_B = its `___boxed` copy +0x4a
  (the oracle's field closure runs the boxed wrapper, which inlines its own foldl; the unboxed copy reads 0 on every
  cell); IER = C07's `List_any…issueEntryRetainedFast_spec__0` +0x4e; DB = P17's `List_any…deliveryBinding_spec__0`
  +0x5e; DD = the receipt duplicate test `List_any…Apply_0…conflicts_spec__0` +0x1a. Red record (increments E,
  F − E, R − F of the cumulative hitn; X = 8 | 32; a pin not named = 0): enthit/entchk/entchkc ENT+0x4e (24|96, 0,
  0) DB (0, 16|64, 16|64); enthitn ENT+0x4e (3, 0, 0) ENT+0xda (21|93, 0, 0) DB (0, 2, 2); entmiss ENT+0x4e (24|96,
  0, 0); entadm/entadmn/entdup ENT+0x4e = LER_B (8|32, 0, 0); issold IER (8|32, 0, 0) DB (16|64, 0, 0); issmiss
  IER (8|32, 0, 0); rcptnew DD (8|32, 0, 0) IER (1, 0, 0) DB (2, 0, 0); rcptdup DD (8|32, 0, 0) IER (1, 0, 0).
  P17's two calls per checker run = one per site (plants p17a + p17b, SW-A1 post-fix bullet). The table = each red
  shape's `levels` (`a1_red`): `count` grades it exactly; `grade-log` over the 24 kept raw logs
  (`.scratch/u4/w3/storewalk/a1/a1r-raw/`; scratch `a1r-grade.py` = its first grader) = 24/24 rc 0 (lane 3316b281).
  QA-p17terms (lane 3316b281; axis A: e_1's tuple with other terms ⇒ C07 passes, P17 refuses at the command-values
  site → error:caller_reference; the refusal short-circuits the reachable-record site) = IER+0x4e + DB+0x5e (8|32,
  0, 0). SW-A1 drivers fail these by design.
  Qualification #22 (lane 38e167b4; same STOCK, PLANT, MINI, ARM, ARMPLANT, MPROBE): `m4-qual fails=0`, 60/60.
- SW-A1 post-fix cells (lane 3316b281; `m4-run.sh` grid 8,32 + aorder): QA-<red>-fix for the 12 red shapes +
  QA-p17terms = census:S + countsweep:S. Roles `A1_FIX_READ` (12) = the five lookups' twins, the A1 checker chain
  (crossRecordA1, recordCrossValidA1, constructionValidA1K), `IndexChunks_applyEntry` (the `.entryHeads` edit) +
  missingBy, conflictsBy, callerBindingsByDecidable; iter = `A1_FOLD_PINS` = the maintenance folds at EXACT levels:
  PS8 `PointSidecars_extend_spec__8+0x4e` (entries-map insert), PS9 `…spec__9+0x5e` (receipt-set insert), OVX
  `A3Overlay_extend_spec__2+0x5e` (`.entryHeads`); minima = each switched twin's entries; forbid_re `OLD_A1` (7
  patterns = the red scans + `entryAt(___boxed)?` + `latestEntryRevision(___boxed)?` + `issueEntryRetainedFast`; 9
  symbols on 4ca56f8e). Firing record (~/gate/fvapi-a1-4ca56f8e clean, ~/gate/fvapi-a6-d06d0ce9 pre-A1,
  ~/gate/fvapi-a1plant-NAME = `.scratch/u4/w3/storewalk/a1/a1c-patches.py` plant rows): clean 13/13 census
  missing=0 + countsweep rc 0, flat 8 → 32, OLD_A1 0 calls: lookups ×4 entryAtA1 (3,0,0) + deliveryBindingA1
  (0,2,2), PS9 (0,3,3); entmiss entryAtA1 (3,0,0); entadm/entadmn entryAtA1 + latestEntryRevisionA1 (1,0,0), PS8
  (3,0,0) + OVX (2,0,0); entdup the same twins (1,0,0); issold/rcptnew deliveryDuplicateA1 + issueEntryRetainedA1
  (1,0,0) + deliveryBindingA1 (2,0,0), PS9 (3,0,0); issmiss issueEntryRetainedA1 (1,0,0); rcptdup
  deliveryDuplicateA1 + issueEntryRetainedA1 (1,0,0); p17terms the three (1,0,0), PS9 (1,0,0) = the refused
  proposal's tentative observe; every other pin 0. Pre-A1: 13/13 census rc 1 (missing 8) + `fire` rc 1, each red
  scan FIRED. Plants ent, cas, c07, dup (one oracle field back to the frozen closure), p17a (site 1: crossRecordA1 →
  crossRecordBy), p17b (site 2: recordCrossValidA1 → recordCrossValidBy) fire on: lookups ent + p17a + p17b;
  entmiss ent; entadm/entadmn/entdup ent + cas; issold/rcptnew c07 + dup + p17a + p17b; issmiss c07; rcptdup c07 +
  dup; p17terms c07 + dup + p17a; quiet elsewhere (78/78 as frozen); one `count 8` rc 1 each (forbid-re FAIL); per
  site p17a + p17b DB (0,1,1) on the lookups, (1,0,0) on the issues. A plant's route = its F cells: each enters
  through a caller the clean binary already holds, so the direct-caller census of the scans shows no new site. Route
  multiplicities = E-A40 terms, never a universal count; map depth + receipt byte width = named terms.
  Qualification #23 (lane 3316b281; same STOCK, PLANT, MINI, ARM, ARMPLANT, MPROBE): `m4-qual fails=0`, 65/65 =
  60 + gl-clean/corrupt/absent/empty (`grade-log` over a log written from QA-enthit's red levels: clean | one value
  + 1 | a pin line dropped | empty; fixtures in OUT/gl-in/, since `qg` writes OUT/NAME.log) + fire-usage (a
  selection naming no scan → rc 2 NONE).
- SW-A5 red shapes (lane 3258a86a; `count` at X = 8, 32 on ~/gate/fvapi-a1-4ca56f8e = the pre-A5 driver): axis X =
  X catalog-neutral requests after provision + admit e_1 (`a5_setup`, batches of 64) ⇒ H = X + 3 committed events,
  3X + 5 roots, catalog 1. QA-bascur / QA-baschk / QA-bassem (lookup, check noncertificate, semantic failure at the
  committed head → answer, answer, recorded_failure), QA-bashisd (lookup at e_1's boundary (2, 3), op distance X),
  QA-bashiso (the boundary after X events, distance 4), QA-basmid (the head group's interior op →
  error:stale_basis), QA-baswork (two requests, then a lookup at the working basis → created created answer),
  QA-basstale (admit e_2, then a lookup at the old head → admitted error:stale_basis). Roles `A5_READ` (9); HIT pins
  `A5_PINS` = CAT `List_foldl…catalogAtPrefix_spec__1` +0x4e (per event) + +0x9e (per root), BND
  `Hist_boundaryLoop…generationBoundary_spec__0` +0x4e (per event), DROP `l_List_drop___redArg` +0x4a (per skipped
  cell; shared). Red record (increments E, F − E, R − F; `a5_red`; – = None): bascur/baschk CAT (H, 0, 0) + (3X +
  5, 0, 0), BND (H, 0, 0), DROP (0, –, –); bassem the same, DROP (2, –, –); bashisd CAT (3, 0, 0) + (5, 0, 0), BND
  (H, 0, 0), DROP (2X, –, –); bashiso CAT as bascur, BND (H + 4, 0, 0), DROP (8, –, –); basmid CAT (H − 1, 0, 0) +
  (3X + 2, 0, 0), BND (H, 0, 0), DROP (1, 0, 0); baswork CAT (0, H + 1, H + 1) + (0, 3X + 8, 3X + 8), BND (0, H +
  2, H + 2), DROP (0, –, –); basstale CAT as bascur, BND (H + 1, 0, 0), DROP (4, –, –). Role levels name each
  refusal's conjunct: prefixGeneration (1, 0, 0) (bassem 2 = + its current-op conjunct; basmid 0 = the boundary
  equality refuses first; baswork (0, 1, 1)), generationBoundary (1, 0, 0) (baswork (0, 1, 1)). The guard runs
  once per run that evaluates its command: E when no id draw precedes it in the batch, else F + R once each
  (QA-baswork) ⇒ DROP's F + R (other `List.drop` callers, ∝ X) stay ungraded; the seek's red evidence = bashisd,
  bashiso, basmid. Minima: basisInvalidDecidable, basisDenotesDecidable, CAT, BND ≥ (1, 0, 0) (baswork ≥ (0, 1,
  1)). Graded run: census 8/8 missing 0, count 16/16 rc 0 bad 0; `grade-log` on QA-bashisd's X = 32 log rc 0, a copy
  with DROP + 1 rc 1 = the `None` skip's firing record (the clean log's ungraded F + R pass, the corrupted E fails;
  scratch job `.scratch/u4/w3/storewalk/a5/a5r-graded-job.sh`); its qualification rows = gl-none-skip + gl-none-int
  (A5c, below). QA-basold (A5c) = an older committed group's interior op (op 6 of group 3 = ops 4–7, X events after
  it ⇒ H = X + 7) → error:stale_basis; red on 4ca56f8e at X = 8, 32: CAT (6, 0, 0) + (14, 0, 0), BND (X + 7, 0, 0),
  DROP (X + 1, 0, 0) (the catalog's keepPrefix drop of H − 6), prefixGeneration (0, 0, 0) (the boundary equality
  refuses first). SW-A5 drivers fail the 9 red cells by design: their roles stay linked (census missing 0 on
  ae34a130) while the frozen guard leaves the route (the -fix cells' OLD_A5 scans = 0 calls on the same fixtures) ⇒
  their minima fail. Qualification #24 (lane 3258a86a; same STOCK, PLANT, MINI, ARM, ARMPLANT, MPROBE): `m4-qual
  fails=0`, 65/65.
- SW-A5 post-fix cells (lane 56ec1760; `countsweep` 8,32 on ~/gate/fvapi-a5-ae34a130 = the clean A5 driver):
  QA-bascur … QA-basstale + QA-basold `-fix` = the red cells' fixtures; roles `A5_TWINS` (basisInvalidA5(___boxed),
  basisLiveA5, BasisIndex.committedAt, headGenerationA5, BasisIndex.observe + step); minima = the twin's per-phase
  entries (E; QA-baswork twin (1, 2, 2) + basisLiveA5 (0, 1, 1): the guard after an id draw runs in F + R;
  QA-basstale twin (2, 0, 0); QA-bassem + headGenerationA5); forbid_re `OLD_A5` (8 patterns: basisInvalid /
  ValidAt / Denotes, generationBoundary, prefixGeneration, CAT, BND, a3Oracle's frozen field closure
  `StateOracle_frozen___lam__4___boxed`); levels = the two index-maintenance pins exactly, flat in X: EXT5 = the
  seal's `BasisIndex.extend` insert fold, one step per NEW authority event ((0, 1, 1) after a lookup's / check's
  answer-id draw; (1, 0, 0) for bassem + basstale; (0, 3, 3) for baswork's three accepted commands), OBS5 = the
  overlay's observe fold, 2 per accepted step's NEW event (the tentative observe + the loop's); a refusal at the guard
  folds nothing (basmid + basold (0, 0, 0) both). Firing record: clean 9/9 countsweep rc 0 (levels 4/4, forbids
  16/16 calls 0, flat 8 → 32, bad 0); red-first on 4ca56f8e: census rc 1 missing 9 + `fire` rc 1 (the frozen scans
  FIRED) on all 9. Plants (`.scratch/u4/w3/storewalk/a5/a5c-patches.py` plant rows, `~/gate/fvapi-a5plant-NAME`):
  guard 425eff28 (a3Oracle's field back to the frozen closure), fold fbfd10a4 (the catalog fold in the twin), bnd
  a4ae8d29 (the boundary loop in the committed arm), seek 8489aede (prefixGeneration after a committed hit)
  fire on: bascur, baschk, bassem, bashisd + bashiso all four; basmid + basold guard, fold + bnd; baswork
  guard + fold; basstale guard alone; quiet elsewhere (36/36 as frozen); one `count 8` rc 1 each, its forbid-re FAIL
  lines naming the restored scans (guard QA-bascur-fix bad=17: the 8 OLD_A5 scans + the twin's minima; fold
  QA-bashisd-fix bad=1: CAT; bnd QA-basold-fix bad=5: generationBoundary + BND + committedAt's minimum; seek
  QA-bashisd-fix bad=1: prefixGeneration).
  Each plant enters through a caller the clean binary already holds or names its new caller (bnd + seek:
  basisLiveA5 → generationBoundary | prefixGeneration). Index-maintenance multiplicities = E-A40 terms, never a
  universal count. Qualification #25 (lane 56ec1760; same STOCK, PLANT, MINI, ARM, ARMPLANT, MPROBE):
  `m4-qual fails=0`, 67/67 = 65 + gl-none-skip (rc 0: the `None` phase skipped) + gl-none-int (rc 1: a corrupted
  E level of the `None`-graded DROP pin).
- SW-A8 red shapes (lane cd31ba13; `count` at X = 8, 32 on ~/gate/fvapi-a5-ae34a130 = the pre-A8 driver): setup
  `a8_setup(d, h)` = provision P + C, d challenges provisioned after C, h catalog-neutral requests (batches of 64); the
  frozen `Hist` scans walk newest-first ⇒ the padding sits after the queried item. QA-chalm (d = X: a C06 admit naming
  a staged-only challenge → error:caller_reference), QA-chalh (h = X: C06 naming C → admitted), QA-chald (d = X: C06
  naming C → admitted; both loops = the coupled cell), QA-chalnew (h = X: one batch [C09 of a staged challenge, C06
  naming it] → provisioned, error:caller_reference), QA-provd (d = X: C09 repeat of the oldest descriptor P →
  provisioned, a no-op), QA-provm (d = X: C09 of a new challenge → provisioned), QA-provh (h = X: C09 repeat of P →
  provisioned; the H control). Roles `A8_READ` (7) = `committedChallengeFast`, CHF0 / CHF1 / CHF11 = its authority,
  descriptor + later-descriptor loops, MEM = `List_elem…meaning_spec__8` (C09's membership; shared with the SW-A6
  twin's NEW-descriptor membership), `StateOracle_frozen___lam__2___boxed` + `…lam__5___boxed` (a3Oracle's inherited
  C06 + C09 fields); HIT pins `A8_PINS` = CHF1+0x24 (the first descriptor), CHF11+0x6e (each later one), CHF0+0x4e
  (per authority event), CHF0+0xae (per root of an event passing command + generation), MEM+0x1a (per membership
  element). Red record (`a8_red`: exact increments, every cell in phase E alone = (v, 0, 0); pins in that order):
  chalm (1, X + 1, 0, 0, 0); chalh (1, 0, X + 1, 1, 0); chald (1, X, X + 1, X + 1, 0); chalnew (1, 2, X + 3, 2, 3);
  provd (0, 0, 0, 0, X + 2); provm (0, 0, 0, 0, X + 3); provh (0, 0, 0, 0, 2) = flat. Entry levels name each route: the
  C06 field 1 on chal*, the C09 field 1 on prov* + chalnew, CHF0 1 on chalh / chald / chalnew, CHF11 1 on chalm / chald
  / chalnew, MEM entries provd 1, provh 1, provm 2, chalnew 2 (an accepted provision adds the SW-A6 twin's
  NEW-descriptor membership: + 1 entry, + 1 element). Minima: chal cells the C06 field, `committedChallengeFast`, CHF1
  ≥ (1, 0, 0); prov cells the C09 field, MEM ≥ (1, 0, 0). Graded run: census 7/7 missing 0, count 14/14 rc 0 bad 0
  (10 levels each); `grade-log` on QA-chald's X = 32 log rc 0, a copy with CHF0+0x4e + 1 rc 1 (scratch job
  `.scratch/u4/w3/storewalk/a8/a8r-graded-job.sh`); the exploration at X = 8, 32, 128 = the same table. SW-A8 drivers
  fail these by design. Qualification #26 (lane cd31ba13; same STOCK, PLANT, MINI, ARM, ARMPLANT, MPROBE): `m4-qual
  fails=0`, 67/67.
- SW-A8 post-fix cells (lane 466767b5; `countsweep` 8,32 on ~/gate/fvapi-a8-1f57a8f6 = the clean A8 driver):
  QA-chalm … QA-provh `-fix` = the red cells' fixtures; roles `A8_TWINS` (committedChallengeA8 + descriptorHasA8
  (+ `___boxed`), KeySet_note, the overlay's observe folds OBS8E (a step's NEW events) + OBS8R (each event's roots))
  + MEM on QA-chalnew + QA-provm (an accepted provision runs the SW-A6 twin's NEW-descriptor membership once);
  minima `A8_FIX_MIN` (the C06 twin on chal*, the C09 twin on prov* + chalnew); forbid_re `OLD_A8`
  (committedChallengeFast + CHF0 / CHF1 / CHF11 + any `StateOracle_frozen___lam__N___boxed`: a3Oracle overrides all 16
  fields from SW-A8 on) + MEM on the 5 cells without an accepted provision; levels `A8_FIX_LEVELS` EXACT, phase E
  alone, flat in X: (C06 twin, C09 twin, KeySet_note, OBS8E+0x4e, OBS8R+0x4e) = chalm (1, 0, 0, 0, 0), chalh + chald
  (1, 0, 6, 2, 6), chalnew (1, 1, 2, 2, 2) + MEM (1, 1), provd + provh (0, 1, 0, 0, 0), provm (0, 1, 2, 2, 2) + MEM
  (1, 1) (observe runs twice per accepted step: the tentative overlay + the loop's; an admit's NEW event = 3 roots, a
  provision's = 1). The index point's map path (GenIndex keys) = a named bounded probe, not graded. Firing record:
  clean 7/7 countsweep rc 0 (levels, minima, forbids, flat 8 → 32, bad 0); red-first on ae34a130: census rc 1
  missing 9 + `fire CELL-fix 8 … OLD` rc 1 on all 7. Plants (`.scratch/u4/w3/storewalk/a8/a8c-patches.py` plant
  rows, `~/gate/fvapi-a8plant-NAME`): guard06 / guard09 (a3Oracle's field back to the frozen projection: the build
  materializes the frozen closures lam__{0,1,2,5,6,7}___boxed and drops the unused twin symbol), scan06 / scan06m
  (the frozen qualifier beside the twin on a hit / miss), scan09 / scan09m (the membership walk beside the twin on a
  hit / miss): fire matrix = the frozen table (guard06 on chalm chalh chald chalnew; guard09 on chalnew provd provm
  provh; scan06 on chalh chald; scan06m on chalm chalnew; scan09 on provd provh; scan09m on none of its 5 cells;
  quiet elsewhere); one `count 8` rc 1 per fire-plant naming its forbid; scan09m's two counts rc 1 at the predicted
  levels (MEM entries 2, pin 3 | 11). Prediction error (classified, no runner edit): scan09's counts on chalnew-fix +
  provm-fix = rc 1 bad=2 where rc 0 was predicted: the plant binary lacks the role symbol `descriptorHasA8___boxed`
  (its lambda calls the unboxed twin; nm 0) ⇒ INCOMPLETE, fail-closed. Qualification #27 (lane 466767b5; same STOCK,
  PLANT, MINI, ARM, ARMPLANT, MPROBE): `m4-qual fails=0`, 67/67 (wall 7,273 s; runner lines m4-probe.py 3f8057c2, m4-run.sh 5028b2a3, m4-qual.sh a75935b0).
- Section A symbols map `tests/store/tierb/m4-sectionA.json` (`--symbols`; a section A driver's roles + registered
  traces; its own M4 ruling = owed at the combined checkpoint, `.agent/review.md` section A M4 role map): T2's
  writer = the twin `overflowingNewFast`, its trace = the stock T2 trace (authority: the SW-A4 row's "T2
  records/ranks kept" + the A4c freeze); `m4-arm.json`'s T2 stays (it serves arm 06a8a520). Firing record (lane 7ca4ba73): `sweep:T2` +
  `repeat:T2` on b9ebbd02 = 0 B born at every CHECK (the frozen check: 528 B per call); T2 controls re-derived on the
  twin, ~/gate/fvapi-a4plant-t2parse (a literal 2^53 − 1 in a per-row predicate: 16 B born per CHECK at H 100, 200 +
  300) + t2copy (a copied revision spine: 2,424 | 5,064 | 7,704 B at the first CHECK at H 100 | 200 | 300), FAIL
  at each H.
- Change law: an edit to any of these runners reruns `m4-qual.sh` in its commit (every plant at its expected exit);
  an edit to a §2 shape or §3 region also reruns its stock cell (`m4-run.sh … CELL`) + compares it to the stock record.
