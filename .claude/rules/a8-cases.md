---
paths:
  - "tests/store/model/a8-cases.py"
  - "tests/store/model/A8Seam.lean"
  - "Fvapi/Store/DescriptorPoints.lean"
  - "Fvapi/Store/A3Overlay.lean"
---

# SW-A8 targeted cases + seam (`tests/store/model/a8-cases.py`, `tests/store/model/A8Seam.lean`)

- Run on vflab from the repo root with the blind tree staged at `.lake/blind`:
  `python3 -I tests/store/model/a8-cases.py DRIVER .lake/blind [T2 T4 T5 T6 T7 T8 T10 T11]`; rc 0 = every selected case
  passed, 1 = a case failed (its error printed), 2 = usage. Cases = the SW-A8 test clauses the blind suite of record
  leaves partial or undriven (researcher-36) + the direct same-batch pair T2 + the cross-batch repeat T6; each case's
  commands + expected tags = the file's docstring. Setup + accepted commands go through the blind suite's
  oracle-checked World (its serial oracle models C06's committed-challenge rule + C09's no-op); refusals = raw sends.
- Seam (exe `fvapi-store-a8-seam`: `lake build fvapi-store-a8-seam && .lake/build/bin/fvapi-store-a8-seam`, rc 0 iff
  every asserted row passes) = the clauses no native route reaches (a C09 alias ref, a committed digest under another
  kind or length, is refused by the record load before the membership test): the twins `committedChallengeA8` +
  `descriptorHasA8` over `GenIndex.ofState base` + the NEW key set observed over a serial step's NEW events, beside
  the frozen `CommittedChallenge` + descriptor membership, on hand-built states. 8 grid rows (54 cases each: every
  receipt triple + every ref over 6 digests × 3 lengths × 2 kinds → twin = frozen; bases = genesis, committed
  provisions, NEW provisions, late groups, alias kinds, alias lengths, NEW alone); 5 C06 + 7 C09 named rows
  (committed, other kind, wrong length, NEW, never seen; + profile, profile-as-challenge) at their expected value on
  both sides; 3 invalid-state rows (a stored descriptor without its provision event, a descriptor root on a
  non-provision event, a committed event past the generation: the violated validity conjunct is asserted; twin vs
  frozen on them = INFO lines, 1 of 54 differs on each, no verdict: the twins' domain = valid serial prestates).
- A8 is a proved refactor (`committedChallengeA8_eq`, `descriptorHasA8_eq`) ⇒ the cases pass on pre-A8 drivers too
  (ae34a130: all eight pass); the seam links the twins, so it has no pre-A8 build: the credit of both = the mutants
  they kill. Firing record (mutants = workspace-only patches of the final SW-A8 tree, frozen in
  `~/gate/fvapi-a8mut-NAME`; shas = driver | seam; a field-level mutant leaves the seam untouched: it calls the twins
  directly): clean 1f57a8f6 | 6d961312 = all pass; c06new cd2e2571 (C06 also reads the NEW key set) = T2; c06any
  8b2e6f73 (the C06 field = true) = T2 T4 T5 T8 T10 T11; c09nonew 8f577fc6 (C09 without the NEW key set) = T7;
  c09nogens b84728e9 (C09 without the committed index) = T6 T10; obsnone b3b4685a (observe adds no key) = T7; keykind
  36763b78 | 5efd0b94 (the C06 key's kind = profile) = T2 T4 T5 T8 T10 T11 + c06-committed c06-other-kind + 4 grid
  rows; keybytes 7e15742b | b5d6a432 (length + 1) = the same six + c06-committed + 5 grid rows; keylenm ef1188a5 |
  d725fe64 (length − 1) = the same six + c06-committed c06-wrong-length + 5 grid rows; c06true ac78dfb6 | 0394d13d
  (the C06 twin = true) = the same six + c06-other-kind c06-wrong-length c06-new c06-never-seen + all 8 grid rows;
  haskind 3df0859e | cded598e (the C09 key's kind = challenge) = T6 + c09-other-kind c09-profile + 7 grid rows;
  hasprof 25a36df2 | 4fbdc580 (kind = profile) = T6 T7 T10 + c09-committed c09-new c09-profile-as-challenge + 7 grid
  rows; haslen bb1d3fef | 2193222d (length 0) = T6 T7 T10 + c09-committed c09-new c09-profile + 7 grid rows; haslenm
  d1b0d492 | 6181e953 (length − 1) = T6 T7 T10 + c09-committed c09-wrong-length c09-new c09-profile + 7 grid rows;
  notenone ca4af42e | a38943fb (`KeySet.note` inserts nothing) = T7 + c09-new + the 6 grid rows with a NEW
  provision; c09true 69c15440 | 9e48bcae (the C09 twin = true) = all eight cases (the scene's own provisions become
  no-ops) + c09-other-kind c09-wrong-length c09-profile-as-challenge c09-never-seen + all 8 grid rows; every other
  (case, mutant) passes. 15 mutants, no survivor; every case, grid row and named row is credited; uncredited = the 3
  invalid-state rows (they assert the state, not a twin). Blind suite of record on the two mutants the plan named:
  c06new fails `C06-same-batch-C09-not-yet-committed` alone, c09nogens fails
  `C09-provision-orphan-selection-exact-noop` alone; the clean driver passes both.
- The mutants regenerate from `.scratch/u4/w3/storewalk/a8/a8c-patches.py` (`list | check DIR | apply NAME`; build +
  freeze recipes `a8c-build-job.sh` + `a8c-build2-job.sh`, beside the SW-A8 M4 plants and the a1/a2/a3/a5/a7
  re-derivations); scratch until the `.agent/deferred.md` row "Section A case mutants + M4 plants" lands.
- Change law: an edit to a8-cases.py, A8Seam.lean or the code they cover (`Fvapi/Store/DescriptorPoints.lean`; the
  overlay's `gens` + `descNew` fields, `ofRoot`, `observe` and a3Oracle's `committedChallenge` + `descriptorHas`
  fields in `A3Overlay.lean`) reruns both on the clean driver and on every mutant: each case still passes clean and
  each kill set holds. An edit that is comment-only, or that leaves the clean driver's (for the seam: the seam
  binary's) sha256 unchanged, reruns nothing: the cases grade compiled behavior alone.
