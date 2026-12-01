---
paths:
  - "tests/store/model/a1-cases.py"
  - "tests/store/model/A1Seam.lean"
  - "Fvapi/Store/PointSidecars.lean"
  - "Fvapi/Store/A3Overlay.lean"
  - "Fvapi/Store/DevRuntime.lean"
---

# SW-A1 targeted cases + seam (`tests/store/model/a1-cases.py`, `tests/store/model/A1Seam.lean`)

- Run on vflab from the repo root with the blind tree staged at `.lake/blind`:
  `python3 -I tests/store/model/a1-cases.py DRIVER .lake/blind [T1 T4 T6 T7 T9 T10]`; rc 0 = every selected case
  passed, 1 = a case failed (its error printed), 2 = usage. Cases = the `| SW-A1 |` test clauses the blind suite of
  record leaves partial (researcher-34): T1 the real oldest-retained revision (lookup + check naming revisions 1 and 2,
  an issue for revision 1 after 2), T4 a P17-only mismatch (other terms | another offered archive → caller_reference,
  the exact receipt → issued), T6 one batch over the serial prestate (no forward match, the same-batch entry + receipt
  + head, no refused match), T7 (model) the reopened root (entry map, receipt set, a new receipt, an unretained
  tuple), T9 the admission CAS vs duplicate (+ expected = MAX), T10 the refusal rank at a miss. Setup + accepted
  commands go through the blind suite's oracle-checked World; refusals = raw sends. A TestsU4 draft stamps the next
  generation at creation ⇒ draft right before its batch (T6 drafts all three for its one batch).
- Seam (exe `fvapi-store-a1-seam`: `lake build fvapi-store-a1-seam && .lake/build/bin/fvapi-store-a1-seam`, rc 0 iff
  every case passes) = the clause "an invalid raw tuple outside the fast domain" (natively the receipt codec refuses
  a malformed tuple before C07, researcher-34 T8) + P17's two sites in isolation (no native route reaches a site-2
  negative: the command values, the NEW delivery record and the effect schema's receipt ref all name the command's
  own receipt; measured deliveryBindingA1 = 2 per accepted issue at 8 and 32 OLD receipts) + the receipt set, the CAS
  read and entryAt's oldest answer on an invalid twin-identity state: 41 cases (c07 13, p17 9, site1/site2 8, dup 4,
  cas 4, entryAt 3), each twin = frozen = the expectation read off C07's literal tuple.
- A1 is a proved refactor ⇒ the cases pass on pre-A1 drivers too (d06d0ce9: all six pass); the seam compares each
  twin with its frozen function (it links the A1 twins, so it has no pre-A1 build): the credit of both = the mutants
  they kill. Firing record (lane 3316b281; mutants = workspace-only patches of the final SW-A1 tree, frozen
  with their seam in `~/gate/fvapi-a1mut-NAME`; shas = driver | seam): clean 4ca56f8e | 6ee899f1 = all pass; rev
  8a5f2a34 | 6078dc97 (entryCompare ignores the revision) = T1 T6 T10 + c07-absent-revision p17-exact-newer
  entryAt-hit entryAt-absent; terms 45b1cd72 | da250c78 (deliveryBindingA1 without terms) = T4 + p17/site1/site2-terms;
  startent e550156b | f8ebb43d (ofState folds no entries) = T7 + c07-exact(-newer) p17-exact(-newer) site1/site2-exact
  entryAt-oldest-dup entryAt-hit; startrcpt f7854ab2 | b84eaad4 (no receipts) = T7 + dup-same; tupleorder 8fef34b0 |
  01fbc9c1 (entryKeyOf? parses the reordered tuple) = c07-reordered; tupleextra 4cc07d85 | c3f8fbb1 (trailing members
  ignored) = c07-extra-member; cas0 00d1d857 | 202e24df (absent arm = 1) = all six + cas-absent; casoff 2f5f1f2d |
  cd1da544 (head − 1) = T1 T6 T9 + cas-latest/single/max; newest d4fec42b | 544e9786 (insert, not insertIfNew) =
  entryAt-oldest-dup; prefix b61245b9 | f4493f36 (bytesCompareFrom decides at byte 0) = T1 T7 + dup-other-terms
  dup-other-entry dup-member-order; ovent 5e1673fb, ovrcpt f3185346, ovheads 0c51dcf7 (A3Overlay.extend hides NEW
  entries | receipts | head edits) = T6 alone. Post-freeze set (registered after those 13 ran, before its own run;
  `~/gate/fvapi-a1post-NAME`): c07miss 8c2dd7d5 | f08973f2 (C07's parse-miss arm → true) = the 9 malformed-tuple c07
  rows; p17miss 1a723269 | 90cebdeb (the keyed lookup's `.any` → `.all`) = p17 absent/reordered/extra-member/
  negative-revision/null + site1/site2-absent; offer 9cce22cc | 31a563cd (no offered-archive conjunct in the
  no-certificate arm) = T4 + p17/site1/site2-offer; idcmp 1c33d78d | 3996b88d (entryCompare ignores the id) = T9 +
  c07-absent-id. Every other (case, mutant) passes. Seam rows killed: the 13 alone 23 of 41, with the post-freeze set
  41 of 41. Uncredited: T9's expected = MAX case, T10's two retained-tuple controls + its outside-the-quantifier guard
  case. p17-reordered / -extra-member survive tupleorder / tupleextra and p17/site1/site2-absent survive rev: the
  identity conjunct `entryValue entry.identity = field payload "entry"` refuses the wrong entry a lossy key returns.
  Rerun on the SW-A5 tree (lane 56ec1760; SW-A5 edited `A3Overlay.extend`'s tail + A1Seam.lean's overlay literal ⇒
  ovheads re-anchored: the entry-heads line now ends in a comma; `~/gate/fvapi-a5a1mut-NAME` = the `a1mut` rows of
  `.scratch/u4/w3/storewalk/a5/a5c-patches.py`; shas = driver | seam): clean ae34a130 | eb716ec5 all pass; rev
  48a54034 | 6492488d, terms 56a9f837 | b07703d1, startent dda5d4bc | 66121c6d, startrcpt 01dd6936 | 0582f310,
  tupleorder cdba01e3 | 3a4d7ef8, tupleextra 5fb4929d | f9540795, cas0 f31003e3 | 6ba7bb7c, casoff 772a86f2 |
  2b878448, newest 35163942 | 0b93ac40, prefix 9334d0f2 | fef04053, ovent 601254f8 | eb716ec5, ovrcpt fc6fd281 |
  eb716ec5, ovheads 50996c66 | 3a99775c, c07miss 85013c5e | dad3cd59, p17miss 3a0993fa | ddaa9118, offer cf5e7a49 |
  34759057, idcmp 0821987f | bb52b5a8 = the kill sets above, case + seam row alike.
  Rerun on the SW-A8 tree (lane 466767b5; SW-A8 edited `A3Overlay.extend`'s tail + A1Seam.lean's overlay literal;
  anchors unmoved; `~/gate/fvapi-a8a1mut-NAME` = the `a1mut` rows of `.scratch/u4/w3/storewalk/a8/a8c-patches.py`;
  shas = driver | seam): clean 1f57a8f6 | c2b71723 all pass; rev 0bf5fabc | bc961b70, terms 3e45123c | e537e166,
  startent 00f4a843 | 6f107967, startrcpt 0170ad4b | 4195fdd6, tupleorder d70a6b1e | 9788c6b9, tupleextra 961ae686 |
  4b878ac2, cas0 68b24ab4 | 905ff5cb, casoff 74a61a7a | 39d8da5b, newest 3b38db78 | e03f11de, prefix 4ac34881 |
  d3799fee, ovent 23ce9050 | c2b71723, ovrcpt 594949a9 | c2b71723, ovheads ff71c283 | 07756a29, c07miss 9dda0080 |
  2ff00a6f, p17miss 3733d0cc | 019bb16b, offer d8488754 | 03d05a4b, idcmp d5d4d41a | 85c32d4a = the kill sets above,
  case + seam row alike.
- The mutants regenerate from `.scratch/u4/w3/storewalk/a1/a1c-patches.py` (`list | check DIR | apply NAME`; build +
  freeze recipes `a1c-build-job.sh` + `a1c-post-job.sh`, beside the SW-A1 M4 plants and the a2/a3/a6/a7
  re-derivations); scratch until the `.agent/deferred.md` row "Section A case mutants + M4 plants" lands.
- Change law: an edit to a1-cases.py, A1Seam.lean or the code they cover (`entryKeyOf?`, `entryCompare`,
  `bytesCompareFrom` + the entries/receipts sidecars in `PointSidecars.lean`; `issueEntryRetainedA1`,
  `deliveryBindingA1`, `entryAtA1`, `latestEntryRevisionA1`, `deliveryDuplicateA1`, the A1 checker chain + `extend` in
  `A3Overlay.lean`; DevRuntime's three checker sites) reruns both on the clean driver and on every mutant: each case
  still passes clean and each kill set holds. An edit that is comment-only, or that leaves the clean driver's (for
  the seam: the seam binary's) sha256 unchanged, reruns nothing: the cases grade compiled behavior alone.
