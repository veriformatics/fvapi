# U4A store walk SW-N26 — bounded observation capture: unit contract

Status: v1 under revision (consultant-74, `.scratch/u4/w3/n26/consultant-74.md`). Rule 2 + the owner table are unsound: steward A64 already puts each reply's wrapper + final emission under the owner bound L(t) ≤ B per reached phase (`.scratch/u4/w3/n26/consultant-73.md` R-1 "Owner vs wire"). Rules 1 + 3, the chunk step (Valid is not monotone in c), page fit, the pairs and N26c = revise. N26a (pure refinement, lane dc0329a8) stands; N26b waits for v2 + the user's ruling on observation-reply emission.

Row = `docs/contracts/U4A-storewalk.md` `| SW-N26 |` (FROZEN). Tables = E-A24b, E-A25b, E-A57 (lane
`docs/contracts/U4-tables.md`). Steward = A64 (consultant-73: R-1 keep the frozen soft inline guards; R-2 + R-3 =
E-A57 §§2–3; no blind expectation change). Tier: kernel (dev-model diagnostic driver + proofs). Law:
`.claude/rules/store.md` (frozen functions = oracles, twins beside them + refinement theorems),
`.claude/rules/suites.md`, `.claude/rules/tierb-reversal.md` (C2 approval rows name the equivalence theorem).

Parts, each its own red-first lane chain:
- N26a inline: count-only decision, one materialization (pure refinement of the frozen inline branches).
- R1-c corrective: the V01 header cap on the inline observe reply (E-A57 §1; behavior change by ruling).
- N26b paged start + pages from the frozen source (E-A57 §§2–3; behavior changes by ruling).
- N26c owner + lifetime theorems over the result (the charge model below).

Frozen oracles: `ModelObserve.encode`, the pre-N26 bodies of `DevRuntime.observe` (model arm) and
`ModelOps.pausedFrame`, `DevRuntime.startObservation`, `ModelCapture.sections` + `materialized`,
`DevTransfer.{dataSection, fileItems, fitPage, pageValue, pageAttachments}`. Export transfers (X3/X4) keep their
eager path, owner and limits.

## Charge model (Part C statement)

MAIN ruling inside A64's envelope ("the owner/emitter construction and proof" = MAIN's open decision). Independent
consultant pass owed (`.agent/review.md`).

Units = logical bytes: a JSON value counts its canonical printed size `(print v).size`; a byte buffer its length; a
reference into the frozen source 0. A reply frame F = (header, attachments): H(F) = printed size of
`completeHeader header attachments`, D(F) = Σ attachment lengths, cost(F) = H(F) + D(F) (V01 length + count lines
excluded: E-A24b Paging). B = `observation_limits.bytes` (`machine.byteLimit`; pure backend
`config.observationBytes`); C = min(B, 16 MiB).

| owner | holds | charge | limit | reserved | released |
|---|---|---|---|---|---|
| epoch | `machine.events` | E = `machine.eventBytes` | E ≤ B | `ModelIO.emit`, before the append (unchanged) | `capture_ack` (`acknowledgeEpoch`) |
| source | the machine (keyed tables, ack `Hist`), the paused operation's accepted list; pure backend: the state's ack `Hist` | 0 = one version, shared with the live state | — | — | — |
| transfer | descriptor value, section totals, chunk size, frontiers, the originating request | T = printed size of the descriptor (`Transfer.start`) | E + T ≤ B | at start, before the transfer is stored | diagnostic-release; continue / crash with the matching stop; close; `capture_ack`; replacement by a later start |
| frame | the reply under construction for the current request: values, attachment copies, completed header, its serialization | per reply kind | per reply kind | by a count, before any of its values or bytes exists | end of that request's `writeFrame` |
| scratch | count + setup state: ≤ 1,025 borrowed body references, running integers, one item value at a time | 0 retained content | — | — | end of the count |

Frame limits per reply kind:
- inline observe: selection charge = printed inner observation (its attachment metadata included) + distinct raw
  attachment bytes ≤ C, ≤ 1,024 attachments (E-A57 §1 = the frozen guard); and H ≤ 16 MiB (V01; R1-c: over ⇒ the
  paged alternative, no oversized header).
- inline stop: the same selection charge; and H ≤ 16 MiB ∧ cost ≤ 16 MiB for the complete stopped frame (frozen).
- continue: no observation frame of its own (the nested normal reply, unchanged).
- observation descriptor (observe start, compact stop): cost ≤ C (E-A57 §2).
- observation page: the longest complete-item prefix with ≤ 1,024 items + attachments, H ≤ C, cost ≤ C (comparator
  unchanged); the empty terminal page: cost ≤ C.

Rules:
1. Reserve before allocate. Each frame kind's cost comes from a count over the frozen source (exact canonical
   widths; no value, print buffer, hash or byte copy), the limit is decided on the count, the frame is built once
   after the decision, and the count equals the built frame's cost by theorem. A refused count builds nothing.
2. Retained = E + T ≤ B. A frame is never added to the retained sum, and no item, part or image list survives a
   request: the transfer holds totals + frontiers. Grounds: E-A25b states two comparisons ("bytes bounds retained
   diagnostic event/materialization/iterator/page ownership; each complete emitted observation page's canonical
   header+attachments also fits bytes and 16MiB"), and blind
   `D-model-paged-image-over-16MiB-real-selected-bytes` (TestsU4 934bc19 `cases_epochs.py:269–283`; profile bytes =
   16,777,216 = C) needs data pages that fill C beside a nonempty epoch — one sum E + T + cost ≤ B would refuse a
   case A64 keeps.
3. One source version. While an observation transfer is live, the state's machine (pure: its ack log) is the
   transfer's source; every operation that changes either releases the transfer first.
4. Logical ≠ native. A frame's content counts once across its representations (value tree, completed header, print
   buffer, stream writes). The V01 writer's native factor + the count pass's transient garbage = native evidence at
   the combined checkpoint against a threshold frozen before the run, never a consequence of these theorems.

Theorems owed (N26c), over the shipped functions:
- C-ret: every reached state with a live observation transfer has E + T ≤ B.
- C-frame: each observation reply the driver returns meets its frame limit (inline observe, inline stop, descriptor,
  compact stop, page, terminal page).
- C-exact: each count = its built frame's cost (N26a: the selection charge, the stop + observe wrapper counts;
  N26b: descriptor + page counts).
- C-src: rule 3 as an invariant of the dispatch.
- C-close: close-drain's two formats — the first reply's frame ends before the second's reservation; the first
  transfer is released before the second's reservation; ids + error order unchanged (counter 1 ⇒ visible id 2, next
  3; counter 2^128 − 1 ⇒ `diagnostic_id_overflow` before the second emission).

## N26a — inline, pure refinement

- A1 sizer `ObserveSize.charge` / `fits` over the keyed tables. `N26Size.encode_fits` (lane b4acfe1a): the frozen
  encode over the projection = if `fits` then some (restated value, arena attachments) else none; premise E-A28
  `Sha256Output32` as a theorem argument.
- A2 builder over the keyed tables: key-order folds, keyed exact-byte intern (first-use ids), pushes, one sha256 per
  distinct attachment, no print. Under `N22Unique.RuntimeInv`: = the frozen value and attachments (value,
  attachment order, ids, bytes).
- A3 `encodeBy` = the sizer decides, the builder builds: = the frozen encode over the projection for every machine
  with `RuntimeInv` (+ E-A28).
- A4 stop-frame count: the complete stopped header's size + raw bytes from counts (pending, accepted, acknowledged,
  inner observation, outer blobs) = the frozen `pageCost` of the built frame; decision = frozen.
- A5 sites: `observe` (model, inline) + `pausedFrame` run the twins; each = its frozen body on every state whose
  machine has `RuntimeInv`; the frozen bodies stay as proof-only oracles; premises are derived at the driver
  (`MachineOK.persistence`), never tested at run time.
- A6 early exit: `tallyCut` reads no further body once the bodies fix the decision (distinct raw bytes > C, or the
  1,025th distinct body): `imageCut` leaves the counts as they are from then on. `N26Size.tallyCut_spec`: the same
  decision as the exact `tally`, and = `tally` on a fit. A no-fit fixed by item sizes alone is decided at the end of
  the count: rows visited, no further distinct body, nothing built.
- A7 no behavior change: blind suite of record green on the new driver; c2-check pass, each changed or added closure
  declaration with an approval row naming its A3 / A5 theorem; store smokes + Python driver checks.
- A8 evidence: (i) the parity theorems `N26Build.encodeBy_eq`, `N26Sites.inlineStop_eq` / `pausedFrame_eq` /
  `observe_eq`, `N26Reached.*` = the property test of a proved predicate (`.claude/rules/tests.md`); (ii) blind
  suite of record + store smokes + Python driver checks on the wired driver; (iii) pairs R1-a, R1-b, R1-d = driver
  cases `tests/store/model/n26-cases.py`, landing with the R1-c corrective; (iv) native cost cells (inline count =
  no frozen-encoder entry, no build on a refused count, no body read after the cut; plants: the frozen encode
  restored, a build before the count) = review row "SW-N26 acceptance": design owed to a scientist, graded at the
  combined checkpoint on the closing driver (as SW-N8).

## R1-c corrective (E-A57 §1)

Frozen: inner + raw ≤ 16 MiB selects inline, the completed observe header > 16 MiB, `writeFrame` throws
`response_header_limit` ⇒ rc70 `runtime_io`, no reply. Ruled: the completed observe header is counted before the
build; over 16 MiB ⇒ the paged observe alternative. Red/positive pair R1-c below; its own lane commit pair, after
N26b's start: the positive arm needs a start without the eager aggregate charge (the R1-c image's eager item bytes
exceed B). The N26a parity theorems stay about the frozen soft guard.

## N26b — paged start + pages from the frozen source

Content oracle (proof-only for observation transfers): `ModelCapture.sections (source.map project) acks accepted c`
= the 15 eager sections at chunk size c. Export keeps `DevTransfer.exportSections` + `fitPage` unchanged.

Representation: a section = name + total + frontier; an observation transfer holds no item, part or image list: it
holds the frozen source (the state's machine, else the state's ack log; the paused operation's accepted list), the
chosen `chunkBytes` and the totals. Section order + names, the descriptor shape, ids and the page grammar = E-A24b /
E-A25b unchanged.

Start (`startObservation`), in order:
1. The id check (`diagnostic_id_overflow` first, unchanged).
2. One count pass over the source: every section's total (empty versions, ack + accepted, one part per zero-length
   file included), every section's largest singleton page cost, and per chunk candidate the data total + its largest
   singleton data page cost. Work = rows visited + file bytes reached (lengths); values = one item at a time.
3. Chunk = the largest c ∈ [1, 65,536] with Valid(c); the candidates searched = 65,536, the band (C − K, C − 381],
   C − K and 9, 99, 999, 9,999 (K = the proved bound on a singleton data page's overhead); no valid candidate ⇒ rc70
   `observation_limit`, no descriptor.
4. Valid(c) = E + T(c) ≤ B ∧ the descriptor reply's cost ≤ C (its actual wrapper: observe start, compact stop) ∧
   every section's largest singleton page cost ≤ C ∧ every section's terminal empty page cost ≤ C.
5. The transfer is stored with frontiers 0; the reply = the descriptor.

Page (`diagnosticPage`, observation): the window = the ≤ 1,024 items from `position`, produced from the source
(rows skipped by count, values built for the window alone); count = the largest k ≤ window with H(k) ≤ C ∧
H(k) + D(k) ≤ C on exact counted sizes; attachments = those k parts' bytes copied from the source lists; a file
descriptor's sha256 = the streaming digest over ≤ 65,536-byte chunks.

Predicates:
- B1 content: every section range's items, parts, ids + hashes = the oracle's slice at the chosen chunk (a file's
  digest = the oracle's under the visible premise "streaming digest = one-shot digest": native in U3 S3 + the blind
  reassembly; table erratum owed for its visibility).
- B2 page: count = the longest complete-item prefix under ≤ 1,024 items + attachments, H ≤ C, cost ≤ C;
  `next_position` iff more remain; position = total ⇒ the exact empty page; the same request ⇒ the same reply.
- B3 start soundness: a stored observation transfer has a nonempty fitting page at every position < total of every
  section, a fitting terminal page, a descriptor reply within C and E + T ≤ B ⇒ no page request on it answers rc70.
- B4 chunk: Valid(65,536) ⇒ 65,536; else the largest valid c; rc70 ⇒ no c ∈ [1, 65,536] is valid (a property test
  against the brute-force reference until proved).
- B5 unchanged: export transfers, frontier / retry / release / abort / `capture_ack` / close / continue / crash
  lifecycle, ids, the first real error and its classification.
- B6 behavior: blind suite of record green; pairs R2-a … R3-b + the close-drain controls as driver cases, each red
  first where the ruled outcome differs from the frozen one.

## N26c

The charge-model theorems C-ret, C-frame, C-exact, C-src, C-close over the N26a + N26b functions.

## Red/positive pairs (A64; source predictions until run — a run that differs corrects the row with its evidence)

Base = the pinned `configure()` of TestsU4 `oracle.py:725–736`, only the named values changed; hex32(i) = the
32-digit lowercase hex of ordinal i.
- R1-a observe soft guard: model, inline, B = 910, import `nodes:[], acknowledgments:[], blobs:[]`, observe. Inner
  910, completed observe header 1,090, raw 0 ⇒ inline (frozen = ruled); B = 909 ⇒ fallback. A plant selecting on the
  completed header ≤ B falls back at 910.
- R1-b paused soft guard: model, inline, B = 722, `cut(before.entropy, 1, role = store)` → `init`. Events 130,
  inner 722, complete inline stop 1,043, compact stop 872 ⇒ inline stop, stop 1 (frozen = ruled). B = 721 ⇒ the
  inner guard selects fallback and the 872-byte compact reply cannot fit ⇒ rc70 `observation_limit` (R2-b).
- R1-c hard V01: model, inline, B = 16,777,216, max windows, import 45,491 root symlinks
  `.fvapi-tmp-` + hex32(1..45,491) → `x`, observe. Inner + raw 16,777,198, completed header 16,777,505. Frozen:
  rc70 `runtime_io`, no reply. Ruled: descriptor + complete pages.
- R1-d attachment count: as R1-c's shape with targets `t` + hex32(i), 1,023 vs 1,024 symlinks (the two empty
  directories share one empty body): 1,024 distinct bodies ⇒ inline, 1,025 ⇒ paged (frozen = ruled); exact ids +
  order on the inline arm.
- R2-a aggregate-only refusal: model, epoch-paged, B = 2,097,152, import 65,536 acknowledgments
  `{ticket: hex32(i), generation: 1}`, observe. Frozen: start charge 3,934,400 ⇒ rc70. Ruled: descriptor 713 B at
  chunk 65,536, worst acknowledgment page 62,666 B, complete replay incl. an overlapping retry + the empty terminal
  page + ack = true release.
- R2-b real wrapper nonfit: pure, `observe{paged: true}`, all totals 0. B = 657: frozen emits a 710-byte completed
  descriptor; ruled rc70 `observation_limit`, no descriptor. Boundary 709 / 710 at chunk 65,536.
- R2-c real event / window / byte failures: the pinned configure → init with events = 1 | windows = 1 | bytes = 1:
  one configure frame then rc70 `observation_limit` (frozen = ruled); ample-cap twins capture + release.
- R3-a stuck transfer: model, epoch-paged, B = 65,536, import one regular file `.fvapi-tmp-` + hex32(1) of 65,536
  bytes (00 ff repeated). Frozen: descriptor at chunk 65,536, data position 2 ⇒ rc70. Ruled: one smaller chunk
  fixed before the descriptor, every page through total, same-position retry, release; exact reassembly at the
  chosen chunk.
- R3-b old size kept: the same file at B = 16,777,216 ⇒ chunk 65,536 (frozen = ruled); a 1-byte file at
  B = 65,536 ⇒ chunk 65,536.
- Close-drain: epoch-paged, a reached close cut: counter 1 ⇒ visible id 2 (next 3); counter 2^128 − 1 ⇒ rc70
  `diagnostic_id_overflow` before the second emission.
