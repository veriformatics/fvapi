# U4A store walk SW-N26 — bounded observation capture: unit contract (v2)

Status: v2.3 = the v2.3 amendments at the end (Q1–Q6 in MAIN's text, with MAIN's marked design choices; consultant-78's text pass: V1 faithful, V2–V5 revised and applied) + v2.2 = the v2.2 amendments before them (consultant-77, binding over the text above where they differ) + v2.1 = v1 + consultant-74's verdict (`.scratch/u4/w3/n26/consultant-74.md`) + the user ruling "Observation
reply emission" (`Decisions`: stream every observation reply from the frozen source) + consultant-76's preliminary
leads (held-fit entry, one digest at a time, no sparse-then-exact hybrid, explicit id precedence). N26a (pure refinement of the
frozen soft inline guards) landed at lane dc0329a8 + c1639599 and stands. Consultant-77's v2 pass is incorporated in v2.2; the
charge-model review ledger remains separate (`.agent/review.md` row "SW-N26 unit contract + charge model").

Row = `docs/contracts/U4A-storewalk.md` `| SW-N26 |` (FROZEN). Tables = E-A24b, E-A25b, E-A57 (lane
`docs/contracts/U4-tables.md`). Steward = A64 (consultant-73: R-1 keep the frozen soft inline guards; R-2 + R-3 =
E-A57 §§2–3; "Owner vs wire": the owner bound covers each reply's wrapper + final emission). Tier: kernel (dev-model
diagnostic driver + proofs). Law: `.claude/rules/store.md` (frozen functions = oracles, twins beside them + refinement
theorems), `.claude/rules/suites.md`, `.claude/rules/tierb-reversal.md` (C2 approval rows name the equivalence
theorem).

Parts, each its own red-first lane chain, in order:
- N26a inline count-only decision (done).
- N26-H held-limit corrective (behavior change by ruling: E-A25b "All V15 limits stay real", A64 R-2 item 1): every
  capture (inline observe, inline + compact stop, paged start) checks the held events count ≤ eventLimit, the model's
  windowCount ≤ windowLimit and E ≤ B before it selects or advertises anything; a failure = rc70 `observation_limit`
  after the earlier typed guards. Order: on a path that may answer inline (ordinary observe, a reached cut) the held
  check precedes the inline selection; on a path that starts a transfer the id check (`diagnostic_id_overflow`) precedes
  the held check, as frozen (a forced or epoch-paged observe: id → held → start). A held excess that already exists
  (B = 1 with E = 2, a closed reconfigure below the retained E or windows) is refused without any new diagnostic
  ownership. Red arm = `.scratch/u4/w3/n26/windows-lead.py` (frozen driver 714bf6de: windows = 1 + an empty import
  (4 windows) + a forced observe returns a descriptor).
- N26s streamed emission (user ruling): a bounded-block canonical emitter for the six observation reply kinds.
- N26b paged start + pages from the frozen source.
- R1-c corrective (the hard V01 header cap on the inline observe reply), after N26b's start.
- N26c the owner, phase + lifetime theorems over the result.

Frozen oracles: `ModelObserve.encode`, `ModelOps.inlineStopFrozen` + `pausedFrameWith inlineStopFrozen`, the pre-N26
`DevRuntime.observe` (= `observeWith (encode ∘ project)`), `DevRuntime.startObservation`, `ModelCapture.sections` +
`materialized`, `DevTransfer.{dataSection, fileItems, fitPage, pageValue, pageAttachments, pageCost}`,
`DevProtocol.{completeHeader, writeFrame}`. Export transfers (X3/X4) keep their eager path, owner and limits.

## Charge model (Part C)

Units = logical bytes: a JSON value counts its canonical printed size; a byte buffer its length; a borrowed reference
into the frozen source 0; distinct serialized byte arrays their exact lengths, even where native storage shares them.
Native object, allocator and FFI overhead = a measured residual (rule 4), never a logical term. B =
`observation_limits.bytes` (`machine.byteLimit`; pure backend `config.observationBytes`); C = min(B, 16 MiB). A frame F
= (completed header, attachments): H(F) = printed size of `completeHeader header attachments`, D(F) = Σ attachment
lengths (V01 length + count lines excluded: E-A24b Paging).

Owners (each: what it holds, its charge, the event that reserves it, the event that releases it; error and abort paths
release like success):

| owner | holds | charge | reserved | released |
|---|---|---|---|---|
| epoch | `machine.events` | E = `machine.eventBytes` (pure 0; fresh model 2) | E-A37's event subsystem at `ModelIO.emit` (the event's own construction precedes its append = that subsystem's charge) | `capture_ack` |
| source | the frozen machine (keyed tables, ack `Hist`) or the pure ack log; the paused operation's accepted list | 0 incremental only while shared with the state's current owner through the transfer's last use (rule 3); a Fresh(config) machine (a model observe on a model-less state, `DevRuntime.lean:677–678`) = its own charge | the capture's start | the transfer's release |
| transfer | id, kind, chunk, the 15 (name, total, frontier) triples, the descriptor (`start`), the retry key | T = descriptor print size + 15 × the totals' + frontiers' widths + the retry key (0 when it is the state's pending request object, else its print size) | at start, before the transfer is stored | diagnostic-release; continue / crash at the matching stop; close; `capture_ack`; replacement by a later start |
| setup | the count pass: candidate counters, per-file running widths, the cursor stack | its scratch, a fixed bound × candidates (M ≤ 92) | before the pass | the pass's end |
| page work | the window's cursor + one item value at a time + one SHA-256 state and one digest at a time (each blobs entry hashes its part as it is emitted; the bytes are streamed again after the header) | the largest item value + one hash state + one digest + one id | before the window | the request's end |
| stream | the emitter's state: a block buffer of at most K_s bytes + the JSON nesting stack | K_s + depth × a fixed frame | before the first byte | `writeFrame`'s end |
| retry compare | the identical-request test (`print header == print transfer.request`, `DevRuntime.lean:955–956`) | replaced by a structural equality over the decoded values (no print); if kept, both printed sizes | before the compare | its end |
| close-drain first frame | the first private paused frame's state while `closeStore` builds the second | its transfer + reply, until the second's reservation, or 0 with a proof that the first format is skipped and the emitted outcome, ids and error order are unchanged | the first format | the second's reservation |

Rules:
1. Reserve before allocate. Each accepted plan has the exact (H, D, attachment count) of the canonical frame it emits;
   the soft selector charges (A64 R-1) are separate. A rejected plan may stop on a certified lower bound over the limit.
   Counts use borrowed inputs, scalar widths and the pre-reserved scratch of the setup / page-work owners; no
   provisional frame, output array, payload copy, SHA digest of a body or full print exists before the decision.
2. Two simultaneous predicates: (a) owner — at every reached phase t of a capture (start, count, window, digest pass,
   emission, write, release), L(t) = the sum of the owners alive at t ≤ B, actual sharing counted once and distinct
   copies separately; a borrowed or streamed source byte is not a copy; (b) wire — each emitted frame meets its kind's
   comparator: inline observe = the frozen soft guard (inner + raw ≤ C, ≤ 1,024 attachments) + H ≤ 16 MiB (R1-c);
   inline stop = the soft guard + H ≤ 16 MiB ∧ H + D ≤ 16 MiB (frozen); descriptor + compact stop: H ≤ C; page: the
   longest complete-item prefix with ≤ 1,024 items + attachments, H ≤ C, H + D ≤ C; terminal page: H ≤ C. A wire-max
   prefix is never shortened to meet (a): streaming makes (a) independent of the frame's length.
3. Source: zero incremental backing only for proven sharing with the current source owner through final use. Fresh(config),
   the state's model, the pure ack log and the paused accepted list are handled separately. A request that changes the
   machine, the ack log or the paused operation while a transfer is live is refused (busy `diagnostic_active`) or
   releases the transfer before its change (the dispatch census = consultant-74 Q2); no old version survives a change.
4. Logical ≠ native: the native factor + allocator residuals = evidence at the combined checkpoint against thresholds
   frozen before the run; never a consequence of these theorems.

Theorems owed (N26c), over the shipped functions:
- C-phase: from a held-fit entry (L(entry) = E + the source's own charge ≤ B, events ≤ eventLimit, windows ≤ windowLimit,
  checked by N26-H before any diagnostic allocation), on every reached capture transition (planner, cursor, digest pass,
  emitter, write, release) each acquisition follows a sufficient reservation and L(t) ≤ B; no old version, frame or copy
  escapes its owner. A held excess on entry = N26-H's refusal, outside this theorem (no new ownership is acquired).
- C-ret: every reached state with a live observation transfer has E + T + (the source's own charge) ≤ B.
- C-frame: each emitted observation reply meets its wire comparator (rule 2(b)).
- C-exact: each count = its emitted frame's (H, D, count); the streamed bytes = the canonical print of the frozen reply.
- C-src: rule 3 as an invariant of the dispatch.
- C-close: both close-drain render modes and both invocations: the first frame's owner ends before the second's
  reservation (or is charged beside it), ids + error order unchanged (counter 1 ⇒ visible id 2, next 3; counter 2^128 − 1
  ⇒ `diagnostic_id_overflow` before the second emission).
- B3 (qualified): no allowed request on an advertised transfer is doomed by the proved diagnostic capacity, given its
  validated source, ordinary I/O/FFI success and an unchanged valid state; independent typed, source, setup and capacity
  failures keep their first-error order (E-A24b keeps fault outcomes).

## N26a — inline, pure refinement (done)

A1–A8 as landed (lane dc0329a8 + c1639599; `.agent/review.md` row "SW-N26a statement faithfulness"). The parity
theorems stay about the frozen soft guards; N26s changes how the selected frame is written, not which frame.

## N26s — streamed emission (user ruling)

- Emitter = a pure generator over the frozen source + the frame plan: `next : State → Option (ByteArray × State)`, each
  block ≤ K_s bytes, its state = a cursor (rows visited) + the JSON nesting stack + the digest list; the IO writer drains
  it (`H` line from the count, header blocks, count line, per attachment its id/length line + its bytes streamed from the
  source slice in ≤ K_s blocks). The drain loop = trusted thin IO (as `writeFrame`).
- Canonical order: object members in sorted key order (the fixed schemas' key orders are static); the outer `blobs`
  (and the inline observation's inner `attachments`) precede the rest ⇒ each metadata entry hashes its attachment's
  source bytes as it is emitted (one SHA-256 state + one digest at a time; the inner `attachments` list hashes them
  again), and the attachment bytes are streamed a second time after the header (premise S below).
- Proofs: (i) `emit` = the bytes of `print (completeHeader frozenHeader frozenAttachments)` for each reply kind, over
  every machine with `RuntimeInv` (the frozen value = the N26a / N26b oracles); (ii) attachment bytes = the frozen
  attachments' bytes in order; (iii) H = the printed size (N26a's counts: `completed_size`, `stop_pageCost`); (iv) each
  block ≤ K_s and the state ≤ the stream owner's charge.
- Premise S (steward erratum owed, consultant-74 R text): for every admitted byte sequence and each legal decomposition
  into bounded chunks in order, the pinned SHA-256 update/finish folded over the chunks = the pinned one-shot hash;
  visible as a theorem argument (U3 FFI contract + differential controls + the blind reassembly), never an axiom.

## R1-c corrective (E-A57 §1)

Frozen: inner + raw ≤ 16 MiB selects inline, the completed observe header > 16 MiB, `writeFrame` throws
`response_header_limit` ⇒ rc70 `runtime_io`, no reply. Ruled: the completed observe header is counted before the
emission; over 16 MiB ⇒ the paged observe alternative. Lands after N26b's start (the positive arm needs a start without
the eager aggregate charge). Proof shape: a corrected top-level branch theorem beside the pinned soft-seam oracle (the
N26a parity theorems stay about the frozen soft guard; the corrected dispatch ≠ the pre-correction one on R1-c).

## N26b — paged start + pages from the frozen source

Content oracle (proof-only for observation transfers): `ModelCapture.sections (source.map project) acks accepted c`
= the 15 eager sections at chunk size c; restated as pure per-section lists (b1). Export keeps
`DevTransfer.exportSections` + `fitPage` unchanged.

Representation: an observation transfer holds no item, part or image list: the frozen source (rule 3), the chosen
`chunkBytes`, the 15 totals + frontiers, the descriptor, the retry key. Section order + names, the descriptor shape, ids
and the page grammar = E-A24b / E-A25b unchanged.

Start (`startObservation`), in order:
1. The id check (`diagnostic_id_overflow` first, unchanged).
2. The held limits (N26-H).
3. One count pass over the source: every section's total (empty versions, ack + accepted, one part per zero-length file
   included), every non-data section's largest singleton page cost and terminal page cost, per chunk candidate the data
   total and its exact largest singleton data page cost (per file: the last part + the penultimate). Work O(R + D +
   M·F): R = rows, version positions + escaped metadata bytes visited, D = byte-list cells traversed for lengths, F =
   file occurrences, M = candidates tested; scratch O(M + cursor depth). Chronological `Hist` reads = counted two-pass
   or reseek, never an uncharged reverse.
4. Chunk: Feasible(c) = representable totals + ids ∧ the descriptor reply (its actual wrapper: observe start, compact
   stop) H ≤ C ∧ every section's largest singleton page and terminal page ≤ C ∧ the owner predicate at the start (E + T(c)
   + setup ≤ B; page work + stream + T ≤ B − E at every later page step). 65,536 when Feasible; else the first Feasible of
   the sparse candidates in descending order: (C − 467, C − 381] ∩ [1, 65,535], C − 467, 9,999, 999, 99, 9
   (467 = consultant-74 / A64's strict bound on a singleton data page's overhead), used only once a domination theorem
   is proved: every Feasible c is ≤ some Feasible candidate (consultant-74 Q5's decimal-band argument, here with the
   owner predicate's page-step term independent of c under streaming); then the first Feasible candidate = the largest
   Feasible c. Until that theorem holds, the search is the exact descending scan of [1, 65,535] (no sparse shortcut:
   a sparse success could skip a larger Feasible c). No c Feasible ⇒ rc70 `observation_limit` (after the earlier guards:
   id exhaustion and the held limits keep their own outcome).
5. The transfer is stored with frontiers 0; the reply = the descriptor (streamed, N26s).

Page (`diagnosticPage`, observation): the window = up to 1,024 items from `position`, produced from the source (rows
skipped by count from the section start or the transfer's stored cursor; reseek work counted); count = the largest
k ≤ window with ≤ 1,024 attachments, H(k) ≤ C ∧ H(k) + D(k) ≤ C on exact counted sizes; H(k) is nondecreasing in k for
the admitted observation schemas (consultant-74 Q7: every item ≥ 33 B except a `file_windows` item without `stable` ≥
23 B, the dropped `next_position` ≤ 22 B) — proved, else every k is tested; the terminal page (position = total) is
sized exactly; the frame is streamed (N26s): attachments = the k parts' bytes streamed from the source lists; a file
descriptor's sha256 = the streaming digest (premise S).

Predicates:
- B1 content: every section range's items, parts, ids + hashes = the oracle's slice at the chosen chunk (digests under
  premise S).
- B2 page: count = the longest complete-item prefix under the wire comparator; `next_position` iff more remain;
  position = total ⇒ the exact empty page; the same request ⇒ the same reply.
- B3 start soundness (qualified, see N26c).
- B4 chunk: Feasible(65,536) ⇒ 65,536; else the largest Feasible c; rc70 ⇒ no c ∈ [1, 65,536] is Feasible (after the
  earlier guards).
- B5 unchanged: export transfers, frontier / retry / release / abort / `capture_ack` / close / continue / crash
  lifecycle, ids, the first real error and its classification.
- B6 behavior: blind suite of record green; the pairs below as driver cases (`tests/store/model/n26-cases.py`), each
  red first where the ruled outcome differs from the frozen one.

## N26c

C-phase, C-ret, C-frame, C-exact, C-src, C-close + B3 over the N26a + N26s + N26b functions.

## Red/positive pairs (A64 + consultant-74 Q9; source predictions until run — a run that differs corrects the row with
its evidence)

Base = the pinned `configure()` of TestsU4 `oracle.py:725–736`, only the named values changed; hex32(i) = the 32-digit
lowercase hex of ordinal i. Every positive arm needs an independently established owner fit (L ≤ B); caps on real
peaks = the derived peak ±1, fixed before grading, never regauged after a red.
- R1-a observe soft guard: model, inline, B = 910, import `nodes:[], acknowledgments:[], blobs:[]`, observe. Inner 910,
  completed observe header 1,090, raw 0 ⇒ inline, streamed (frozen branch; the frozen writer held a 1,090-byte print);
  B = 909 ⇒ fallback. A plant selecting on the completed header ≤ B falls back at 910.
- R1-b paused soft guard: model, inline, B = 722, `cut(before.entropy, 1, role = store)` → `init`. Events 130, inner 722,
  complete inline stop 1,043, compact 872 ⇒ inline stop, stop 1 (frozen = ruled); B = 721 ⇒ rc70 `observation_limit`.
- R1-c hard V01: model, inline, B = 16,777,216, max windows, import 45,491 root symlinks `.fvapi-tmp-` + hex32(1..45,491)
  → `x`, observe. Inner + raw 16,777,198, completed header 16,777,505. Frozen: rc70 `runtime_io`, no reply. Ruled:
  descriptor + complete pages. Red on the N26b-only driver, then the positive.
- R1-d attachment count: as R1-c's shape with targets `t` + hex32(i), 1,023 vs 1,024 symlinks: 1,024 distinct bodies ⇒
  inline, 1,025 ⇒ paged (frozen = ruled); exact ids + order on the inline arm.
- R2-a aggregate-only refusal: model, epoch-paged, B = 2,097,152, import 65,536 acknowledgments
  `{ticket: hex32(i), generation: 1}`, observe. Frozen: start charge 3,934,400 ⇒ rc70. Ruled: descriptor 713 B at chunk
  65,536, worst acknowledgment page 62,666 B, complete replay incl. a non-page-aligned overlapping retry + the empty
  terminal page + ack = true release.
- R2-b real wrapper nonfit: pure, `observe{paged: true}`, all totals 0. B = 657: frozen emits a 710-byte completed
  descriptor; ruled rc70 `observation_limit` at every c, no descriptor.
- R2-c real event / window / byte failures: the pinned configure → init with events = 1 | windows = 1 | bytes = 1: one
  configure frame then rc70 `observation_limit` (frozen = ruled; at `ModelIO.emit`); ample-cap twins capture + release.
- R3-a stuck transfer: model, epoch-paged, B = 65,536, import one regular file `.fvapi-tmp-` + hex32(1) of 65,536 bytes
  (00 ff repeated). Frozen: descriptor at chunk 65,536, data position 2 ⇒ rc70. Ruled: one smaller Feasible chunk fixed
  before the descriptor, every page through total, same-position retry, release; exact reassembly at the chosen chunk.
- R3-b old size kept: the same file at B = 16,777,216 ⇒ chunk 65,536; a 1-byte file at B = 65,536 ⇒ chunk 65,536.
- R3-c non-monotone Feasible (consultant-74 Q5): two 48-byte + four empty file occurrences, B = 706, forced observe: c = 1
  fails, 2 fits, 10 fails, 99 fits on the wire predicate ⇒ the chosen chunk = the largest Feasible c (a search that
  assumed monotonicity picks wrong).
- R4-a held windows (N26-H): configure windows = 1 → import `nodes:[], acknowledgments:[], blobs:[]` (4 windows) →
  observe{paged: true} | observe (inline): frozen = a descriptor | an inline value; ruled rc70 `observation_limit`;
  positive windows = 4 ⇒ capture + release. R4-b the same with a lowered closed reconfigure (events) over a held epoch.
- Close-drain: epoch-paged, a reached close cut: counter 1 ⇒ visible id 2 (next 3); counter 2^128 − 1 ⇒ rc70
  `diagnostic_id_overflow` before the second emission (a typed seam seeds the counter; the wire cannot).
- Controls (consultant-74 Q9 + Q10): forecast-only cut = zero format calls; an inline twin; no id consumption on a
  refused start; a competing first-real-error.

## v2.2 amendments (consultant-77, `.scratch/u4/w3/n26/consultant-76.md`; binding over the text above)

- Canonical key order (N26s): members are emitted in sorted key order per reply kind — page + inline observe
  reply: `blobs`, `decision`, `op`, `result`; inline + compact stopped reply: `acknowledged` |
  `acknowledged_count`, `blobs`, `decision`, `observation`, `op`, `stopped`. Each `blobs` / inner
  `attachments` entry hashes its attachment's source bytes as it is emitted: one SHA-256 state + one digest at a
  time, no digest list; the attachment bytes are streamed again after the header (premise S = E-A58, lane
  a571580c). Borrowed event values print in their stored member order (`Json.print`); byte parity never assumes a
  canonical event shape.
- Rule 2(a) phases include the writer's whole V01 drain (length line, header blocks, count line, each attachment's
  line + streamed bytes) and every guard refusal and failed write. Budgets at the soft boundaries: R1-b leaves 592 B
  and R1-a 908 B for all co-held diagnostic work (emitter state, block buffer, item value, hash state, digest,
  cursor); the proof bounds that sum, not only each block.
- Owner ledger additions: the inline sizer's distinct-body set (≤ 1,025 borrowed byte-list references + its nodes);
  hash temporaries; the old + new frontier arrays during a page's frontier update; the frozen source and any old
  pin through their actual last use; a Fresh(config) machine reserved before it is built. The pure non-paged
  observe keeps its fixed empty inline branch (`DevRuntime.lean:670–675`).
- Feasible(c) includes the required control replies (release, capture_ack) and every legal frontier with its
  owners. The exact search may test up to 65,535 candidates: its work is priced per candidate (repeat scans,
  reseeks, owner tests), separately from the states held at once. rc70 ⇒ no c Feasible only on the no-choice path.
- R3-c is a wire-only selector seam (retained E + bare descriptor + retry key + 15 totals/frontiers ≥ 725 B > 706 B
  at every c): never a driver positive; its driver arm is a genuine no-choice negative.
- C-phase also covers guard refusals, failed writes and the old live transfer at a second-format or retry entry.
- N26-H: already decided by the tables (E-A25b, A64 R-2; no table or blind change); its own outer theorem beside the
  pinned soft-seam oracle; route-dependent order as stated in Parts.
- Register: `N22Unique.RuntimeInv` gives singleton tables + file ids alone; owner and schema bounds come from
  derived reached-source facts, never from it.

## v2.3 amendments (consultant-78, `.scratch/u4/w3/n26/consultant-78.md`, in MAIN's text + its text pass `.scratch/u4/w3/n26/consultant-78-v23.md`; binding over the text above)

- Page work (replaces its owner row; Q1 + Q2): it holds the current source cursor(s), count / plan scalars, any retained
  row descriptors + read temporaries, and at emission one constructed item / fragment with its hash + id temporaries.
  At phase t: P(t) = cursorCount(t) + rows(t) + extraRead(t) + currentItem(t) + hashId(t), each distinct live object
  once. rows(t) = every live new row descriptor (constructor + owned scalar / byte fields) + every new containing slot /
  spine; only references into already owned frozen backing are 0, a bare borrow's slot is not. extraRead = the
  simultaneously live traversal, append, slice, reversal, conversion / refill storage + handoffs; scalar totals are
  threaded, never a retained width list. Widths bind to a named layout (packed fixed-width scalar fields, or the
  transfer's decimal-width convention). Reserve before reading / allocating; release at last use (failed count / refill,
  abort, partial write included); a cache retained across passes lives through its last consumer. The total with the
  live epoch / source, transfer / frontier, stream / writer owners ≤ B at each phase (not the sum of separate maxima).
- Readers (Q2 + Q5; consultant-78 V2): every section and legal retry must have a bounded, reserved read schedule.
  Bound the new rows retained for the requested candidate / batch slice plus its charged cursor and read temporaries;
  count actual visits, including visits outside that slice. An overlapping bucket's whole history is not free merely
  because the output slice is small: remove its materialization or reserve its actual co-held peak and prove every
  required fit. MAIN's c2b design for directory_pending_bindings and data = a walk of the shared newest-first history
  with remaining counts, retaining only the chronological intersections and keeping absolute version / file / part
  ordinals and empty versions; file_windows reads the cached pending count. A Std-specific resumable cursor is
  optional.
- Rows + batching (Q3 + Q4; consultant-78 V3): w = min(1,024, total − position) candidate rows; k = the wire-longest
  accepted prefix. One fused row / part read plus fixed passes over the retained rows satisfies the work clause when all
  actual visits are counted with multiplicity. Retain w rows only on a proved fit at every reached phase, legal frontier
  and writer handoff; otherwise use a smaller certified schedule for the same k. Before each refill prove its complete
  peak fits, selection and read scratch included. A fixed b proved to fit wherever used, or a deterministic b chosen
  from the residual headroom, suffices; b need not be maximal. Price the actual narrow schedule: sum each refill's
  skipped and reached keys, versions, file offsets / bytes and per-pass work at its absolute position (e.g. with no
  reuse, one full candidate count plus three accepted-row data passes at a constant b = ⌈w/b⌉ + 3·⌈k/b⌉ reads; extra
  passes charged when used). The schedule joins w2's Feasible(c).
- files (Q6 + MAIN's c2a parity extension; consultant-78 V4): on an admitted whole file of exact byte length
  n ≤ maxNumber, Row.width uses `ObserveRows.fileWidth` (the fixed 32-hex id + 64-zero digest template = 126 +
  the decimal digits of n, under E-A28): it neither hashes nor copies the body. A selected files item is emitted by
  streaming bounded chunks of the whole borrowed file in order (E-A58 S). For n > maxNumber, c2a (lane a823cb45) uses
  the frozen one-shot item both for its width and for its emission: this off-domain extension gives model byte parity
  with no separate whole-file-length premise; it promises neither digest-free sizing, bounded ownership nor successful
  native emission on that branch. N26c must derive the bound for every reached live / stable / pending occurrence or
  validate it at admission before any width or emission call can take the fallback (candidates inspected on a refusal
  or retry included), first-error order kept. The part-length bound alone does not suffice.
- Chunk dependence (consultant-78 V5; binding over Chunk step 4's "independent of c under streaming"): the page-work
  charge may depend on c through the actual rows, fields and schedule. A sufficient owner envelope can prove fit; its
  failure alone cannot justify rc70, shortening the wire-longest prefix or reducing a fitting chunk. The exact
  descending search stays unless domination is proved for the full implemented Feasible(c).
