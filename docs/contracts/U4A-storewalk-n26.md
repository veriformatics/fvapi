# U4A store walk SW-N26 — bounded observation capture: unit contract (v3)

Status: v3 replaces v1–v2.4 (their text: git, main 05807c0f). Retired with them by the user ruling "Finish it, measure
memory" (`.agent/spec.md` `Decisions` → Observation reply emission): the charge model (owners, phases, L(t) ≤ B, the T /
L8 / S_page tariffs), the limit theorems (C-phase, C-ret, the charge halves of C-src + C-close), the page-schedule
certificates, the ack-seam registration. Binding = behavior + bytes proved, memory measured (below).

Row = `docs/contracts/U4A-storewalk.md` `| SW-N26 |` (its owner / reservation / lifetime proof duties = replaced by the same
ruling). Tables = E-A24b, E-A25b, E-A57, E-A58, E-A59 (lane `docs/contracts/U4-tables.md`). Tier: kernel (dev-model diagnostic
driver + proofs). Law: `.claude/rules/store.md`, `suites.md`, `tierb-reversal.md`.

Terms: B = `observation_limits.bytes` (model `machine.byteLimit`, pure `config.observationBytes`); C = min(B, 16 MiB); a frame =
(completed header, attachments), H = the printed size of `DevProtocol.completeHeader`, D = Σ attachment lengths (V01's length +
count lines excluded); E = `machine.eventBytes`, the retained events' printed bytes (pure 0).

Six reply kinds: inline observe, inline stop, descriptor (a paged start's `observation_start`), compact stop (a stopped reply
around a descriptor), page, terminal page (position = total, no item).

Frozen oracles (proof side): `ModelObserve.encode`, `ModelOps.inlineStopFrozen` + `pausedFrameWith inlineStopFrozen`,
`ModelCapture.sections`, `DevTransfer.{dataSection, fileItems, fitPage, pageValue, pageAttachments, pageCost}`,
`DevProtocol.{completeHeader, writeFrame}`. Export transfers (X3 / X4) keep their eager path.

## Behavior

1. Held limits (N26-H, E-A25b "All V15 limits stay real"): every capture checks event count ≤ `eventLimit`, window count ≤
   `windowLimit`, E ≤ B before it selects or advertises anything; a failure = rc70 `observation_limit` after the earlier typed
   guards. A path that starts a transfer checks the id first (`diagnostic_id_overflow`); a path that may answer inline checks
   the held limits first.
2. Inline selection. Observe: the frozen soft guard (inner observation print + distinct raw bodies ≤ C, ≤ 1,024 bodies) and the
   completed header ≤ 16 MiB (R1-c, E-A57 §1), else a paged start. Stop: the soft guard, H ≤ 16 MiB, H + D ≤ 16 MiB, else a compact
   stop. The decision counts sizes alone: no print, no copy.
3. Paged start (E-A57 §§2–3 + E-A59): Fits(c) at chunk size c ∈ [1, 65,536] = (a) E + the printed descriptor ≤ B; (b) the
   descriptor's complete reply (its own wrapper) H ≤ C; (c) in every section the terminal page's H ≤ C, and from every item some
   nonempty complete-item page (≤ 1,024 items) has H ≤ C and H + D ≤ C. The transfer gets the largest c that fits; none ⇒ rc70
   `observation_limit`, no transfer, no id used. Diagnostic-release + abort replies need no clause: ≤ 133 B, below every terminal
   page (≥ 162 B). The transfer holds the frozen source (machine or ack log, accepted list), chunk size, the 15 totals + frontiers,
   the descriptor, the request (retry key); no item, part or image list.
4. Page (E-A24b): from `position` the longest complete-item prefix with ≤ 1,024 items, H ≤ C, H + D ≤ C; `next_position` iff more
   remain; position = total ⇒ the terminal page; the same request ⇒ the same reply; an unknown id or section or a position past
   the frontier ⇒ typed `invalid`. No legal request on an advertised transfer ends in a trap (B3).
5. Emission: every kind is written from the frozen source in blocks ≤ `blockBytes` = 256 B; its bytes = the frozen `writeFrame`'s
   for the frozen reply (keys in canonical order; each blob's digest streamed over its body, the body streamed again after the
   header: premise S). No complete reply, print buffer or attachment copy exists.
6. Unchanged: section order + names, descriptor shape, ids, frontier / retry / release / abort / `capture_ack` / close / continue /
   crash lifecycle, first real error + its classification. A held transfer pins its start's machine until its release (a close
   beside a pending operation can hold two machine versions: accepted, memory = measured).

## Proofs (premises: S = E-A58 streamed SHA-256, shape = E-A28 digest width, both theorem arguments; axioms propext, Classical.choice, Quot.sound)

| clause | theorem (`FvapiProof.Store`) | says |
|---|---|---|
| 1 | `N26Held.{heldFits_iff, heldRefuses_iff, observe_held, pausedFrame_held}` | the held check + its place in the order |
| 2 | `N26Size.encode_fits`, `N26Sites.{inlineObserve_eq, inlineStop_eq, observe_eq, pausedFrame_eq}`, `N26Reached.{observe_reached, pausedFrame_reached}` | the counted decision + the inline value = the frozen guard + encoder (observe: with R1-c's header cap), over every reached state |
| 3 | `N26Start.{fits_iff, choose_spec, start_ok, start_refused}` over `Fits` | success = the largest c that fits with the eager transfer's descriptor + its lazy form; `observation_limit` ⇒ no c fits |
| 4 | `N26Start.{start_ready, page_served}`, `N26Lazy` (`contractPage`, `lazyPage_eq`), `N26Assembly`, `N26Batch` | pages = the contract's count rule over the eager content at the chosen chunk; every legal request is served |
| 5 | `N26Emit`, `N26Batch.batchBytes`, `N26Inline.{inlineBytes_eq, write_inline}`, `N26Dispatch.{dispatchStreamed_denote, dispatchStreamed_bytes}` | the streamed plan's bytes = the frozen frame's, the next state = `dispatch`'s |
| all, reached states | `N26Transfers.{reached_ok, modelReached_ok, session_reached, session_bytes, session_served, session_root, session_modelRoot}` | both simulated backends (`Simulated` = .pure, .model): the shipped loop's states = the materializing dispatch's; bytes + B3 with no premise on the held transfer; the G4 root invariants |

Not proved: the page + value writers' IO loops (`batchBytes`, `frameBytes` model them; `write_inline` binds the inline writer for a
sink that accepts every write) = tests (`n26-pages.py`, writer + batch probes, blind suite); the block bound given steps ≤ 256 B
(`N26WriterProbe`); memory (next section).

## Memory (measured)

- Quantity, per request: P = the peak of the bytes requested from the driver's allocators since `DevRuntime.serve` was entered and
  not yet freed (region `serve` of `tests/store/model/fresh-observe.py`, `.claude/rules/observer.md`; frees of older objects earn no
  credit), K = what of them is left at its return, V = the main stack's growth (`VmStk`).
- Claim: for each kind P, K + V stay flat while the reply grows to ≈ 16 MiB; for the three kinds whose reply has a constant size
  (descriptor, compact stop, terminal page), while the capture behind it grows.
- Bounded term, named: one index entry + digest per attachment (≈ 620 B; an inline reply and a page carry ≤ 1,024) ⇒ a files series
  fixes the attachment count and grows the bodies; a second series holds it near the cap.
- Runner = `tests/store/model/n26-memory.py` (cells + grade in its `SERIES` table + docstring). Grade per series: P, K and V each
  grow by ≤ 65,536 B from the first cell to the last and between neighbours (< 8 B per row over every rows series, < 0.5 % of a
  bodies series' growth), the reply or capture grows ≥ 4×, one `serve` entry, no observer finding. The threshold is derived from
  those densities, fixed before the registered run, never refit.
- Plants (each a driver build; its named series must fail the grade, the others stay green): MP1 the writer collects the whole reply
  before the first write (observe, stop, page); MP2 the start holds every section's rows (descriptor, compact stop); MP3 the
  terminal page reads its whole section (terminal page).
- Host: the exact form needs `bpftrace` (vflab, sudo). Gate form (both hosts, no privilege): the same requests, resident growth =
  `VmHWM` after `clear_refs` − `VmRSS` before ≤ 4 MiB where the reply grows by ≈ 15 MiB.
- Coverage limits: the registered sizes alone; requested bytes, not allocator slack; the observer's named route residual
  (`.claude/rules/observer.md` Route coverage).

## Cases (driver, `tests/store/model/`; red first where the ruled outcome differs from the frozen one)

| pair | ruled outcome | case |
|---|---|---|
| R1-a soft guard, observe | B = 910 inline (inner 910, header 1,090), 909 paged | `n26-start.py` S1 |
| R1-b soft guard, stop | B = 722 inline stop, 721 rc70 | S2 |
| R1-c header cap | 45,491 links: inner + raw 16,777,198, header 16,777,505 ⇒ descriptor + complete pages | S3 (≈ 17 min: the fixture import is quadratic) |
| R1-d attachment count | 1,024 distinct bodies inline, 1,025 paged | S4 |
| R2-a aggregate-only refusal gone | 65,536 acknowledgments at B = 2 MiB ⇒ descriptor 713 B, chunk 65,536 | S5 |
| R2-b descriptor nonfit | pure, reply 710 B: B = 710 starts, 709 + 657 rc70 | S6 |
| R3-a stuck transfer gone | a 64 KiB file at B = 65,536 ⇒ a smaller chunk, every page + retry | S7 |
| R3-b old size kept | 64 KiB at 16 MiB, 1 B at 64 KiB ⇒ 65,536 | S8 |
| R3-c sizes that fit form no range | 48 B file, B = 706: 1 no, 2 yes, 10 no, 99 yes, 100 no ⇒ 99 | S9 |
| the oracle over random sources × limits | an independent Python count (119 limits) | S10 |
| held events beside the descriptor | byte by byte | S11 |
| R4-a / R4-b held windows / events | rc70, controls capture + release | `n26-cases.py` T1–T6 |
| pages = the eager driver's | stdout bytes, 4 caps | `n26-pages.py` P1–P4 |
| R2-c, close-drain ids, lifecycle, reassembly | blind suite of record + the 1,025-batch witness (U4A close, campaign tier) | `TestsU4` |
