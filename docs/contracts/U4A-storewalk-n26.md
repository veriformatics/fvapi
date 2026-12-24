# U4A store walk SW-N26 — bounded observation capture: unit contract (v3.1)

Status: v3.1 (v3 + the two verdicts on it). It replaces v1–v2.4 (their text: git, main 05807c0f). Retired with them by the user
ruling "Finish it, measure memory" (`.agent/spec.md` `Decisions` → Observation reply emission): the charge model (owners, phases, L(t) ≤ B, the T /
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
2. Inline selection (model backend, neither forced paged nor in the epoch-paged mode: those start a transfer; the pure backend has
   no model + answers its fixed value). Observe: the frozen soft guard (inner observation print + distinct raw bodies ≤ C, ≤ 1,024 bodies) and the
   completed header ≤ 16 MiB (R1-c, E-A57 §1), else a paged start. Stop: the soft guard, H ≤ 16 MiB, H + D ≤ 16 MiB, else a compact
   stop. The decision counts sizes alone: no print, no copy.
3. Paged start (E-A57 §§2–3 + E-A59): Fits(c) at chunk size c ∈ [1, 65,536] = (a) E + the printed descriptor ≤ B; (b) the
   descriptor's complete reply (its own wrapper) H ≤ C; (c) in every section the terminal page's H ≤ C, and from every item some
   nonempty complete-item page (≤ 1,024 items) has H ≤ C and H + D ≤ C. The transfer gets the largest c that fits; none ⇒ rc70
   `observation_limit`, no transfer, no id used. Diagnostic-release + abort replies need no clause: ≤ 133 B, below every terminal
   page (≥ 162 B). The transfer holds the frozen source (machine or ack log, accepted list), chunk size, the 15 totals + frontiers,
   the descriptor, the request (retry key); no item, part or image list.
4. Page (E-A24b): from `position` the longest complete-item prefix with ≤ 1,024 items, H ≤ C, H + D ≤ C; `next_position` iff more
   remain; position = total ⇒ the terminal page; the same request ⇒ the same reply; an id the run does not hold, a registered
   section the transfer lacks or a position past the frontier ⇒ typed `invalid`, nothing changed; an unregistered section name =
   transport misuse, rc 2. Every request that passes the transport checks is answered, none ends in a trap (B3).
5. Emission: every kind is written from the frozen source in blocks; its bytes = the frozen `writeFrame`'s for the frozen reply
   (keys in canonical order; each blob's digest streamed over its body, the body streamed again after the header: premise S). Pages
   + value replies: a write ≤ `blockBytes` = 256 B wherever every step is. An inline reply hands some values over whole (the counts
   table, an event, a binding, an image, an attachment's line): ≤ 255 B before the last of them, their sizes bounded by the schema,
   not by the reply. No separate serialization of the complete reply, no print buffer of a growing payload, no attachment copy exists
   beyond the bounded writer + hash blocks; a descriptor + a compact stop are built as values of bounded size.
6. Unchanged: section order + names, descriptor shape, ids (they only rise within a run, also where a close settles its queue
   before it pauses), frontier / retry / release / abort / `capture_ack` / close / continue /
   crash lifecycle, first real error + its classification. A held transfer pins its start's machine until its release (a close
   beside a pending operation can hold two machine versions: accepted; pinned bytes lie outside the fresh-allocation measurement).

## Proofs (premises: S = E-A58 streamed SHA-256, shape = E-A28 digest width, both theorem arguments; axioms propext, Classical.choice, Quot.sound)

| clause | theorem (`FvapiProof.Store`) | says |
|---|---|---|
| 1 | `N26Held.{heldFits_iff, heldRefuses_iff, observe_held, pausedFrame_held}` | the held check + its place in the order |
| 2 | `N26Size.encode_fits`, `N26Sites.{inlineObserve_eq, inlineStop_eq, observe_eq, pausedFrame_eq}`, `N26Reached.{observe_reached, pausedFrame_reached}` | the counted decision + the inline value = the frozen guard + encoder (observe: with R1-c's header cap), over every reached state |
| 3 | `N26Start.{fits_iff, choose_spec, start_ok, start_refused}` over `Fits` | success = the largest c that fits with the eager transfer's descriptor + its lazy form; `observation_limit` ⇒ no c fits |
| 4 | `N26Start.{start_ready, page_served}`, `N26Lazy` (`contractPage`, `lazyPage_eq`), `N26Assembly`, `N26Batch` | pages = the contract's count rule over the eager content at the chosen chunk; a request alone decides its answer (`Answer`): the contract's page + the raised frontier where the transfer holds the section + position asked for (`Asks`), else the typed `invalid` with the state unchanged |
| 5 | `N26Emit.{valueBytes_eq, pageBytes_eq}`, `N26Batch.sourceBatchPlan_held_bytes`, `N26Inline.{inlineBytes_eq, write_inline}`, `N26Dispatch.{planBytes, dispatchStreamed_denote, dispatchStreamed_bytes, dispatchStreamed_served}` | the plan's bytes, whatever the reply's kind, = the frozen frame's; the next state = `dispatch`'s; every `PageFrame` on a ready transfer is answered |
| all, reached states | `N26Transfers.{reached_ok, modelReached_ok, session_reached, session_bytes, session_served, session_root, session_modelRoot}` | both simulated backends (`Simulated` = .pure, .model): the shipped loop's states lie among the materializing dispatch's (`Session` also admits batches + counters the loop never takes); bytes with no premise on the held transfer; B3 for a `PageFrame` on a held sourced transfer, its readiness derived; the G4 root invariants |

Not proved: the page + value writers' IO loops (`planBytes`, `frameBytes` model them; `write_inline` binds the inline writer for a
sink that accepts every write) = tests (`n26-pages.py`, writer + batch probes, blind suite); clause 5's write sizes
(`N26WriterProbe`: pages, values, inline replies); the held limit's counter `eventBytes` = the retained array's printed size (kept
per append by `ModelIO.emit`; case S11); memory (next section).

## Memory (measured)

- Claim. On the registered compiled model-driver fixtures: P = the peak of the bytes requested from observed outer allocator calls
  inside one `DevRuntime.serve` + not yet freed, K = what of them is left at its return, V = the reported `VmStk` change across the
  send. Flat = max − min ≤ 65,536 B for each of the three separately, within each stated series, at its fixed counts. Wide body
  replies reach ≥ 14 MiB; the other series use their listed ranges. A descriptor, a compact stop + a terminal page vary mainly in
  digit widths: their series grow the capture behind them.
- Outside the claim: storage that existed before the request + that a transfer keeps alive; total process memory, stack use, other
  workloads; allocator slack, direct mappings + paths past the observer's named routes (`.claude/rules/observer.md` Route coverage).
- Count-dependent terms, bounded, not flat across counts: an inline reply's body index (≈ 620 B per distinct body, ≤ 1,024), a
  page's cached rows (≤ 1,024 items) ⇒ a series holds its attachment count; `observe-cap` + `page-cap` sit near the caps.
- Runner = `tests/store/model/n26-memory.py` (cells, axes + grade: its `SERIES` + docstring; `selftest` = planted cells through the
  verdict). 65,536 B = a chosen equivalence margin: < 10 B per added link on the full LINKS grid, < 0.5 % of the reply's growth on the
  wide body series. A cell counts when the reply is of its kind with a correct page cursor, the inventory the driver reports covers
  the supplied count, there is one region row with 0 ≤ K ≤ P ≤ allocated + no observer finding; a series counts when its attachment
  count is constant + the reply (for a near-constant one: the capture; in a plant's short arm: the supplied quantity, for files the
  raw body bytes) grows ≥ 4×. An invalid cell fails its run in every arm. The repeated cell passes the same cell rules, has the
  first one's attachment count + each of P, K, V within 65,536 B of it.
- Plants (`n26-memory-plants.sh`; each a driver build): the named series show the signal (P of the last cell − P of the first >
  65,536 B on valid cells), the others stay flat. MP1 the writer collects the whole reply before the first write (observe, stop,
  page); MP2 the start holds every section's rows (descriptor, compact stop); MP3 the terminal page reads its whole section.
- Resident form (`--resident`, Linux, no privilege) = a smoke test on the five wide series, no evidence for the claim: `VmHWM` after
  `clear_refs` − `VmRSS` before ≤ 4 MiB per cell. A free pool can hide a buffer from it; a miss there = insensitive on that host.
- Record: pilot runs (26 of the 51 cells first planned) were seen when the shapes + the margin were chosen; the registered run = a
  frozen rule over fresh sessions, one process per cell + one repeat of `observe-cap` 1000x15000: neither a blind sample nor an
  estimate. The runner prints the digests of the driver + scripts; a failed attempt stays on record, never rerun until green.

## Cases (driver, `tests/store/model/`; red first where the ruled outcome differs from the frozen one)

| pair | ruled outcome | case |
|---|---|---|
| R1-a soft guard, observe | B = 910 inline (inner 910, header 1,090), 909 paged | `n26-start.py` S1 |
| R1-b soft guard, stop | B = 722 inline stop, 721 rc70 | S2 |
| R1-c header cap | 45,491 links: inner + raw 16,777,198, header 16,777,505 ⇒ descriptor + complete pages | S3 (≈ 17 min: the fixture import is quadratic) |
| R1-d attachment count | 1,024 distinct bodies inline, 1,025 paged | S4 |
| R2-a aggregate-only refusal gone | 65,536 acknowledgments at B = 2 MiB ⇒ a descriptor (its reply's H = 713 B), chunk 65,536 | S5 |
| R2-b descriptor nonfit | pure, reply 710 B at chunk 65,536: B = 710 ⇒ 65,536, 709 ⇒ 9,999, 705 + 657 ⇒ rc70 | S6 |
| R3-a stuck transfer gone | a 64 KiB file at B = 65,536 ⇒ a smaller chunk, every page + retry | S7 |
| R3-b old size kept | 64 KiB at 16 MiB, 1 B at 64 KiB ⇒ 65,536 | S8 |
| R3-c sizes that fit form no range | 48 B file, B = 706: 1 no, 2 yes, 10 no, 99 yes, 100 no ⇒ 99 | S9 |
| the oracle over random sources × limits | an independent Python count (119 limits) | S10 |
| held events beside the descriptor | byte by byte | S11 |
| transfer ids only rise (E-A24b) | a close that first settles two queued batches, paused at `batch.staged` 1 or 2 or, the queue settled, at `close.quiescent` 1 ⇒ the next id; a page asked under the released one = an error | S12 |
| R4-a / R4-b held windows / events | rc70, controls capture + release | `n26-cases.py` T1–T6 |
| pages against the eager driver | P1, P2, P4: the same stdout bytes; P3: its page refusal (rc70) gone, the walk completes | `n26-pages.py` P1–P4 |
| R2-c, close-drain ids, lifecycle, reassembly | blind suite of record + the 1,025-batch witness (U4A close, campaign tier) | `TestsU4` |
