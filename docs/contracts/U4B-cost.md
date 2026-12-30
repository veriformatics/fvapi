# U4B cost close: what an operation of the packed store may cost (agent-read contract; v1)

Unit after the landing of U4B B1–B4 + B6, on `wt/u4b`. Duties: `docs/contracts/U4A-close.md` § 3.6, § 4, § 5; `docs/contracts/U4B-native.md` line "Startup's superlinear walks … = cost
close" + the memory bar of § 3 B4. Tier: kernel (writer, opening, readers). Judged: consultant-93 (§§ 0–3, 5), scientist-36 (§§ 1, 4), both on v0 (`.scratch/u4/cost/`); what v1 leaves of
their texts, with the reason: end of § 4.

## 0 Kept as it is

- Reference = 9255c507 (hash parameter included; reversal base + measurements taken there). At equal input, clock, entropy, kernel answers, schedule + limits: the same typed outcomes + first errors, entropy consumed, ordered
  reads + demands, publication program, file names + bytes, V15 events, cleanup, adoption. No format change (one file an object, chunks of 512–1,024 items) but C9. `FvapiSpec/**` gains + loses nothing. But for: the
  boundaries that § 3 names; one repair that came with U4B's engine (9e4be834, S16: each draw of random bytes has its own 64 retries, the reference counted them on from the draw before); what B5 brought to the same branch (`U4B-native.md` § 4).
- A fast function = an unconditional equality, or an equality on a named domain + the theorem that every call of the engine + of the pure + model driver lies in it. The native test driver (`fvapi dev store run --backend native`) runs the same
  functions; that its sessions stay in the domains is tested (both blind suites), not proved: no service runs it. Only an unconditional equality may be an `@[csimp]` theorem. A changed representation = its observation relation, kept
  by every consumer. A live set is compared by what it answers (`LiveExact`), never by its tree.
- The shipped library holds the fast text alone; the text it replaces moves to the proof library as the reference the older proofs keep speaking about, unless a native control runs it (C6).
- § 3 names the policy changes: where a decision moves, old + new boundary are reported, no equality is claimed.

## 1 Load + bars

Load = 730,000 small requests (user: < 1,000 a day, two years). Small request = 2,574 B in ≈ 5.1 objects in a group of 64; alone 13.8 files. vflab, frozen binary, untraced, load recorded; CPU = `CLOCK_PROCESS_CPUTIME_ID` (all
threads, user + system); three fresh processes per number, all reported, the median graded, memory bars in each of them. Engineering ceilings, no confidence statement.

| bar | measure | reference | bar |
|---|---|---|---|
| K-commit | `commits 2560`, one caller, one generation a request: mean CPU of commits 1,601–2,560 | 95–140 ms (S1 in) | ≤ 10 ms |
| K-child | same run: slope of a commit's CPU over the children of ALL directory nodes it rewrites (three streams, leaf + branch, from their layouts) | ≈ 64 µs | ≤ 10 µs |
| K-open | `open N` = an isolated opener of a prepared store, CPU from the call to the ready engine, N = 2,560, 5,120, 10,240 in groups of 64, for three stores: distinct requests; one lookup miss repeated (one row, N revisions); distinct with checkpoints (tail 1,024) | 26 ms a request at 10,240, ratio 3.5–5 | each CPU(2N)/CPU(N) ≤ 2.4; distinct ≤ 2.5 ms a request at 10,240; the others recorded, their ratio graded |
| K-open-peak | the same opener at 10,240: (high-water RSS − RSS at its start) / stored bytes; its ratio to the RSS once open is printed beside it | 7.44–7.61 × in the three stores | ≤ 7 × = twice the most that K-resident measures (3.5 ×): an opener holds the store at most twice. Now 6.43–6.56 × (C10). One more copy of every file read, kept to the end, makes 7.77–7.78 × (plant `opening-copy`). Ruled in place of `high-water ≤ 2 × the RSS once open`, which errs: with the service's allocator settings both terms fell, 185 → 183 + 97 → 91 MiB, + the ratio rose to 2.01; a trial that kept more, 183 + 100 MiB, passed at 1.82 |
| K-resident | `resident 10240`, bursts of 64 callers: signed ΔRSS ≤ 4 × Δ(live stored bytes) in each of parts 2–4, tmpfs + ZFS; read once the process rests after a burst (its callers' threads end behind the last answer) | part 3 on tmpfs 4.9 ×, part 4 on ZFS 4.3 × | unchanged bar |
| K-disk | one tape (clock, entropy, commands, batch cuts) on reference + candidate: sorted manifest path, type, length, sha256 | – | identical |
| K-latency | `latency 2560`, 1 \| 8 \| 64 callers: p50, p99, maximum, throughput, batch sizes | 64 \| 156 ms (one, tmpfs) | recorded (barriers rule ZFS) |

At 730,000 nothing here is a prediction: opening ≈ 24 min CPU if it stays N log N, 165 min under a quadratic that fits the same three points ⇒ a held-out point at 20,480 + U4C's own run decide.

## 2 Changes (each one commit: proof, before | after, engine cases, `tests-store`)

- **C1 opening.** a. The acquisition has one owner: it leaves the machine before its tables change (52 % of the CPU was that copy). A step of the startup that fails drops the acquisition; one of its calls
  that fails leaves it to the next operation, which drops it at its start (`ModelWriter.start`); nothing reads it in between. b. `Opening.lean` is shipped, `Startup.lean` = its reference (no program imports it). The replay + the checks share one decoded record an object (`VisitIndex.world` =
  `cacheWorld` at every lookup; the closure walk + the live set's edges decode for themselves); the replay reads the state through the overlay a commit uses (`A3Agrees`; group fuel, counters + event comparison kept; `request-replay` names the caller's OLDEST keyed request from a map); every
  global check goes by key or position over lists-by-key built once from the replayed state (equal on EVERY state: no uniqueness needed); a checkpoint's `restrict` tests a key set, its `index` = `indexKeyed` by `@[csimp]` (one pass a
  family, no duplicate search where the sorted keys ascend). Kept as they were: the candidate inserts (one more print + hash an object), a tail size per index, the live set, the sidecars from the state. Domain: suspensions of a
  generation root = what `openingBegin` starts (`openingBegin_eq` everywhere, `openingResume_eq` there). c. One decode fewer across the visit: not needed.
- **C2 a commit's directory path.** a. The certified append writes each rewritten node once (one text, one hash, one insert, the old order of inserts, reference + collision checks kept); premises `HashShape`, founder token, valid
  head, `stored → HeadStored`; an uncertified stream (first append after opening) takes `prepareDirectory` as today. b. Node text = printed straight from the children, no `Value`
  (`nodeText`; no splice of the old node's text: K-child holds without it); needs `Directory.Valid`, a valid stream + founder ⇒ payload admissible + envelope valid. c. `finishLive` takes the written nodes' (full reference, bytes, ordered
  edges) in place of reading them back; bounded to the certified path's nodes. d. A new node that replaces one live parent (one to one) shares its leading edges: neither counted up nor down; a replaced node that stays live counts
  them after all; occurrences, not distinct children; `fresh` + publication order as today.
- **C3 JSON text.** Strings printed + parsed by runs of plain bytes (a body that is one run = one copy at its exact size), sized byte by byte; integers without lists; a decoded value that is valid (keys strictly ascend at every
  level, strings fit) skips the duplicate search + the sort. Error precedence unchanged. Next where a profile names them: scalar checks without a character list, `sortMembers` on sorted input.
- **C5 resident bytes.** A text that is held already is not kept twice: what is kept of a decoded record takes the held copy where it is found, in the key of an object (digests), in the program (member names + literal words of the schemas) or in the last audit (its actor):
  the live set's references (`CandidateData.shareRef`), what a command loads (`DevCommand.load`, `context`), every record of an opening (`Opening.visited`). Each is the identity, proved. An opening reads the live set's references from the records that it
  decoded for the replay. A digest's text has its exact size. The service's process returns free pages at once, `MIMALLOC_PURGE_DELAY=0`, + leaves a full page that gets a block back where it is until someone allocates, `MIMALLOC_PAGE_RECLAIM_ON_FREE=-1` (by default every free of a long-lived store looks for room among all its pages: 1,693 k → 113 k instructions a frame at 74,760 generations, + 3 % memory) (`bars.py` sets both, U15's unit must). Not needed: a submission's copy on the owner's heap (it would be charged twice, E-A77).
- **C6 references.** Each of the seal's, preparation's, construction check's older versions: shipped caller → stays; native control (`tests/store/{model,startup}/Smoke.lean`, `M4ReaderProbe`) → stays in a module of its own that no program
  imports; proofs alone → proof library. Inventory, call paths, reversal approvals, mutation scope recorded before | after. As built: both kinds in one library of their own, `FvapiRef` (no shipped module can import it: stage `imports`), and not the writer's old
  versions alone: every command of `Fvapi/Store/X.lean` that no program needs → `FvapiRef/Store/X.lean`, its full name unchanged; `tools/lean/Unneeded.lean` names what is left.
- **C7 a page costs its own items.** The first page finds the collection's members once (`readMembers`): objects of the state that the view holds, or names, one slot each; every page builds, checks + sizes values up to its
  budget, its own wrapper not counted, so a few more than it returns (`Members.values`), none behind them; the length is tried from the longest candidate down (`pageLength_eq_down`). Rows come from the row index, which a view now keeps (the one sidecar that it does), `changes` = the suffix after `since`, a row's
  attempts by the position of their records, the catalog + the posting lists by `indexKeyed`. A cursor's charge = its slots + the names that its view does not hold, counted once at the first page (C20). One program for both backends: the pure one runs it over its
  tape. Same pages, totals, cursors + refusals but for the boundary of `cursor_bytes` (§ 3) on every root that represents its state (`Served`: every installed root); on a root that does not, a member without its value fails the page that meets it.
- **C8 an object under many names.** A closure walk that met a name again read the object again: its hash, its decoding. One export under the 256 targets of an admission = 256 hashes of it in each of the walks A, F, the decision's two, the seal's, an
  opening's. The walk's cache now keeps the reference under which a further name was read + found good (`FastCache.recheck`): one more read for each reference that differs (kind, length), none for its repeats; premise-free at every entry (the caches start empty). Beside it: A's
  claims of absent blobs = one map (`assertedLengths`), one fold over all claims for each blob before; E's own walk copied its table at every blob (a second owner alive in a `let`). Found by `guard.py`; its shapes + plants keep it.
- **C9 the width of a directory node** (after the rest: found by U4C's first load runs; user ruling). A history node lists ≤ 128 children in place of 1,024 (E-A83, a change of the format before it freezes): every commit writes the last leaf of three or four directories again, half a leaf on
  average ⇒ a store of single commits wrote ≈ 0.25 MB of nodes a commit that the next commit made unreachable. The price: one more level in a stream of 129 to 1,024 or 16,385 to 1,048,576 blocks = one file + two barriers more for each such stream a commit writes. Specification, code + proofs hold the same constants; no identity with the reference on disk (K-disk ends at the commit before).
- **C10 the opener's repeated checks** (found by U4C's first load runs: 3.4–3.7 ms of CPU an operation over single commits = ≈ 47 min at 802,816 operations; its trigger: 30). An opening decoded + checked one object up to four times: the walk, a second name's `recheck`, `retainCache` = `putRecord` of the payload just decoded, `ownRecord` for the replay. Now the walk keeps, an object, its buffer + kind + the proof that its own envelope gives a payload of that kind (`Known`: proof-carrying ⇒ equal on every suspension, no invariant to thread); a second name compares kind, length + digest; the root holds the buffer that was read; the replay parses a known text unchecked. Payloads are not kept: a closure's worth, each with texts of its own, left a third more memory behind an opening. The schema's texts (hex, identifiers, tokens, labels, sources) + a path component are decided over their UTF-8 bytes in place (`Fvapi/Json/Ascii.lean`), not over a character list = half of a record's check, at a commit too; a tail's bytes are counted, not printed. No stored byte, read, order or error changes.
- **C11 the targets of an entry** (found by G1's first page of the catalog). A reading of an entry compared every pair of its ≤ 256 targets; a strictly ascending list is decided by its neighbours (`TargetsLocal`, `@[csimp]`).
- Not taken: C4 (one visit fewer in the decision, decoded memo) unless K-commit misses; one map for objects + live counts, audits without content, a shard's descriptor kept while a store opens, coalesced barriers (calls + formats
  change) = deferred rows, reopened by U4C's numbers alone. Smaller checkpoints: done by K2; the service writes none (R9).

## 3 E-A40

Once, after § 2: `ActiveWork.lean` 23–63, the Python models, `ActiveProbe.lean`. Byte prices of packed buffers part from list cells (index items, character scratch keep theirs); the ≥ 1,024 B a key behind SW-N8 is kept or derived
again; input + medium of T1 measured without the coefficients under test; new holders (written nodes, decoded map of an opening is outside E) priced by their lifetime. Formula shape + decision rule (frozen A \| F AND E ≤ limit)
stay. T1–T4 pure, model, native; T4's anchor `whole-read` rebuilt on packed bytes; blind `^(C20|A40|A50)`.

As built (`U4A-ea40.md` § 3–5; no price reads a limit; what each stands for = its doc comment):
| what | before | now |
|---|---|---|
| a stored, staged or written byte to the frame's end | 24 | 1 |
| a byte of the longest object while it is built (value ≤ 20, buffer ≤ 3) | 24 | 24 |
| an object besides its text (array, address, cache + live entry, file job, path), a directory node or segment | in the 24 | 2,048 |
| a printed byte of a checkpoint's changed parts | 28 | 1 + 384 per 84 B (the shortest reference) |
| a byte of a record or document read whole | 48 | 48 (measured 28 for `[0,0,…]`, 16 for members out of order; derived ≤ 44: numbers inside a value whose members must be sorted) |
| a document's text split at its colons | in the 48 | + 24 × min(document, 65,536): the old price missed 11 B a byte |
| a byte of the longest blob | 4 | 2 (a file found in its place is read, the blob's rest kept) |
| index items, characters of a checked text; a key (512 + 512, SW-N8); an edge (256 + 256); a directory child's reference (384) | 24; 512; 256; 384 | the same |
| a view's charge (`pinned_bytes`) | 32 a byte + 128 an object | 4 a byte (its text + ≤ 3 decoded in the state) + 256 an object |
| a cursor's list (`cursor_bytes`) | the printed values of the whole collection | 8 a member; 160 an attempt, 224 a match (names that the view does not hold) (C7) |

Decisions that move: at 64 MiB a small request's certificate 27.6–30.5 → 13.4–13.9 MB, 64 small requests in one drain at a full leaf 44.0 → 22.6 MB, 2 × 65,536 control characters alone 34.1 → 15.8 MB: work refused before now fits; a bound
grows for one sort of command alone, one whose closure holds a verification profile (hit, check, admission, issue): by ≤ 24 × 65,536 B = 1.6 MB, ≈ 0.3 MB at the suite's profile. Past ≈ 2^19 live objects a certificate asks 84 MB for the live set's paths alone ⇒ a service's `batch_retained_bytes` ≥ 128 MiB (U4C chooses). T1 finding for U12: a profile's target names are deduplicated pair by pair
(`GraphChecks.canonicalTargetNames`), quadratic in a document that a `provision` brings.

## 4 The moved cells

440 rows (`docs/contracts/U4B-cost-cells.tsv`) ask three things: Q1 does an operation's work, allocation or peak grow with old history; Q2 faster than its new items; Q3 is anything old copied or kept. What answers = a finite regression screen of
whole operations beside what only structure decides (a theorem that states the cost or the owner itself). Judged: the design by scientist-36, the first results + their wording by scientist-37. As built, the detail in each program's header:

- **G1 a frame behind ever more history** = `tests/store/cost/grade.py` over `fvapi-store-active-probe`: one thread over `Session` + `Read` (the owner's + the readers' own functions), pure backend, warm, the service's tails + allocator. One play = one store that grows along PATH,
  stretches of 64 commands a commit + of one in turn ⇒ operations + generations grow apart, to 815,580 operations + 142,178 generations (§ 1's load: 730,000). Behind each stretch the streams stand at one place of their last directory leaf (80 blocks, then 8), then every kind of
  frame runs eight times on rows, entries + objects older than all of it: 25 kinds of command, six of them refused, as batch + drain, first + next page of each collection, an object, a pin, its release, the clock. What the usual mix shows too seldom has a history of its own (`--mix`: admissions,
  provisions, plain requests; refusals of four depths, a basis ever further back). `work` = user-mode instructions from a frame to its rest; `memory` = the most that it holds beyond its input (peak) + what it leaves (kept), in requested bytes. The cheaper half of the tries is
  graded; the grade of all of them stands beside it.
- **G2 the grade**, fixed before the graded run: for each label + position, over the stops of all seeds, a + d·log2(operations) + e·log2(generations) + b·operations + g·generations, none of the four below zero (d, e = the depth of ordered maps: a hypothesis where no theorem states it).
  b, and g, may lie as far from the best fit as SURE = 2.12 lets the squares left over grow: that whole range under the bar = pass, above it FAIL, else OPEN; FAIL + OPEN are red. Each last stretch is read raw as well ("look"): a cost that rose there in every seed by more than children +
  bars explain needs a cause.

  | one more | instructions | bytes, peak \| kept |
  |---|---|---|
  | operation \| generation of history | 4 \| 4 | 1 \| 1 |
  | generation, for a frame that writes directory nodes | 8 | 2 |
  | member of a collection, for its first page (C7 finds them once) | 600 | 64 |
  | entry of the catalog (one operation in 16), for its first page (it sorts them) | 32 × a member | 32 × a member |
  | operation, for the tick that ends six cursors | 24 | 6 |
  | child of a directory node that the frame writes = the difference of a stop's two places | 16,000 | read with the frame |
- **G3 what one command, one batch brings** = `grade.py … many`: batches of 64, 128, 256 equal commands, then as many waiting tickets; one admission of as many targets (`wide`); one claim of a request with twice as many attempts (`tall`): the share of the largest one's work that grows with the
  square ≤ 0.05. X8's scans of the queue are ruled + left out.
- **G4 the longest admission check** (SW-N8) = `tests/store/cost/guard.py`: for each shape of closure the largest one that the envelope still admits, five times as a ticket + as a batch: ≤ 10 s of CPU a call.
- **G5 plants** = `tests/store/cost/grade-plants.sh`: each brings one walk, copy, square or lost bound back into the shipped text + must be found at the frame that runs it, every reply unchanged. The work of a planted store is graded by what each frame costs beyond the same frame of the plain one. A cost fed
  into the graded run's own record (at one position of many, in one try of eight, late in the play, at each child) must turn it red as well.
- Runners of their own: T1–T4 (`U4A-ea40.md` § 4), N26's memory grids, the readers' scan-forbids, § 1's bars; the driver-only programs (forecast, export, import, model tables) carry no service.
- Each row names what grades it: `tests/store/cost/cells.py` holds ids + targets, a reader other than MAIN ruled each line.

What a pass says: over these warm histories the range of the two linear terms lies under the bars. It is no bound on every call + no asymptotic claim; 4 instructions an operation = 2.92 M instructions at 730,000, not a time; the logarithms are fitted, not proved.

Results (vflab, beside other work):
- `work`, 6 seeds, 471,168 frames, 0 failed. Largest linear terms (instructions an operation \| a generation): a row's update that carries its challenge (`resolve`) 0.81 \| 7.92, `revise` 0.67 \| 2.36, a replay 0.27 \| 3.49, every other frame that writes ≤ 0.18 \| 0.93. First pages, a member: rows 65, queued 115, answers 114,
  changes 203, requests 286, catalog 1,007–1,066. The clock 12.7 \| 19.5. A child 13,890–14,153 instructions in every frame that writes one; it rose from the first stop to the last by a median of 538 (cheaper half; 686 over all tries; geometry, order + allocator are not told apart).

## 5 Evidence, then landing

Proofs, axiom + csimp audit, self-audit budget; an independent statement review of the new equalities + their domains; bars of § 1 on tmpfs + ZFS; both blind suites, engine cases + 49 plants, faults, walk seeds, startup + checkpoint
cases, codec fuzz targets (new text ⇒ a campaign), T1–T4, G1–G5; mutation of the store's files (`U4A-close.md` § 3.6); review rows of U4A's cost cells + the memory bar closed or open by name.
Order: C1a → C3 → C2a–d → C1b → C7 → C5 → C6 → § 3 → § 4 (→ C8) → the rest of this section → landing. The mutation run of the store's files follows on `main` once the harness has landed there (its `pending` list names them until then, empty at
IMPLEMENT's close): the harness is not on this branch.

As built (vflab, tmpfs, co-tenant load 4–8, three processes each):

| Change | Theorem | Bar before → after |
|---|---|---|
| C1a | `FastCache.blacken_eq`; no equality with the old step: `G4Machine.startupNext_safe` = its invariants, `Opening.openingResume_eq` = a resumed visit answers what the whole one does, the engine's openings = the claims `Adopts`, `Accepts`, `Reopens`, `Recovers`, the driver's = the blind suites | opening, distinct: 61.6 → 9.0 s of CPU at 2,560 (with S1 + C3) |
| C3 | `FvapiProof/Json/**` (`printTo_exact`, `decode_steps`, …) | K-commit 95–140 → 52.8–70.5 ms; K-child 64 → 41.8–58.9 µs |
| C2 | `RenewSeal.sealBatchRenewed_eq` (`NodeText.nodeText_exact`, `RenewWalk.traverseRenewed_agrees`, `RenewCount.advance_renewed`) | K-commit 8.6–9.1 ms, K-child 3.1–3.4 µs = both bars met; stored bytes + objects unchanged |
| C1b | `Opening.openingBegin_eq`, `openingResume_eq` (`OpeningReplay.replay_eq`, `OpeningKeys`), `index_eq_keyed` | an opening at 10,240 requests, reference → now: distinct 354 → 12.4 s of CPU (1.21 ms a request), repeated 175 → 10.0 s, checkpointed 411 → 14.4 s; every CPU(2N)/CPU(N) 1.98–2.13 = the opening's bars met; 277 MiB held after it (205 before) → C5 |
| C7 | `Members.members_exact`, `Matches.matched_exact`, `ReadPages.bound_page`, `plain_page` | CPU of a page of 10 rows at 2,560 requests: first 1,615 → 0.5 ms, next 7.5 → 0.25 ms; at 10,240 (before: over 25 s): first 1.4–1.9 ms, next 0.25 ms; 10 answers of 10,240: first 303 → 1.1 ms, next 33 → 0.4 ms; a page of 1,000: 1,300–3,000 → 25–34 ms (`pages`, eight each) |
| C5 | `Texts.shareRef_eq`, `mapTexts_eq`, `heldActor_eq`, `OpeningKeys.visited_eq`, `live_eq`, `hex_eq_exact` | reachable bytes a request keeps: 10,002 → 7,919 (29 copies of texts → 0), after an opening 10,965 → 8,204; RSS over stored bytes in parts 2–4: 3.6–4.1 → 2.7–3.5 × (tmpfs, 78 runs read at rest), 2.8–3.3 × (ZFS, 3 runs); RSS once open at 10,240: 274 → 233 MiB; K-commit 7.4–9.0 ms, an opening 1.2–1.4 ms a request (beside other work) |
| § 3 | prices without a theorem (U19P) | a small request's certificate 27.6–30.5 → 13.4–13.9 MB; 64 of them in one drain at a full leaf 44.0 → 22.6 MB |
| directory walk | `RenewWrite.renewNode_spec`, `renewDirectory_spec` | each commit counted the blocks of every directory leaf (37 instructions a generation in one stream; ≈ 6 M list cells a commit at 730,000) → a full child's blocks from its level. Found by `grade.py` |
| C8 | `FastCache.Represents.recheck` (the walks' own theorems unchanged), `N8Cut.assertedLengths_get` | one check at a limit of 128 MiB (budget 10 s of CPU): 176,128 names of one record 29.5 → 2.0 s, 8,960 records 4.0 → 1.4 s, 8,064 records over one export of 15 MB → 1.3 s, 8,704 records with 17,408 lost exports → 1.3 s, 8,192 stored rows ≤ 3.2 s (beside a full gate); a frame with 17,408 lost exports 5.8 → 0.7 s |
| C9 | `FvapiSpec/Store/{History,Payloads,Fixtures}.lean` hold the width, every theorem over them proved again | one caller, a mix of commands, commits 17,409–19,456 (ZFS, beside other work): 25–27 → 22 ms of CPU, 236–318 → 64–80 KB, 14–15 → 15–16 files, 32–33 → 34–36 barriers a commit; all files of that store 5.2 → 1.3 GB |
| C10 | `OpeningKept.retain_eq`, `seen_eq`, `FastCache.recheckKept_eq`, `readKept_value`, csimp `scalarDecidable_eq_bytes`, `componentDecidable_eq_bytes`; `tailBytes` = `printSize` | an opening of 4,096 single commits (29,230 objects, 19.6 MB; tmpfs, beside other work): 14.5 → 9.0 s of CPU, 110.6 → 113.2 MB once open, 143.4 → 128.6 MB at most |
| C11 | csimp `instDecidableTargetsLocal_eq_neighbours` | first page of a catalog with one entry of 256 targets: 31.5–33.9 → 6.1–6.7 ms of CPU |
| C6 | no statement changed; `FvapiRef` | `Fvapi/Store` 26,426 → 19,509 lines, 113 → 91 modules; `FvapiRef` 63 modules, 7,030 lines; definitions with code that no program runs: 351 of 1,924 → 3 (they read private fields); 41 claims, 66 call paths: 0 problems, as before |
