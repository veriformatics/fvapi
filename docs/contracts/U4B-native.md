# U4B — native engine, packed objects, crash proof (unit contract, draft v0: a consultant rules it before code)

Parent = `docs/contracts/U4-store.md` § U4B (P1–P5, C1–C5, R1–R3, acceptance 1–4); tables = `docs/contracts/U4-tables.md` Syscalls-v1 (S00–S17), Crash-v1 (K00–K12), Driver-v1 native rows (V01, V06, V08, V14). This file fixes what those leave to the implementer: the architecture, the parts + their order, the proof obligations + the evidence. Tier: kernel, except the qualification record (data).

## 1 What U4A leaves

- Shared already: the writer's instruction programs (`Fvapi/Store/ModelWriter.lean`: initialization, opening, publication, closing, export) + their interpreter (`ModelIO.action` over `MachineOf σ`, `σ` = the persistence it runs on, class `ModelStore`). The interpreter holds the whole syscall policy: EINTR budget, EEXIST branches, type guard after `stat`, short reads + writes, temp-name collisions, first error primary + first close error secondary, cleanup order.
- Only `.execute call` meets the outside: `executeStart` (attempt count, entropy source, CURRENT attempted) → `executeResult` (fault script or `perform` on the model) → the rest of its branch (failure policy, next chunk, entropy bytes, the `after` event).
- Missing: a kernel for real files; an engine that owns the root, the lock, the queue + the installed state; the crash theorem (`FvapiSpec.Store.HealthyRecovery`); a bounded resident view.
- Memory today: an object's bytes = `List UInt8` = 24 B a byte, held for every stored object; the installed candidate keeps superseded directory leaves + generations (up to ≈ 13 MB a batch) + orphans of failed commands. At the two-year estimate (730,000 recorded requests, ≈ 3.9 KB stored each) the lists alone = ≈ 68 GB.

## 2 Architecture

- **N-A One policy, two kernels.** `action`'s `.execute` branch splits into `begin` + `settle`, pure; the model keeps `action = settle ∘ executeResult ∘ begin` as a definitional equation, so every U4A theorem about `action` stands. The native loop (IO) runs every other instruction through `action` itself and an `.execute` as `begin` → one real syscall → `settle` on its answer. No second copy of a retry, branch or cleanup rule.
- **N-B The view.** Native `σ` = `View`: the facts this process holds about files it has open or has just created (inode identity = device + ino, node kind, size, position, the names it bound), never file bytes, never the whole tree. `ModelStore View`: `inode`/`binding` answer from those facts, `source` = missing (a file job always takes the temp route; an existing final name answers EEXIST at publication, then S10's exact compare), `step` records names + barriers. A closed description leaves the view: its size ∝ open descriptions.
- **N-C Answers.** A native answer = value (fd handle | count | stat facts | bytes read) or errno, for exactly the call asked. `settle` maps an errno to the interpreter's error as the model's injected fault does (`ModelFaults.Result.errno`); a short count = `.short`. An answer outside the call's domain (count > requested, a stat of another device) = fail closed, terminal.
- **N-D Handles.** `Fvapi/Sys/Store.lean` + `c/fvapi_store_sys.c`: one C function per S row, one libc call each, errno captured at once, no retry, no policy. An `openat` wrapper returns an owned external object (fd, closed flag, guard), never a bare number that could leak between C + Lean; the finalizer = best effort. Reads fill one `ByteArray` of the size `fstat` reported + 1 (one byte past = the file grew), writes take a `ByteArray` + offset.
- **N-E Engine.** `Fvapi/Store/Engine.lean` = the production API U5–U14 use: `init` | `open'` | `submit` (enqueue + completion) | `drain` (one batch) | `pin`/`read` | `close`; one writer, the lifetime lock, FIFO queue under the U4A admission (`ActiveWork.certify` + the frozen charges), poison (S17, C25), OS entropy + clock. Reads take the installed root (one reference), never a lock the writer holds across a syscall.
- **N-F Driver.** `--backend native` = an adapter over the engine: the frame's pure part (schema, evaluation, reservation, reply) = the functions the pure + model backends call; the durable part = the engine's run of the same `Evaluated.publication`. Tapes replace OS entropy + clock in the driver alone. Observation = V15 without `model`; events are handed over after each step + dropped by the production engine, so no log grows in the service. `FVAPI_STORE_CUT` = SIGKILL to itself at the named hook.
- Rejected: a separate monadic native writer (a second policy to prove equal); a full shadow image (every stored byte twice); an interpreter over a free monad (every U4A machine theorem restated).

## 3 Parts, in order

- **B1 Packed objects.** `CandidateData.objects` holds `Packed` (a `ByteArray` with its list view `toList`, equality by bytes); `observe`, `world`, `cacheFor` give the frozen lists, one object at a time; `FileJob.bytes` + `Call.write` carry the packed object (offset + count), so publication never expands a file; hashing + decoding read the `ByteArray`. After an install the root's data = its live objects alone (`LiveSet`'s backing) + the logical bindings; staged sources stay with the driver or caller. Stored bytes, addresses + every decision unchanged: the frozen statements hold through the view.
  - Then: E-A40's coefficients re-derived (`docs/contracts/U4A-ea40.md` § 4: 24 B a byte → 1 for held objects, a list only for the record being decoded or built), its evidence T1–T4 + the N26 memory run repeated. U19P proves that final form.
  - Checkpoint chunks: ids are random, so past ≈ 1,000 chunks a kind one checkpoint rewrites nearly all of them (contract E-A40 § 9): publication writes a chunk + keeps its reference alone, so a checkpoint's peak ∝ one chunk + the directory, never the index.
- **B2 Syscalls.** N-D, S00–S16; `tests/store-sys/` = a C lifecycle control under ASan + UBSan + leak detection, an interposer (`LD_PRELOAD`) that reports each call with its real arguments + injects S-row results, positive control before every fault class.
- **B3 Native interpreter.** N-A–N-C: `Fvapi/Store/{View,NativeIO}.lean`.
- **B4 Engine + driver.** N-E, N-F; import/export on a real root.
- **B5 Proofs** (§ 4). Starts beside B2: it speaks about the model alone.
- **B6 Evidence** (§ 5).

## 4 Proof obligations

- R1 `split`: `action` = `settle ∘ executeResult ∘ begin` on `.execute`; `runSteps` over it unchanged.
- R2 `simulation`: relation `View ~ Persistence` (same program, counters + buffers; each open description names the same inode; each fact of the view true of the image). For every call + every answer the model allows for that image (its own result or an injected errno | short count), the native successor ~ the model's. Hence each native run = a model run under some fault script. Assumption, named + tested, never proved: the kernel answers as Crash-v1's live relation allows (K01, K03).
- R3 `CommitOrder` + `FailureExact` + no false success: over the events of every publication run, faults included.
- R4 `RecoverySound`: for every reachable model machine after an acknowledged init — every cut, every healthy trace, repeated crash + reopen, adoption included — `HealthyRecovery sha256 limits openImage acks persistence`, `openImage` = the shipped opening program's reading of that image; the genesis case = `GenesisRecovery`. Invariant to carry: the selected root's closure is durable (each object's file window sealed with its exact bytes, each name + ancestor sealed), `replaceCurrent` runs only once the successor's closure is too, and an image's startup reads those bytes alone (`StartupExact`).
- R5 Defect refusal: a selected object missing, of a wrong kind, size, hash or meaning → the exact typed refusal, never an older root (from `StartupErrors` over any image).
- R6 Packed view: every production function over `Packed` = the frozen one over `toList`; `Packed` equality decides list equality.
- R7 Lock + lifetime: one owner; no operation after close; each handle closed at most once, by the machine's own table.
- Claims registered per `docs/contracts/U2-trust.md` with shipped call paths; replay + self-audit.

## 5 Evidence

- Blind suite (`tester`, from the frozen tables + § 2's seam): the native backend over every case the pure + model backends share (same answers, byte for byte, apart from observation `model`); native faults through the interposer (S rows × errno, EINTR 64 | 65, short, zero); SIGKILL at each hook + reopen; lock contention, inheritance, duplicate open, post-close; import/export; the crash enumeration on the model (each cut × each allowed choice × a second crash during reopen).
- Planted variants = `U4-store.md` T2's list, each firing its own check.
- Fuzz target `store-object` (record + CURRENT decoding), corpus in the gate (`.claude/rules/tests.md`).
- Filesystem qualification on vflab, recorded: ext4 (root SSD) + the OpenZFS dataset: `RENAME_NOREPLACE`, directory fsync, `O_NOFOLLOW`, kernel + OpenZFS versions, mount + dataset properties. Power loss = U15.
- Resident memory: bytes per recorded request at 10^4 + 10^5 requests, against B1's figure; the two-year load = U4C.
- Mutation credit per new module (narrow stages, `docs/contracts/U2-P7b-mutation.md`).

## 6 Open for the consultant

- N-B: is a view of open descriptions enough for every fact `action` + `operands` read (the reused-orphan branch, `equalBytes`, `sealRoot`)? Does dropping the peek at an existing final name change any frozen observation?
- B1 before B3, or the reverse? B1 moves types under ≈ 20,500 theorems; B3 adds code beside them.
- R4's invariant: one relation over `Persistence` carried through `runSteps`, or per program? Where does the healthy premise (no fault script) enter, given that EINTR + short counts are healthy?
- N-E: does one engine API serve both the service (U7: many submitters, one writer task) + the driver (explicit drain)?
