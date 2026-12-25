import FvapiSpec.Store

/-! Coherence of the reviewed store relations: total, deterministic, jointly satisfiable, never met
by an always-refusing implementation. Statements about the specification alone (no shipped function,
no verification credit); proofs = `FvapiProof/Store/{Formats,Model}/**` + `SurfaceProduction`. -/
namespace FvapiSpec.StoreCoherence

open FvapiSpec.Store

/-- P04: every record byte string has one staged outcome, errors included. -/
def EnvelopeModelExact : Prop :=
  ∀ kind bytes, ∃ result, EnvelopeOutcome kind bytes result ∧
    ∀ other, EnvelopeOutcome kind bytes other → result = other

/-- P02: exact canonical control encoding, no absent-field/default acceptance. -/
def CurrentModelExact : Prop :=
  ∀ bytes, ∃ result, CurrentOutcome bytes result ∧
    ∀ other, CurrentOutcome bytes other → result = other

/-- Success iff the independently admissible supported canonical encoding, not just round trip. -/
def EnvelopeSuccessExact : Prop :=
  ∀ kind payload bytes, EnvelopeOutcome kind bytes (.ok payload) ↔
    RecordEncoding kind payload bytes

/-- Raw binary blob outcomes remain separate from JSON records. -/
def BlobModelExact : Prop :=
  ∀ hash ref bytes, ref.Valid →
    (ObjectRead hash (.blob ref) (.bytes bytes) (.ok (.blob bytes)) ↔
      bytes.length = ref.bytes ∧ hash bytes = ref.digest)

/-- Schema-derived bound; no measured sample maximum is substituted. -/
def GenerationBound : Prop :=
  ∀ payload bytes, RecordEncoding .generation payload bytes → bytes.length ≤ generationBound

/-- The public empty-store control is an admissible supported record, not a corrupt-only corpus. -/
def GenesisFixtureEncoding : Prop :=
  RecordEncoding .generation Fixtures.genesis Fixtures.genesisBytes

/-- CURRENT names that fixture's exact address/length; its bytes have the strict control shape. -/
def CurrentFixtureEncoding : Prop :=
  CurrentEncoding (Fixtures.current Fixtures.genesisReference) Fixtures.currentBytes

/-- Explicit valid OS facts, owner predicates + valid state determine one serial result. -/
def ApplyModelExact : Prop :=
  ∀ policy state command facts, state.Valid → facts.Valid →
    ∃ next result, Apply policy state command facts next result ∧
      ∀ other otherResult, Apply policy state command facts other otherResult →
        next = other ∧ result = otherResult

/-- Rejection is full semantic/authority/index/counter identity. Failure-audit is its own
  command. -/
def RejectionIdentity : Prop :=
  ∀ policy state command facts next error,
    Apply policy state command facts next (.error error) → next = state

/-- Origin, request count, resolved challenge, references + allocations survive accepted apply. -/
def ApplyPreserves : Prop :=
  ∀ policy state command facts next result, policy.Laws → state.Valid → facts.Valid →
    Apply policy state command facts next result → next.Valid

/-- One ordered staged prefix; one nonempty batch generation, generation exhaustion atomic. -/
def BatchModelExact : Prop :=
  ∀ policy state commands, policy.Laws → CommittedState state →
    (∀ command ∈ commands, command.2.Valid) →
    ∃ next results, Batch policy state commands next results ∧
      CommittedState next ∧
      ∀ other otherResults, Batch policy state commands other otherResults →
        next = other ∧ results = otherResults

/-- Every finite authority fold has one complete ordered index, historical revisions included. -/
def IndexModelExact : Prop :=
  ∀ state kind, state.Valid → ∃ items, IndexExact state kind items ∧
    ∀ other, IndexExact state kind other → items = other

/-- Checkpoints cannot discard/duplicate the exact authority suffix. -/
def CheckpointTailExact : Prop :=
  ∀ encodeEvent state checkpoint countLimit byteLimit,
    CheckpointExact encodeEvent state checkpoint countLimit byteLimit →
      checkpoint.source ++ checkpoint.tail = state.authority ∧
      checkpoint.tail.length ≤ countLimit ∧ tailBytes encodeEvent checkpoint.tail ≤ byteLimit

/-- Every seek returns a member covering its ordinal through at most height+1 directory reads. -/
def DirectorySeekExact : Prop :=
  ∀ directory position path block, directory.RootValid → Seek position directory path block →
    block ∈ directory.flatten ∧ block.range.first ≤ position ∧ position ≤ block.range.last ∧
    path.length = directory.level + 1

/-- Invalid/foreign/expired handles share one outcome; retries do not consume a position. -/
def SnapshotModelExact : Prop :=
  ∀ table now handle context, CursorTableValid table →
    ∃ result, CursorDecision table now handle context result ∧
      ∀ other, CursorDecision table now handle context other → result = other

/-- Complete-item progress + exact continuation are independent of resource measurements. -/
def PageProgress : Prop :=
  ∀ collection position limit budget encodedSize page,
    PageExact collection position limit budget encodedSize page →
      page.items <+: collection.drop position ∧
      (position < collection.length → page.items ≠ []) ∧
      (page.next.isSome = true ↔ position + page.items.length < collection.length)

/-- Last legal counter value is usable; the successor never wraps/saturates/encodes MAX+1. -/
def CounterModelExact : Prop :=
  (∀ old amount, ∃ result, CounterOutcome old amount result ∧
    ∀ other, CounterOutcome old amount other → result = other) ∧
  CounterOutcome (maxNumber - 1) 1 (.ok maxNumber) ∧
  CounterOutcome maxNumber 1 (.error (.overflow "counter"))

/-- No more than eight random candidates are consumed, with exact named exhaustion. -/
def AllocationBounded : Prop :=
  ∀ used input result remaining, Allocate used 8 input result remaining →
    ∃ consumed, input = consumed ++ remaining ∧ consumed.length ≤ 8 ∧
      (∀ id, result = .ok id → Hex 32 id ∧ id ∉ used)

/-- Phase-2 requirements have a mathematical realization; this names no shipped implementation. -/
def PureSurfaceRealizable : Prop := ∀ policy, policy.Laws → ∃ surface, SurfaceConforms policy
  surface

/-- Crash oracle cannot pass an always-refusing recovery on any initialized healthy image. -/
def RecoveryOracleNonvacuous : Prop :=
  ∀ hash limits acknowledgments persistence error,
    acknowledgments.initialized = true → (∃ image, CrashImage persistence image) →
      ¬ HealthyRecovery hash limits (fun _ => .error error) acknowledgments persistence

end FvapiSpec.StoreCoherence
