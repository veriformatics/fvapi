import FvapiSpec.Store.Persistence
import FvapiSpec.Store.Collections

/-! Phase-2 bindings name the combined public decision plus every A mechanism. Private typed
proposal helpers are not public mutation paths. Actual declarations/call paths bind in phase 2. -/
namespace FvapiSpec.Store

open Fvapi.Json

def makeEnvelope (kind : Kind) (p : Value) : Value := jsonObject [
  ("format", .str "fvapi.store.v1"), ("kind", .str (kindName kind)),
  ("version", .int 1), ("requires", .arr []), ("payload", p)]

def AdmissiblePayload (kind : Kind) (p : Value) : Prop :=
  PayloadAdmissible kind p ∧ FvapiSpec.Json.Valid (makeEnvelope kind p)

inductive CounterOutcome (old amount : Nat) : Except Error Nat → Prop
  | ok : old ≤ maxNumber → old + amount ≤ maxNumber → CounterOutcome old amount (.ok (old + amount))
  | exhausted : old ≤ maxNumber → maxNumber < old + amount →
      CounterOutcome old amount (.error (.overflow "counter"))
  | invalid : maxNumber < old → CounterOutcome old amount (.error .invalid)

structure PureSurface where
  decodeRecord : Kind → Bytes → Except ReadError Value
  encodeRecord : Kind → Value → Bytes
  decodeCurrent : Bytes → Except ReadError Value
  encodeCurrent : Value → Bytes
  readObject : Hash → ObjectRef → SourceRead → Except ReadError ObjectValue
  privateApply : State → Command → Facts → State × Except Error Result
  privateBatch : State → List (Command × Facts) → State × List (Except Error Result)
  decide : Hash → CheckedInput → Except DecisionError Effect × List ObjectKey
  decideBatch : Hash → State → List CheckedInput → State × List (Except DecisionError Result)
  startup : Hash → Limits → StartupObservations → Except ReadError State × List StartupEvent
  index : State → IndexKind → List IndexItem
  checkpoint : (Event → Value) → State → IndexKind → Nat → Limits → Except Error Checkpoint
  adoptCheckpoint : (Event → Value) → State → Checkpoint → Checkpoint → Limits → Except Error
    Checkpoint
  appendDirectory : Head → List Block → Except Error Head
  seek : Directory → Nat → Option (List (RecordRef .historyNode) × Block)
  cursor : List Cursor → Nat → String → CursorContext → CursorResult
  page : List Value → Nat → Nat → Nat → (List Value → Bool → Nat) → Page
  readSnapshot : Hash → Limits → CollectionSelector → SnapshotData → Query → Except PinError (List
    Value)
  pageSnapshot : Hash → Limits → CollectionSelector → SnapshotData → Query → Nat → Nat → Nat →
    (List Value → Bool → Nat) → Except PinError Page
  bindCollection : Hash → Limits → CollectionSelector → Usage → SnapshotData → CursorContext →
    Query → Nat → Nat → Except PinError PinnedCollection
  releasePin : PinnedCollection → PinnedCollection
  readPinned : PinnedCollection → Except PinError (List Value)
  pagePinned : PinnedCollection → List Cursor → Nat → Option String → Nat → Nat →
    (List Value → Bool → Nat) → Except PinError Page
  installCursor : List Cursor → Cursor → Except PinError (List Cursor)
  expireCursors : Nat → List Cursor → List Cursor
  emitPage : Limits → PinnedCollection → List Cursor → Nat → Option String → Nat → Nat →
    (List Value → Bool → Nat) → Usage → Nat → Nat → List Entropy → Except PinError EmittedPage
  allocateCursor : Limits → List Cursor → Nat → CursorContext → Nat → Nat → Nat → List Entropy →
    Except PinError (Cursor × List Entropy)
  reserve : Limits → Usage → Usage → Except Resource Usage
  counter : Nat → Nat → Except Error Nat

def EnvelopeExactFor (surface : PureSurface) : Prop :=
  (∀ kind bytes result, surface.decodeRecord kind bytes = result ↔ EnvelopeOutcome kind bytes
    result) ∧
  (∀ kind p, AdmissiblePayload kind p →
    surface.encodeRecord kind p = FvapiSpec.Json.canonical (makeEnvelope kind p)) ∧
  ∀ hash ref source result, surface.readObject hash ref source = result ↔ ObjectRead hash ref
    source result

def CurrentExactFor (surface : PureSurface) : Prop :=
  (∀ bytes result, surface.decodeCurrent bytes = result ↔ CurrentOutcome bytes result) ∧
  ∀ value, Denotes currentSchema value → FvapiSpec.Json.Valid value →
    surface.encodeCurrent value = FvapiSpec.Json.canonical value

def TypedProposalExactFor (policy : OwnerPolicy) (surface : PureSurface) : Prop :=
  (∀ state command facts next result, state.Valid → facts.Valid →
    (surface.privateApply state command facts = (next, result) ↔ Apply policy state command
      facts next result)) ∧
  ∀ state commands next results, state.Valid → (∀ command ∈ commands, command.2.Valid) →
    (surface.privateBatch state commands = (next, results) ↔ Batch policy state commands next
      results)

/-- Q13: this is the production mutation claim, not TypedProposalExactFor alone. -/
def ApplyExactFor (policy : OwnerPolicy) (surface : PureSurface) : Prop :=
  ∀ hash input result reads, input.before.Valid → input.facts.Valid →
    (surface.decide hash input = (result, reads) ↔ PublicDecision policy hash input result reads)

def BatchExactFor (policy : OwnerPolicy) (surface : PureSurface) : Prop :=
  ∀ hash state inputs next results, state.Valid → (∀ input ∈ inputs, input.facts.Valid) →
    (surface.decideBatch hash state inputs = (next, results) ↔ PublicBatch policy hash state
      inputs next results)

def StartupExactFor (surface : PureSurface) : Prop :=
  ∀ hash limits observations result trace, limits.Valid →
    (surface.startup hash limits observations = (result, trace) ↔
      StartupOutcome hash limits observations result trace)

def IndexExactFor (surface : PureSurface) : Prop :=
  ∀ state kind, state.Valid → IndexExact state kind (surface.index state kind)

def CheckpointRequest (encodeEvent : Event → Value) (state : State) (covered : Nat)
    (limits : Limits) : Prop :=
  covered ≤ state.counters.operation ∧ (state.authority.drop covered).length ≤
    limits.tailOperations ∧
  tailBytes encodeEvent (state.authority.drop covered) ≤ limits.tailBytes

def CheckpointExactFor (surface : PureSurface) : Prop :=
  (∀ encodeEvent state kind covered limits, state.Valid → limits.Valid →
    (CheckpointRequest encodeEvent state covered limits → ∃ checkpoint,
      surface.checkpoint encodeEvent state kind covered limits = .ok checkpoint ∧
      checkpoint.kind = kind ∧ checkpoint.covered = covered ∧
      CheckpointExact encodeEvent state checkpoint limits.tailOperations limits.tailBytes) ∧
    (¬ CheckpointRequest encodeEvent state covered limits →
      surface.checkpoint encodeEvent state kind covered limits = .error .invalid)) ∧
  ∀ encodeEvent state old proposed limits, state.Valid → limits.Valid →
    (surface.adoptCheckpoint encodeEvent state old proposed limits = .ok proposed ↔
      CheckpointAdoption encodeEvent state old proposed limits.tailOperations limits.tailBytes) ∧
    (¬ CheckpointAdoption encodeEvent state old proposed limits.tailOperations limits.tailBytes →
      surface.adoptCheckpoint encodeEvent state old proposed limits = .error .invalid)

def HistoryExactFor (surface : PureSurface) : Prop :=
  (∀ old added, old.Valid →
    ((∃ next, AppendDirectory old next added) → ∃ actual,
      surface.appendDirectory old added = .ok actual ∧ AppendDirectory old actual added) ∧
    ((∀ next, ¬ AppendDirectory old next added) → surface.appendDirectory old added = .error
      .invalid)) ∧
  ∀ directory position, directory.RootValid →
    (surface.seek directory position = none ↔ position < directory.range.first ∨
      directory.range.last < position) ∧
    (∀ path block, surface.seek directory position = some (path, block) ↔ Seek position
      directory path block)

def CursorTableValid (table : List Cursor) : Prop :=
  (table.map Cursor.handle).Nodup ∧ ∀ cursor ∈ table,
    Hex 32 cursor.handle ∧ cursor.context.Valid ∧ cursor.expires ≤ maxNumber ∧ cursor.position ≤
      maxNumber

def SnapshotExactFor (surface : PureSurface) : Prop :=
  (∀ table now handle context result, CursorTableValid table →
    (surface.cursor table now handle context = result ↔ CursorDecision table now handle context
      result)) ∧
  (∀ collection position limit budget encodedSize, position ≤ collection.length →
    0 < limit → limit ≤ 1000 → 0 < budget →
    PageExact collection position limit budget encodedSize
      (surface.page collection position limit budget encodedSize)) ∧
  (∀ hash limits select policy snapshot query result,
    limits.Valid → policy.Laws → CollectionBridge select policy →
    (surface.readSnapshot hash limits select snapshot query = result ↔
      SnapshotRead hash limits policy snapshot query result)) ∧
  (∀ hash limits select policy snapshot query position limit budget encodedSize result,
    limits.Valid → policy.Laws → CollectionBridge select policy →
    (surface.pageSnapshot hash limits select snapshot query position limit budget encodedSize =
      result ↔
      SnapshotPage hash limits policy snapshot query position limit budget encodedSize result)) ∧
  (∀ hash limits select policy used snapshot context query retained pinned result,
    limits.Valid → policy.Laws → CollectionBridge select policy →
    (surface.bindCollection hash limits select used snapshot context query retained pinned =
      result ↔
      BindCollection hash limits policy used snapshot context query retained pinned result)) ∧
  (∀ pin, Released pin (surface.releasePin pin)) ∧
  (∀ pin result, surface.readPinned pin = result ↔ ReadPinned pin result) ∧
  (∀ table cursor result, surface.installCursor table cursor = result ↔ CursorInstall table
    cursor result) ∧
  (∀ now table, ExpiredCursors now table (surface.expireCursors now table)) ∧
  (∀ hash limits policy pin table now handle limit budget encodedSize used retained pinned
    entropy result,
    (pin.data = none ∨ pin.Valid hash limits policy) → CursorTableValid table → limits.Valid →
    EntropyValid entropy →
    (surface.emitPage limits pin table now handle limit budget encodedSize used retained pinned
      entropy = result ↔
      EmitPage limits pin table now handle limit budget encodedSize used retained pinned entropy
        result)) ∧
  ∀ hash limits policy pin table now handle limit budget encodedSize result,
    (pin.data = none ∨ pin.Valid hash limits policy) → CursorTableValid table → 0 < limit →
      limit ≤ 1000 → 0 < budget →
    (surface.pagePinned pin table now handle limit budget encodedSize = result ↔
      PinnedPage pin table now handle limit budget encodedSize result)

def AllocationExactFor (surface : PureSurface) : Prop :=
  (∀ old amount result, surface.counter old amount = result ↔ CounterOutcome old amount result) ∧
  (∀ limits used add result, surface.reserve limits used add = result ↔ Reservation limits used
    add result) ∧
  ∀ limits table now context position retained pinned entropy result, limits.Valid →
    CursorTableValid table → EntropyValid entropy →
    (surface.allocateCursor limits table now context position retained pinned entropy = result ↔
      CursorAllocation limits table now context position retained pinned entropy result)

def SurfaceConforms (policy : OwnerPolicy) (surface : PureSurface) : Prop :=
  policy.Laws ∧ EnvelopeExactFor surface ∧ CurrentExactFor surface ∧ TypedProposalExactFor
    policy surface ∧
  ApplyExactFor policy surface ∧ BatchExactFor policy surface ∧ StartupExactFor surface ∧
  IndexExactFor surface ∧ CheckpointExactFor surface ∧ HistoryExactFor surface ∧
  SnapshotExactFor surface ∧ AllocationExactFor surface

end FvapiSpec.Store
