import Fvapi.Store.Commands
import Fvapi.Store.IndexKey
import Fvapi.Json.Print

/-! Independent authority membership, invariant state + declarative indexes/checkpoints. -/
namespace Fvapi.Store

open Fvapi.Json

def logicalRefs (s : State) : List LogicalRef :=
  s.entries.map (fun e => .entry e.identity) ++
  s.origins.map (fun o => .origin o.caller o.id) ++
  s.revisions.map (fun r => .row r.caller r.id r.revision) ++
  s.audits.map (fun a => .audit a.ordinal) ++
  s.answers.map (fun a => .answer a.caller a.id) ++
  s.admissions.map (fun r => .admission r.1) ++
  s.deliveries.map (fun r => .delivery r.1) ++
  s.descriptors.map LogicalRef.descriptor

def logicalFamily : LogicalRef → Nat
  | .entry _ => 0 | .origin _ _ => 1 | .row _ _ _ => 2 | .audit _ => 3
  | .answer _ _ => 4 | .admission _ => 5 | .delivery _ => 6 | .descriptor _ => 7

def Event.Valid (e : Event) : Prop := 0 < e.generation ∧
  ScalarDenotes .token (.str e.caller) ∧
  (match e.command with
   | "request-created" => e.roots.map logicalFamily = [3, 1, 2]
   | "request-replay" | "semantic-failure" => e.roots.map logicalFamily = [3]
   | "lookup-hit" | "check-answer" => e.roots.map logicalFamily = [3, 4, 6]
   | "lookup-miss-new" => e.roots.map logicalFamily = [3, 1, 2, 4]
   | "lookup-miss-coalesce" => e.roots.map logicalFamily = [3, 2, 4]
   | "row-update" => e.roots.map logicalFamily = [3, 2]
   | "admit" => e.roots.map logicalFamily = [3, 0, 5] ∨ e.roots.map logicalFamily = [3, 2, 0, 5]
   | "issue-reference" => e.roots.map logicalFamily = [6]
   | "provision" => e.roots.map logicalFamily = [7]
   | _ => False)

/-- The oracle is the separately selected event stream, never candidate index membership. -/
def AuthorityExact (s : State) : Prop :=
  s.authority.map Event.operation = List.range' 1 s.authority.length ∧
  (s.authority.flatMap Event.roots).Nodup ∧
  (logicalRefs s).Perm (s.authority.flatMap Event.roots) ∧
  (∀ family ∈ List.range 8,
    (logicalRefs s).filter (fun ref => logicalFamily ref == family) =
      (s.authority.flatMap Event.roots).filter (fun ref => logicalFamily ref == family)) ∧
  (∀ event ∈ s.authority, event.Valid) ∧
  s.counters.operation = s.authority.length ∧ s.counters.request = s.audits.length ∧
  s.counters.answer = s.answers.length ∧ s.counters.change = s.revisions.length ∧
  s.counters.catalog = s.entries.length

def Origin.Valid (o : Origin) : Prop := Hex 32 o.id ∧ o.keys.Valid ∧
  ScalarDenotes .token (.str o.caller) ∧ o.created ≤ maxNumber ∧
  0 < o.request ∧ o.request ≤ maxNumber ∧
  match o.kind with
  | .request => ∃ intent, o.intent = some intent ∧ intent.Valid ∧
      o.keys = intentKeys intent ∧ (∀ k ∈ o.idempotency, ScalarDenotes .token (.str k))
  | .miss => o.intent = none ∧ o.idempotency = none ∧ o.keys.Nonempty

def CausalBindings (s : State) : Prop :=
  (∀ event ∈ s.authority, ∀ origin ∈ s.origins,
    LogicalRef.origin origin.caller origin.id ∈ event.roots →
      origin.caller = event.caller ∧ LogicalRef.audit origin.request ∈ event.roots ∧
      (origin.kind = .request ↔ event.command = "request-created")) ∧
  (∀ event ∈ s.authority, ∀ answer ∈ s.answers,
    LogicalRef.answer answer.caller answer.id ∈ event.roots →
      answer.caller = event.caller ∧ LogicalRef.audit answer.request ∈ event.roots) ∧
  (∀ event ∈ s.authority, ∀ audit ∈ s.audits, LogicalRef.audit audit.ordinal ∈ event.roots →
    audit.context.actor.caller = event.caller) ∧
  (∀ event ∈ s.authority, ∀ row ∈ s.revisions,
    LogicalRef.row row.caller row.id row.revision ∈ event.roots → row.caller = event.caller ∧
      (∀ resolved ∈ row.resolved,
        (∀ previous ∈ s.revisions, previous.caller = row.caller → previous.id = row.id →
          previous.revision + 1 = row.revision → previous.resolved = none) →
        LogicalRef.audit resolved.request ∈ event.roots)) ∧
  (∀ event ∈ s.authority, ∀ entry ∈ s.entries, LogicalRef.entry entry.identity ∈ event.roots →
    textAt entry.payload "caller_id" = event.caller) ∧
  (∀ event ∈ s.authority, ∀ receipt ∈ s.admissions, LogicalRef.admission receipt.1 ∈ event.roots →
    textAt receipt.2 "caller_id" = event.caller) ∧
  (∀ event ∈ s.authority, ∀ receipt ∈ s.deliveries, LogicalRef.delivery receipt.1 ∈ event.roots →
    textAt receipt.2 "caller_id" = event.caller)

def OpenMissUnique (s : State) : Prop :=
  ∀ a b, a ∈ currentRows s → b ∈ currentRows s → a.origin.kind = .miss →
    b.origin.kind = .miss → a.Open → b.Open → a.caller = b.caller →
    a.origin.keys = b.origin.keys → a.id = b.id

def OpenMissHistoryUnique (s : State) : Prop :=
  ∀ n, n ≤ s.revisions.length → OpenMissUnique { s with revisions := s.revisions.keepPrefix n }

private instance rowOpenDecidable (row : Row) : Decidable row.Open := by
  unfold Row.Open
  infer_instance

instance openMissUniqueDecidable (s : State) : Decidable (OpenMissUnique s) :=
  decidable_of_iff (∀ first ∈ currentRows s, ∀ second ∈ currentRows s,
    first.origin.kind = .miss → second.origin.kind = .miss → first.Open → second.Open →
      first.caller = second.caller → first.origin.keys = second.origin.keys →
        first.id = second.id) (by
    constructor
    · intro valid first second firstMember secondMember
      exact valid first firstMember second secondMember
    · intro valid first firstMember second secondMember
      exact valid first second firstMember secondMember)

instance openMissHistoryUniqueDecidable (s : State) : Decidable (OpenMissHistoryUnique s) :=
  decidable_of_iff ((List.range (s.revisions.length + 1)).all (fun count =>
    @decide (OpenMissUnique { s with revisions := s.revisions.keepPrefix count })
      (openMissUniqueDecidable _)) = true) (by
    constructor
    · intro valid count bounded
      exact of_decide_eq_true ((List.all_eq_true.mp valid) count
        (List.mem_range.mpr (by omega)))
    · intro valid
      apply List.all_eq_true.mpr
      intro count member
      exact decide_eq_true (valid count (by have bound := List.mem_range.mp member; omega)))

def State.Valid (s : State) : Prop := Hex 32 s.store ∧ s.generation ≤ maxNumber ∧
  AuthorityExact s ∧ CausalBindings s ∧ (∀ pair ∈ counterPairs s, pair.2 ≤ maxNumber) ∧
  (s.origins.map fun o => (o.caller, o.id)).Nodup ∧
  (s.answers.map fun a => (a.caller, a.id)).Nodup ∧
  (allocatedIds s).Nodup ∧
  (s.entries.map Entry.identity).Nodup ∧
  (s.revisions.map Row.seq = List.range' 1 s.revisions.length) ∧
  (s.audits.map Audit.ordinal = List.range' 1 s.audits.length) ∧
  (∀ a ∈ s.origins, ∀ b ∈ s.origins, ∀ key,
    a.caller = b.caller → a.kind = .request → b.kind = .request →
    a.idempotency = some key → b.idempotency = some key → a = b) ∧
  (∀ origin ∈ s.origins, origin.Valid ∧
    (∃ row, latestRow s origin.caller origin.id = some row) ∧
    (∃ audit ∈ s.audits, audit.ordinal = origin.request ∧
      audit.context.actor.caller = origin.caller) ∧
    ((s.revisions.filter fun r => r.caller == origin.caller && r.id == origin.id).map Row.revision =
      List.range' 1 (s.revisions.filter fun r =>
        r.caller == origin.caller && r.id == origin.id).length)) ∧
  (∀ row ∈ s.revisions, row.Valid ∧ row.origin ∈ s.origins ∧
    (row.revision = 1 → row.state = .queued ∧ row.count = 1 ∧
      row.resolved = none ∧ row.attempts.toList = [] ∧ row.entry = none ∧ row.reason = none)) ∧
  (∀ earlier ∈ s.revisions, ∀ later ∈ s.revisions,
    earlier.caller = later.caller → earlier.id = later.id → earlier.revision < later.revision →
    earlier.origin = later.origin ∧ earlier.attempts.toList <+: later.attempts.toList ∧
      (earlier.resolved.isSome = true → earlier.resolved = later.resolved)) ∧
  (∀ e ∈ s.entries, entryIdValid e.identity ∧ PayloadAdmissible .entryRevision e.payload ∧
    textAt e.payload "id" = e.identity.id ∧ numberAt e.payload "revision" = e.identity.revision ∧
    ((s.entries.filter fun other => other.identity.id == e.identity.id).map
      (fun other => other.identity.revision) =
      List.range' 1 (s.entries.filter fun other => other.identity.id == e.identity.id).length)) ∧
  (∀ receipt ∈ s.admissions, PayloadAdmissible .admissionReceipt receipt.2 ∧
    entryIdValid receipt.1 ∧ field receipt.2 "entry" =
      .obj [("id", .str receipt.1.id), ("revision", .int receipt.1.revision)]) ∧
  (∀ receipt ∈ s.deliveries, PayloadAdmissible .deliveryReceipt receipt.2) ∧
  (∀ ref ∈ s.descriptors, ref.Valid ∧ ref.kind ∈ [.challenge, .verificationProfile]) ∧
  (∀ a ∈ s.audits, a.context.Valid a.route ∧ a.context.CallerBound ∧
    AuditAllowed a.route a.status a.outcome) ∧
  (∀ a ∈ s.answers, Hex 32 a.id ∧ ∃ audit ∈ s.audits,
    audit.ordinal = a.request ∧ audit.context.actor.caller = a.caller) ∧
  OpenMissHistoryUnique s ∧
  ScalarDenotes .token (.str s.founder) ∧
  (∀ event ∈ s.authority, event.command = "provision" → event.caller = s.founder)

def generationGroups (xs : List Nat) : List Nat :=
  xs.foldr (fun n rest => if rest.head? = some n then rest else n :: rest) []

def CommittedState (s : State) : Prop := s.Valid ∧
  generationGroups (s.authority.map Event.generation) = List.range' 1 s.generation

/-- Startup replays U4 structure, not U5/U10/U12/U13's acceptance judgments. -/
def structuralPolicy : OwnerPolicy where
  lookup := fun _ _ => true
  check := fun _ _ => true
  workflow := fun _ _ _ => true
  admission := fun _ _ => true
  issuance := fun _ _ _ => true
  semanticFailure := fun _ _ => true
  provision := fun _ _ => true

def GenesisState (store : String) (state : State) : Prop :=
  Hex 32 store ∧ state = { store, generation := 0, counters := {}, founder := state.founder } ∧
    ScalarDenotes .token (.str state.founder)

inductive IndexKind where
  | entries | entryHeads | spec | digest | subject | rows | openMiss | idempotency
  deriving Repr, DecidableEq

inductive IndexItem where
  | entry (identity : EntryId)
  | entryHead (identity : EntryId)
  | spec (key : String) (identity : EntryId)
  | digest (key : String) (identity : EntryId)
  | subject (key : String) (identity : EntryId)
  | row (caller id : String) (revision : Nat)
  | openMiss (caller : String) (keys : Keys) (id : String) (revision : Nat)
  | idempotency (caller key row : String)
  deriving Repr, DecidableEq

/-- All-revision postings; U5 chooses eligible candidates/ranking above this primitive. -/
def IndexDenotes (s : State) : IndexKind → IndexItem → Prop
  | .entries, .entry id => ∃ e ∈ s.entries, e.identity = id
  | .entryHeads, .entryHead id => ∃ e ∈ s.entries, e.identity = id ∧
      id.revision = latestEntryRevision s id.id
  | .spec, .spec key id => ∃ e ∈ s.entries, e.identity = id ∧
      ∃ target ∈ arrayAt e.payload "targets", textAt target "spec_id" = key
  | .digest, .digest key id => ∃ e ∈ s.entries, e.identity = id ∧
      ∃ target ∈ arrayAt e.payload "targets", textAt target "statement_digest" = key
  | .subject, .subject key id => ∃ e ∈ s.entries, e.identity = id ∧
      member (field e.payload "subject") "artifact_sha256" = some (.str key)
  | .rows, .row caller id revision => ∃ r, latestRow s caller id = some r ∧ r.revision = revision
  | .openMiss, .openMiss caller keys id revision =>
      ∃ r, coalescingRow s caller keys = some r ∧ r.id = id ∧ r.revision = revision
  | .idempotency, .idempotency caller key row =>
      ∃ o, idempotentOrigin s caller key = some o ∧ o.id = row
  | _, _ => False

def entryKey (e : EntryId) : List KeyAtom := [.text e.id, .number e.revision]

def indexKey : IndexItem → List KeyAtom
  | .entry e => entryKey e | .entryHead e => [.text e.id]
  | .spec key e | .digest key e | .subject key e => .text key :: entryKey e
  | .row caller id _ => [.text caller, .text id]
  | .openMiss caller keys _ _ => [.text caller, optionAtom keys.spec,
      optionAtom keys.artifact, optionAtom keys.statement]
  | .idempotency caller key _ => [.text caller, .text key]

def IndexExact (s : State) (kind : IndexKind) (items : List IndexItem) : Prop :=
  (items.map indexKey).Nodup ∧ items.Pairwise (fun a b => KeyLess (indexKey a) (indexKey b)) ∧
  ∀ item, item ∈ items ↔ IndexDenotes s kind item

def selectedRoots (s : State) (covered : Nat) : List LogicalRef :=
  (s.authority.keepPrefix covered).flatMap Event.roots

/-- Prefix is operation/event based, including entry/audit-only commits, not change sequence. -/
def restrict (s : State) (covered : Nat) : State :=
  let roots := selectedRoots s covered
  let entries := s.entries.keep fun e => roots.contains (.entry e.identity)
  let origins := s.origins.keep fun o => roots.contains (.origin o.caller o.id)
  let rows := s.revisions.keep fun r => roots.contains (.row r.caller r.id r.revision)
  let audits := s.audits.keep fun a => roots.contains (.audit a.ordinal)
  let answers := s.answers.keep fun a => roots.contains (.answer a.caller a.id)
  { s with
    counters := ⟨covered, audits.length, answers.length, rows.length, entries.length⟩
    entries := entries
    origins := origins
    revisions := rows
    audits := audits
    answers := answers
    admissions := s.admissions.keep fun a => roots.contains (.admission a.1)
    deliveries := s.deliveries.keep fun a => roots.contains (.delivery a.1)
    descriptors := s.descriptors.keep fun ref => roots.contains (.descriptor ref)
    authority := s.authority.keepPrefix covered }

structure Checkpoint where
  kind : IndexKind
  covered : Nat
  source : List Event
  chunks : List (List IndexItem)
  tail : List Event
  deriving Repr

def tailBytes (encodeEvent : Event → Value) (events : List Event) : Nat :=
  (events.map fun e => ((Fvapi.Json.print (encodeEvent e)).data.toList).length).sum

def CheckpointExact (encodeEvent : Event → Value) (s : State) (cp : Checkpoint)
    (operationLimit byteLimit : Nat) : Prop :=
  cp.covered ≤ s.counters.operation ∧ cp.source = s.authority.take cp.covered ∧
  cp.tail = s.authority.drop cp.covered ∧
  (∀ chunk ∈ cp.chunks, 0 < chunk.length ∧ chunk.length ≤ 1024) ∧
  -- E-A56 P21/P23: at most one chunk of the checkpoint holds fewer than 512 items.
  (cp.chunks.filter fun chunk => chunk.length < 512).length ≤ 1 ∧
  IndexExact (restrict s cp.covered) cp.kind cp.chunks.flatten ∧
  cp.tail.length ≤ operationLimit ∧ tailBytes encodeEvent cp.tail ≤ byteLimit

def TailPreserved (old new : Checkpoint) (authority : List Event) : Prop :=
  old.covered ≤ new.covered ∧ new.covered ≤ authority.length ∧
  new.source = authority.take new.covered ∧ new.tail = authority.drop new.covered

/-- Staged replay changes no authority semantics; only validated acceleration representation. -/
def CheckpointAdoption (encodeEvent : Event → Value) (s : State) (old new : Checkpoint)
    (operationLimit byteLimit : Nat) : Prop :=
  old.kind = new.kind ∧ TailPreserved old new s.authority.toList ∧
  CheckpointExact encodeEvent s new operationLimit byteLimit

def indexCandidates (state : State) : IndexKind → List IndexItem
  | .entries => state.entries.map (fun entry => .entry entry.identity)
  | .entryHeads => (state.entries.filter fun entry =>
      entry.identity.revision == latestEntryRevision state entry.identity.id).map
        (fun entry => .entryHead entry.identity)
  | .spec => state.entries.flatMap fun entry =>
      (arrayAt entry.payload "targets").map fun target =>
        .spec (textAt target "spec_id") entry.identity
  | .digest => state.entries.flatMap fun entry =>
      (arrayAt entry.payload "targets").map fun target =>
        .digest (textAt target "statement_digest") entry.identity
  | .subject => state.entries.filterMap fun entry =>
      ((member (field entry.payload "subject") "artifact_sha256").bind Value.asStr?).map
        (fun hash => .subject hash entry.identity)
  | .rows => (currentRows state).map fun row => .row row.caller row.id row.revision
  | .openMiss => (currentRows state).filterMap fun row =>
      if row.origin.kind = .miss ∧ (row.state = .queued ∨ row.state = .beingProved) then
        some (.openMiss row.caller row.origin.keys row.id row.revision)
      else none
  | .idempotency => state.origins.filterMap fun origin =>
      if origin.kind = .request then origin.idempotency.map fun key =>
        .idempotency origin.caller key origin.id
      else none


def index (state : State) (kind : IndexKind) : List IndexItem :=
  (indexCandidates state kind).eraseDups.mergeSort
    (fun a b => !decide (KeyLess (indexKey b) (indexKey a)))

private def chunks (fuel : Nat) (items : List IndexItem) : List (List IndexItem) :=
  match fuel, items with
  | 0, _ | _, [] => []
  | fuel + 1, items => items.take 1024 :: chunks fuel (items.drop 1024)

def checkpoint (encodeEvent : Event → Value) (state : State) (kind : IndexKind)
    (covered operationLimit byteLimit : Nat) : Except Error Checkpoint :=
  if covered ≤ state.counters.operation ∧
      (state.authority.drop covered).length ≤ operationLimit ∧
      tailBytes encodeEvent (state.authority.drop covered) ≤ byteLimit then
    let items := index (restrict state covered) kind
    .ok ⟨kind, covered, state.authority.take covered, chunks items.length items,
      state.authority.drop covered⟩
  else .error .invalid

def adoptCheckpoint (encodeEvent : Event → Value) (state : State) (old proposed : Checkpoint)
    (operationLimit byteLimit : Nat) : Except Error Checkpoint :=
  if old.kind = proposed.kind ∧ old.covered ≤ proposed.covered ∧
      proposed.covered ≤ state.authority.length ∧ proposed.covered ≤ state.counters.operation ∧
      proposed.source = state.authority.take proposed.covered ∧
      proposed.tail = state.authority.drop proposed.covered ∧
      (∀ chunk ∈ proposed.chunks, 0 < chunk.length ∧ chunk.length ≤ 1024) ∧
      (proposed.chunks.filter fun chunk => chunk.length < 512).length ≤ 1 ∧
      proposed.chunks.flatten = index (restrict state proposed.covered) proposed.kind ∧
      proposed.tail.length ≤ operationLimit ∧ tailBytes encodeEvent proposed.tail ≤ byteLimit then
    .ok proposed
  else .error .invalid

end Fvapi.Store
