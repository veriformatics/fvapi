import Fvapi.Store.Envelope
import Fvapi.Store.Hist

/-! Commands-v1 logical state. Physical records are selected only by the checked decision. -/
namespace Fvapi.Store

open Fvapi.Json

structure EntryId where
  id : String
  revision : Nat
  deriving Repr, DecidableEq

structure Keys where
  spec : Option String := none
  artifact : Option String := none
  statement : Option String := none
  deriving Repr, DecidableEq

/-- Field equality with `String.decEq` direct: the derived `instDecidableEqKeys.decEq` passes the
String instance as a closure per comparison (Tier B W3: one per coalescing candidate). -/
def Keys.optEq : Option String → Option String → Bool
  | none, none => true
  | some x, some y => x == y
  | _, _ => false

theorem Keys.optEq_iff (a b : Option String) : Keys.optEq a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [Keys.optEq]

def Keys.decEqFast (a b : Keys) : Decidable (a = b) :=
  decidable_of_iff ((Keys.optEq a.spec b.spec && Keys.optEq a.artifact b.artifact &&
      Keys.optEq a.statement b.statement) = true) (by
    cases a
    cases b
    simp only [Bool.and_eq_true, Keys.optEq_iff, Keys.mk.injEq, and_assoc])

@[csimp] theorem Keys.decEq_eq_decEqFast : @instDecidableEqKeys.decEq = @Keys.decEqFast := by
  funext a b
  exact Subsingleton.elim _ _

/-- The instance itself: `==` reaches `Keys` equality through
`instBEqOfDecidableEq instDecidableEqKeys`, which the compiler inlines to `.decEq` only after the
csimp pass, so the rule above never fires there (Tier B W4: coalesce 24·N + c, one
`instDecidableEqKeys_decEq` call per candidate in the emitted C). -/
@[csimp] theorem Keys.instDecidableEq_eq_decEqFast : @instDecidableEqKeys = @Keys.decEqFast := by
  funext a b
  exact Subsingleton.elim _ _

structure Intent where
  statement : String
  artifact : Option String := none
  note : Option String := none
  deriving Repr, DecidableEq

structure Actor where
  caller : String
  principal : String
  credential : String
  scope : BlobRef
  policy : BlobRef
  deriving Repr, DecidableEq

structure Context where
  actor : Actor
  received : Nat
  content : Value
  deriving Repr, DecidableEq

inductive RowState where
  | queued | beingProved | added | declined
  deriving Repr, DecidableEq

inductive OriginKind where
  | request | miss
  deriving Repr, DecidableEq

structure Origin where
  caller : String
  id : String
  kind : OriginKind
  keys : Keys
  intent : Option Intent
  idempotency : Option String
  created : Nat
  request : Nat
  deriving Repr, DecidableEq

inductive AttemptState where
  | active | released | expired | closed
  deriving Repr, DecidableEq

structure Attempt where
  number : Nat
  version : Nat
  event : Nat
  state : AttemptState
  claimed : Nat
  expires : Nat
  ended : Option Nat
  deriving Repr, DecidableEq

structure Resolved where
  statement : String
  request : Nat
  deriving Repr, DecidableEq

structure Row where
  caller : String
  id : String
  revision : Nat
  origin : Origin
  state : RowState
  count : Nat
  resolved : Option Resolved
  attempts : Hist Attempt
  entry : Option EntryId
  reason : Option String
  seq : Nat
  updated : Nat
  deriving Repr, DecidableEq

structure Entry where
  identity : EntryId
  payload : Value
  deriving Repr, DecidableEq

structure Audit where
  ordinal : Nat
  context : Context
  route : String
  status : Nat
  outcome : String
  deriving Repr, DecidableEq

structure Basis where
  store : String
  generation : Nat
  operation : Nat
  decisionOperation : Nat
  catalog : Nat
  deriving Repr, DecidableEq

inductive CheckVerification where
  | certificate (exportBytes : BlobRef)
  | compiled
  | failed
  deriving Repr, DecidableEq

inductive AnswerResult where
  | lookup (keys : Keys) (entry : Option EntryId)
  | check (entry : EntryId) (spec : String) (input : BlobRef) (output : BlobRef)
      (accept : Bool) (full : Bool) (verification : CheckVerification)
  deriving Repr, DecidableEq

structure Answer where
  caller : String
  id : String
  request : Nat
  atMs : Nat
  basis : Basis
  result : AnswerResult
  deriving Repr, DecidableEq

inductive LogicalRef where
  | entry (identity : EntryId)
  | origin (caller id : String)
  | row (caller id : String) (revision : Nat)
  | audit (ordinal : Nat)
  | answer (caller id : String)
  | admission (identity : EntryId)
  | delivery (operation : Nat)
  | descriptor (ref : AnyRecordRef)
  deriving Repr, DecidableEq

structure Event where
  operation : Nat
  generation : Nat
  command : String
  caller : String
  roots : List LogicalRef
  deriving Repr, DecidableEq

structure Counters where
  operation : Nat := 0
  request : Nat := 0
  answer : Nat := 0
  change : Nat := 0
  catalog : Nat := 0
  deriving Repr, DecidableEq

structure State where
  store : String
  generation : Nat
  counters : Counters
  entries : Hist Entry := Hist.empty
  origins : Hist Origin := Hist.empty
  revisions : Hist Row := Hist.empty
  audits : Hist Audit := Hist.empty
  answers : Hist Answer := Hist.empty
  admissions : Hist (EntryId × Value) := Hist.empty
  deliveries : Hist (Nat × Value) := Hist.empty
  descriptors : Hist AnyRecordRef := Hist.empty
  authority : Hist Event := Hist.empty
  founder : String
  deriving Repr, DecidableEq

def Keys.Valid (k : Keys) : Prop :=
  (∀ s ∈ k.spec, ScalarDenotes .ident (.str s)) ∧
  (∀ s ∈ k.artifact, Hex 64 s) ∧
  (∀ s ∈ k.statement, ScalarDenotes .digest (.str s))

def Keys.Nonempty (k : Keys) : Prop := k ≠ ⟨none, none, none⟩

def Intent.Valid (i : Intent) : Prop := ScalarDenotes .source (.str i.statement) ∧
  (∀ h ∈ i.artifact, Hex 64 h) ∧ (∀ s ∈ i.note, Between 0 65536 s)

def Actor.Valid (a : Actor) : Prop :=
  (∀ s ∈ [a.caller, a.principal, a.credential], ScalarDenotes .token (.str s)) ∧
  a.scope.Valid ∧ a.policy.Valid

/-- E-A53: the content/actor caller join = a C00d caller binding (callerBindings), not an
invalid-rank context condition. -/
def Context.CallerBound (c : Context) : Prop := textAt c.content "caller_id" = c.actor.caller

def Context.Valid (c : Context) (route : String) : Prop := c.actor.Valid ∧
  c.received ≤ maxNumber ∧ PayloadAdmissible .requestContent c.content ∧
  textAt c.content "route" = route

/-- `Attempt.Shape` as one closure-free Bool pass: the derived `∀ t ∈ a.ended` instance built a
closure over `claimed` per attempt (32 B each in a `Row.Shape` decision, M4 n2s shape). -/
def Attempt.shapeFast (a : Attempt) : Bool :=
  0 < a.number && (0 < a.version && (0 < a.event && (a.claimed ≤ a.expires &&
    (a.expires ≤ maxNumber && match a.ended with
      | none => a.state == .active
      | some t => a.state != .active && (a.claimed ≤ t && t ≤ maxNumber)))))

def latestAttempt (xs : Hist Attempt) (number : Nat) : Option Attempt :=
  xs.findNewest? (fun a => a.number == number)

def attemptCount (xs : Hist Attempt) : Nat := xs.newest.foldl (fun n a => max n a.number) 0

def entryAt (s : State) (e : EntryId) : Option Entry :=
  s.entries.find? (fun x => x.identity == e)

def latestEntryRevision (s : State) (id : String) : Nat :=
  s.entries.newest.foldl (fun n e => if e.identity.id == id then max n e.identity.revision else n) 0

def latestRow (s : State) (caller id : String) : Option Row :=
  s.revisions.findNewest? (fun r => r.caller == caller && r.id == id)

/-- `r` is its row's newest revision: the first same-row revision on the spine decides. -/
def rowIsCurrentScan (r : Row) : List Row → Bool
  | [] => false
  | x :: xs => if x.caller == r.caller && x.id == r.id then x.revision == r.revision
    else rowIsCurrentScan r xs

def rowIsCurrent (s : State) (r : Row) : Bool := rowIsCurrentScan r s.revisions.newest

def currentRows (s : State) : List Row := s.revisions.filter (rowIsCurrent s)

def intentKeys (intent : Intent) : Keys := ⟨none, intent.artifact, none⟩

def keyMatches (k : Keys) (e : Entry) : Prop :=
  (∀ x ∈ k.spec, ∃ t ∈ arrayAt e.payload "targets", textAt t "spec_id" = x) ∧
  (∀ x ∈ k.artifact, member (field e.payload "subject") "artifact_sha256" = some (.str x)) ∧
  (∀ x ∈ k.statement, ∃ t ∈ arrayAt e.payload "targets", textAt t "statement_digest" = x)

structure Lookup where
  context : Context
  keys : Keys
  basis : Basis
  expectedCatalog : Nat
  selected : Option EntryId
  issuance : Option Value
  deriving Repr

structure Check where
  context : Context
  basis : Basis
  expectedCatalog : Nat
  entry : EntryId
  spec : String
  input : BlobRef
  output : BlobRef
  accept : Bool
  full : Bool
  verification : CheckVerification
  issuance : Value
  deriving Repr

structure Update where
  context : Context
  id : String
  expected : Nat
  action : String
  state : RowState
  resolved : Option Resolved
  entry : Option EntryId
  reason : Option String
  attempt : Option Attempt
  deriving Repr

structure Admission where
  context : Context
  entry : Entry
  expected : Nat
  receipt : Value
  row : Option (String × Nat)
  attempt : Option Attempt
  deriving Repr

structure SemanticFailure where
  context : Context
  route : String
  status : Nat
  outcome : String
  basis : Basis
  deriving Repr

inductive Command where
  | request (context : Context) (intent : Intent) (key : Option String)
  | lookup (request : Lookup)
  | check (request : Check)
  | update (request : Update)
  | admit (request : Admission)
  | issue (caller : String) (receipt : Value)
  | semanticFailure (request : SemanticFailure)
  | provision (caller : String) (ref : AnyRecordRef)
  | noop (caller : String)
  deriving Repr

inductive Entropy where
  | candidate (hex : String)
  | unavailable
  deriving Repr, DecidableEq

inductive AllocationError where
  | entropyUnavailable | collisionExhausted
  deriving Repr, DecidableEq

structure Facts where
  now : Nat
  entropy : List Entropy
  deriving Repr, DecidableEq

def Facts.Valid (f : Facts) : Prop := f.now ≤ maxNumber ∧
  ∀ event ∈ f.entropy, match event with
    | .candidate s => Hex 32 s
    | .unavailable => True

structure Selection where
  row : Option String := none
  answer : Option String := none
  remaining : List Entropy
  deriving Repr, DecidableEq

/-- Executable owner preconditions. Live routes must discharge their semantic laws. -/
structure OwnerPolicy where
  lookup : State → Lookup → Bool
  check : State → Check → Bool
  workflow : State → Row → Update → Bool
  admission : State → Admission → Bool
  issuance : State → String → Value → Bool
  semanticFailure : State → SemanticFailure → Bool
  provision : State → AnyRecordRef → Bool

inductive Error where
  | invalid | callerReference | staleBasis | missingEntry | missingRow | revisionConflict
  | duplicate | idempotencyMismatch | ownerRejected | entropyUnavailable | collisionExhausted
  | overflow (field : String)
  deriving Repr, DecidableEq

def require {α : Type} (value : Option α) : Except Error α :=
  match value with
  | none => .error .invalid
  | some value => .ok value

def prefixGeneration (s : State) (operation : Nat) : Nat :=
  ((s.authority.keepPrefix operation).getLast?.map Event.generation).getD 0

def updateRow (s : State) (old : Row) (u : Update) (now : Nat) : Row :=
  { old with
    revision := old.revision + 1
    state := u.state
    resolved := u.resolved
    entry := u.entry
    reason := u.reason
    attempts := old.attempts ++ u.attempt.toList
    seq := s.counters.change + 1
    updated := now }

def firstRow (s : State) (origin : Origin) (now : Nat) : Row :=
  ⟨origin.caller, origin.id, 1, origin, .queued, 1, none, Hist.empty, none, none,
    s.counters.change + 1, now⟩

def incrementMiss (s : State) (r : Row) (now : Nat) : Row :=
  { r with
    revision := r.revision + 1
    count := r.count + 1
    seq := s.counters.change + 1
    updated := now }

def auditFor (s : State) (ctx : Context) (route : String)
    (status : Nat) (outcome : String) : Audit :=
  ⟨s.counters.request + 1, ctx, route, status, outcome⟩

def newOrigin (s : State) (ctx : Context) (id : String) (kind : OriginKind) (keys : Keys)
    (intent : Option Intent) (key : Option String) : Origin :=
  ⟨ctx.actor.caller, id, kind, keys, intent, key, ctx.received, s.counters.request + 1⟩

/-- One authoritative operation; all introduced domain objects are represented by its roots. -/
def extend (s : State) (tag caller : String) (audits : List Audit) (origins : List Origin)
    (rows : List Row) (entries : List Entry) (answers : List Answer)
    (admissions : List (EntryId × Value)) (deliveries : List Value)
    (descriptors : List AnyRecordRef) : State :=
  let operation := s.counters.operation + 1
  let roots := audits.map (fun a => LogicalRef.audit a.ordinal) ++
    origins.map (fun o => LogicalRef.origin o.caller o.id) ++
    rows.map (fun r => LogicalRef.row r.caller r.id r.revision) ++
    entries.map (fun e => LogicalRef.entry e.identity) ++
    answers.map (fun a => LogicalRef.answer a.caller a.id) ++
    admissions.map (fun a => LogicalRef.admission a.1) ++
    deliveries.map (fun _ => LogicalRef.delivery operation) ++
    descriptors.map LogicalRef.descriptor
  { s with
    counters := ⟨operation, s.counters.request + audits.length,
      s.counters.answer + answers.length, s.counters.change + rows.length,
      s.counters.catalog + entries.length⟩
    entries := s.entries ++ entries
    origins := s.origins ++ origins
    revisions := s.revisions ++ rows
    audits := s.audits ++ audits
    answers := s.answers ++ answers
    admissions := s.admissions ++ admissions
    deliveries := s.deliveries ++ deliveries.map (fun v => (operation, v))
    descriptors := s.descriptors ++ descriptors
    authority := s.authority.pushMany [⟨operation, s.generation + 1, tag, caller, roots⟩] }

inductive Result where
  | created (row : Row) | replay (row : Row)
  | answer (answer : Answer) (row : Option Row)
  | updated (row : Row) | admitted (entry : EntryId) (row : Option Row)
  | issued | recordedFailure (status : Nat) (outcome : String)
  | provisioned (ref : AnyRecordRef) | noop
  deriving Repr

/-- Decides `Hex` without `String.toList`'s char list (1,068 B per `Row.Shape` decision of a
32-byte id, M4 N2s shape). -/
instance storeHexDecidable (n : Nat) (s : String) : Decidable (Hex n s) :=
  decidable_of_iff _ (hexFast_iff n s)
instance storeBetweenDecidable (lo hi : Nat) (s : String) : Decidable (Between lo hi s) := by
  unfold Between
  infer_instance
instance keysValidDecidable (k : Keys) : Decidable k.Valid := by
  unfold Keys.Valid Hex
  infer_instance
instance keysNonemptyDecidable (k : Keys) : Decidable k.Nonempty := by
  unfold Keys.Nonempty
  infer_instance
instance intentValidDecidable (i : Intent) : Decidable i.Valid := by
  unfold Intent.Valid Hex Between
  infer_instance
instance actorValidDecidable (a : Actor) : Decidable a.Valid := by
  unfold Actor.Valid
  infer_instance
instance contextValidDecidable (c : Context) (route : String) : Decidable (c.Valid route) := by
  unfold Context.Valid
  infer_instance
instance contextCallerBoundDecidable (c : Context) : Decidable c.CallerBound := by
  unfold Context.CallerBound
  infer_instance

instance factsValidDecidable (f : Facts) : Decidable f.Valid := by
  unfold Facts.Valid
  letI (e : Entropy) : Decidable (match e with
    | .candidate s => Hex 32 s
    | .unavailable => True) := by cases e <;> simp only [Hex] <;> infer_instance
  infer_instance

def entropyHexFast : Entropy → Bool
  | .candidate s => s.utf8ByteSize == 32 && s.all lowerHex
  | .unavailable => true

/-- typedProposal decides Facts.Valid over the whole remaining tape per command (1,024 ids ⇒
≈1.4 ms/command via `String.toList`); this twin checks each id without allocating its chars. -/
def factsValidFast (f : Facts) : Decidable f.Valid :=
  decidable_of_iff (f.now ≤ maxNumber ∧ f.entropy.all entropyHexFast = true) (by
    unfold Facts.Valid
    refine and_congr_right fun _ => ?_
    rw [List.all_eq_true]
    refine forall_congr' fun e => imp_congr_right fun _ => ?_
    cases e <;> simp [entropyHexFast, Hex, String.all_bool_eq])

@[csimp] theorem factsValidDecidable_eq_fast : @factsValidDecidable = @factsValidFast := by
  funext f
  exact Subsingleton.elim _ _
instance keyMatchesDecidable (k : Keys) (e : Entry) : Decidable (keyMatches k e) := by
  unfold keyMatches
  infer_instance

end Fvapi.Store
