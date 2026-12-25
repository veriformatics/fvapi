import FvapiSpec.Store.Envelope

/-! Commands-v1 logical authority model. Logical references are identities; Graph.lean relates
these facts to byte-addressed records. Lists here denote history, not a physical copying plan. -/
namespace FvapiSpec.Store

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
  deriving Repr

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
  attempts : List Attempt
  entry : Option EntryId
  reason : Option String
  seq : Nat
  updated : Nat
  deriving Repr, DecidableEq

structure Entry where
  identity : EntryId
  payload : Value
  deriving Repr

structure Audit where
  ordinal : Nat
  context : Context
  route : String
  status : Nat
  outcome : String
  deriving Repr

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
  entries : List Entry := []
  origins : List Origin := []
  revisions : List Row := []
  audits : List Audit := []
  answers : List Answer := []
  admissions : List (EntryId × Value) := []
  deliveries : List (Nat × Value) := []
  descriptors : List AnyRecordRef := []
  authority : List Event := []
  founder : String
  deriving Repr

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

def Attempt.Shape (a : Attempt) : Prop := 0 < a.number ∧ 0 < a.version ∧ 0 < a.event ∧
  a.claimed ≤ a.expires ∧ a.expires ≤ maxNumber ∧
  (a.ended.isSome = true ↔ a.state ≠ .active) ∧
  ∀ t ∈ a.ended, a.claimed ≤ t ∧ t ≤ maxNumber

def Attempt.Valid (a : Attempt) : Prop := a.Shape ∧
  a.number ≤ maxNumber ∧ a.version ≤ maxNumber ∧ a.event ≤ maxNumber

def latestAttempt (xs : List Attempt) (number : Nat) : Option Attempt :=
  xs.reverse.find? (fun a => a.number == number)

def attemptCount (xs : List Attempt) : Nat := (xs.map Attempt.number).foldl max 0

def AttemptEvolution (past : List Attempt) (next : Attempt) : Prop := next.Shape ∧
  next.event = past.length + 1 ∧
  (match latestAttempt past next.number with
   | none => next.number = attemptCount past + 1 ∧ next.version = 1
   | some previous => next.version = previous.version + 1 ∧
       next.claimed = previous.claimed ∧ next.expires = previous.expires)

def AttemptHistoryFrom (past : List Attempt) : List Attempt → Prop
  | [] => True
  | next :: rest => next.Valid ∧ AttemptEvolution past next ∧
      AttemptHistoryFrom (past ++ [next]) rest

def Row.Open (r : Row) : Prop := r.state = .queued ∨ r.state = .beingProved

def Row.Shape (r : Row) : Prop :=
  r.caller = r.origin.caller ∧ r.id = r.origin.id ∧ Hex 32 r.id ∧
  0 < r.revision ∧ 0 < r.seq ∧ 0 < r.count ∧
  r.origin.created ≤ r.updated ∧ r.updated ≤ maxNumber ∧
  (r.entry.isSome = true ↔ r.state = .added) ∧
  (r.reason.isSome = true ↔ r.state = .declined) ∧
  (∀ s ∈ r.reason, Between 1 4096 s) ∧
  (r.origin.kind = .request → r.count = 1 ∧ r.resolved = none) ∧
  (∀ a ∈ r.attempts, a.Shape) ∧
  (r.attempts.map Attempt.event = List.range' 1 r.attempts.length)

def Row.Valid (r : Row) : Prop := r.Shape ∧ r.revision ≤ maxNumber ∧ r.seq ≤ maxNumber ∧
  r.count ≤ maxNumber ∧ AttemptHistoryFrom [] r.attempts

def entryAt (s : State) (e : EntryId) : Option Entry :=
  s.entries.find? (fun x => x.identity == e)

def latestEntryRevision (s : State) (id : String) : Nat :=
  ((s.entries.filter (fun e => e.identity.id == id)).map (fun e => e.identity.revision)).foldl max 0

def latestRow (s : State) (caller id : String) : Option Row :=
  s.revisions.reverse.find? (fun r => r.caller == caller && r.id == id)

def currentRows (s : State) : List Row := s.revisions.filter fun r =>
  (latestRow s r.caller r.id).map (fun x => x.revision == r.revision) |>.getD false

def idempotentOrigin (s : State) (caller key : String) : Option Origin :=
  s.origins.find? (fun o => o.caller == caller && o.kind == .request && o.idempotency == some key)

def coalescingRow (s : State) (caller : String) (keys : Keys) : Option Row :=
  (currentRows s).find? fun r => r.caller == caller && r.origin.kind == .miss &&
    r.origin.keys == keys && (r.state == .queued || r.state == .beingProved)

def rowIds (s : State) : List String := s.origins.map Origin.id
def answerIds (s : State) : List String := s.answers.map Answer.id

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

/-- At most eight candidates; consumed entropy is external, not a semantic partial effect. -/
inductive Allocate (used : List String) :
    Nat → List Entropy → Except AllocationError String → List Entropy → Prop
  | empty {budget : Nat} : 0 < budget → Allocate used budget [] (.error .entropyUnavailable) []
  | unavailable {budget : Nat} {rest : List Entropy} : 0 < budget →
      Allocate used budget (.unavailable :: rest) (.error .entropyUnavailable) rest
  | fresh {budget : Nat} {candidate : String} {rest : List Entropy} : 0 < budget →
      Hex 32 candidate → candidate ∉ used →
      Allocate used budget (.candidate candidate :: rest) (.ok candidate) rest
  | exhausted {candidate : String} {rest : List Entropy} : Hex 32 candidate → candidate ∈ used →
      Allocate used 1 (.candidate candidate :: rest) (.error .collisionExhausted) rest
  | collision {budget : Nat} {candidate : String} {rest remaining : List Entropy}
      {result : Except AllocationError String} : 0 < budget → Hex 32 candidate → candidate ∈ used →
      Allocate used budget rest result remaining →
      Allocate used (budget + 1) (.candidate candidate :: rest) result remaining

structure Facts where
  now : Nat
  entropy : List Entropy
  deriving Repr, DecidableEq

def Facts.Valid (f : Facts) : Prop := f.now ≤ maxNumber ∧
  ∀ event ∈ f.entropy, match event with
    | .candidate s => Hex 32 s
    | .unavailable => True

/-- Boundary-validated OS facts shared by cursor allocation and page emission. -/
def EntropyValid (entropy : List Entropy) : Prop := (Facts.mk 0 entropy).Valid

structure Selection where
  row : Option String := none
  answer : Option String := none
  remaining : List Entropy
  deriving Repr, DecidableEq

/-- Owner predicates are proof obligations, not asserted persisted acceptance statuses. -/
structure OwnerPolicy where
  lookup : State → Lookup → Prop
  check : State → Check → Prop
  workflow : State → Row → Update → Prop
  admission : State → Admission → Prop
  issuance : State → String → Value → Prop
  semanticFailure : State → SemanticFailure → Prop
  provision : State → AnyRecordRef → Prop

/-- Minimum U13 law used by invariant claims; full workflow legality remains U13-owned. -/
def OwnerPolicy.Laws (policy : OwnerPolicy) : Prop :=
  ∀ state old update, policy.workflow state old update → ¬ old.Open →
    update.state ≠ .queued ∧ update.state ≠ .beingProved

inductive Error where
  | invalid | callerReference | staleBasis | missingEntry | missingRow | revisionConflict
  | duplicate | idempotencyMismatch | ownerRejected | entropyUnavailable | collisionExhausted
  | overflow (field : String)
  deriving Repr, DecidableEq

def errorRank : Error → Nat
  | .invalid => 0 | .callerReference => 1 | .staleBasis => 2
  | .missingEntry | .missingRow => 3 | .revisionConflict | .duplicate => 4
  | .idempotencyMismatch => 5 | .ownerRejected => 6
  | .entropyUnavailable | .collisionExhausted => 7 | .overflow _ => 8

def commandCaller : Command → String
  | .request c _ _ => c.actor.caller | .lookup x => x.context.actor.caller
  | .check x => x.context.actor.caller | .update x => x.context.actor.caller
  | .admit x => x.context.actor.caller | .issue caller _ => caller
  | .semanticFailure x => x.context.actor.caller | .provision caller _ => caller
  | .noop caller => caller

def catalogAtPrefix (s : State) (operation : Nat) : Nat :=
  ((s.authority.take operation).flatMap Event.roots).countP fun ref =>
    match ref with | .entry _ => true | _ => false

def generationBoundary (s : State) (generation : Nat) : Nat :=
  (s.authority.takeWhile (fun event => event.generation ≤ generation)).length

def prefixGeneration (s : State) (operation : Nat) : Nat :=
  (((s.authority.take operation).getLast?).map Event.generation).getD 0

/-- A committed source is a whole group boundary. A working source names a prefix of the
current in-flight group (base generation+1); it never pretends that prefix was genesis. -/
abbrev BasisDenotes (b : Basis) (s : State) : Prop :=
  b.operation ≤ s.counters.operation ∧ b.generation ≤ maxNumber ∧
  b.catalog = catalogAtPrefix s b.operation ∧
  ((b.generation = 0 ∧ b.operation = 0) ∨
   (0 < b.generation ∧ b.generation ≤ s.generation ∧
    b.operation = generationBoundary s b.generation ∧
    prefixGeneration s b.operation = b.generation) ∨
   (b.generation = s.generation + 1 ∧
    generationBoundary s s.generation < b.operation ∧
    prefixGeneration s b.operation = b.generation))

def Basis.ValidAt (b : Basis) (s : State) : Prop :=
  b.store = s.store ∧ b.decisionOperation = s.counters.operation ∧ BasisDenotes b s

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
  ⟨origin.caller, origin.id, 1, origin, .queued, 1, none, [], none, none,
    s.counters.change + 1, now⟩

def incrementMiss (s : State) (r : Row) (now : Nat) : Row :=
  { r with
    revision := r.revision + 1
    count := r.count + 1
    seq := s.counters.change + 1
    updated := now }

def auditFor (s : State) (ctx : Context) (route : String) (status : Nat) (outcome : String) :
  Audit :=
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
    authority := s.authority ++ [⟨operation, s.generation + 1, tag, caller, roots⟩] }

inductive Result where
  | created (row : Row) | replay (row : Row)
  | answer (answer : Answer) (row : Option Row)
  | updated (row : Row) | admitted (entry : EntryId) (row : Option Row)
  | issued | recordedFailure (status : Nat) (outcome : String)
  | provisioned (ref : AnyRecordRef) | noop
  deriving Repr

/-- Exact serial effects. Guard failures are handled by Apply, never by partial extend. -/
inductive Success (s : State) (facts : Facts) (ids : Selection) : Command → State → Result → Prop
  | requestNew {ctx : Context} {intent : Intent} {key : Option String} {id : String}
      {origin : Origin} {row : Row} :
      ids.row = some id → (∀ k ∈ key, idempotentOrigin s ctx.actor.caller k = none) →
      origin = newOrigin s ctx id .request (intentKeys intent) (some intent) key →
      row = firstRow s origin facts.now →
      Success s facts ids (.request ctx intent key)
        (extend s "request-created" ctx.actor.caller [auditFor s ctx "request" 202 "queued"]
          [origin] [row] [] [] [] [] []) (.created row)
  | requestReplay {ctx : Context} {intent : Intent} {key : String} {origin : Origin} {row : Row} :
      idempotentOrigin s ctx.actor.caller key = some origin → origin.intent = some intent →
      latestRow s ctx.actor.caller origin.id = some row →
      Success s facts ids (.request ctx intent (some key))
        (extend s "request-replay" ctx.actor.caller [auditFor s ctx "request" 202 "replay"]
          [] [] [] [] [] [] []) (.replay row)
  | lookupHit {r : Lookup} {entry : EntryId} {id : String} {receipt : Value}
      {answer : Answer} :
      r.selected = some entry → r.issuance = some receipt → ids.answer = some id →
      answer = Answer.mk r.context.actor.caller id (s.counters.request + 1) facts.now
        r.basis (.lookup r.keys (some entry)) →
      Success s facts ids (.lookup r)
        (extend s "lookup-hit" r.context.actor.caller [auditFor s r.context "lookup" 200 "hit"]
          [] [] [] [answer] [] [receipt] []) (.answer answer none)
  | missNew {r : Lookup} {rowId answerId : String} {origin : Origin} {row : Row}
      {answer : Answer} : r.selected = none →
      coalescingRow s r.context.actor.caller r.keys = none →
      ids.row = some rowId → ids.answer = some answerId →
      origin = newOrigin s r.context rowId .miss r.keys none none →
      row = firstRow s origin facts.now →
      answer = Answer.mk r.context.actor.caller answerId (s.counters.request + 1) facts.now
        r.basis (.lookup r.keys none) →
      Success s facts ids (.lookup r)
        (extend s "lookup-miss-new" r.context.actor.caller [auditFor s r.context "lookup" 404
          "miss"]
          [origin] [row] [] [answer] [] [] []) (.answer answer (some row))
  | missCoalesce {r : Lookup} {old row : Row} {id : String} {answer : Answer} :
      r.selected = none →
      coalescingRow s r.context.actor.caller r.keys = some old → ids.answer = some id →
      row = incrementMiss s old facts.now →
      answer = Answer.mk r.context.actor.caller id (s.counters.request + 1) facts.now
        r.basis (.lookup r.keys none) →
      Success s facts ids (.lookup r)
        (extend s "lookup-miss-coalesce" r.context.actor.caller
          [auditFor s r.context "lookup" 404 "miss"] [] [row] [] [answer] [] [] [])
        (.answer answer (some row))
  | check {r : Check} {id : String} {answer : Answer} {outcome : String} :
      ids.answer = some id →
      answer = Answer.mk r.context.actor.caller id (s.counters.request + 1) facts.now r.basis
        (.check r.entry r.spec r.input r.output r.accept r.full r.verification) →
      outcome = (if r.verification = .failed then "verification_failed"
        else if r.accept then "accept" else "reject") →
      Success s facts ids (.check r)
        (extend s "check-answer" r.context.actor.caller [auditFor s r.context "check" 200 outcome]
          [] [] [] [answer] [] [r.issuance] []) (.answer answer none)
  | update {u : Update} {old row : Row} : latestRow s u.context.actor.caller u.id = some old →
      row = updateRow s old u facts.now →
      Success s facts ids (.update u)
        (extend s "row-update" u.context.actor.caller
          [auditFor s u.context u.action 200 "row_updated"] [] [row] [] [] [] [] []) (.updated row)
  | admit {a : Admission} {rows : List Row} :
      (a.row = none ∧ rows = [] ∨ ∃ id expected old,
        a.row = some (id, expected) ∧ latestRow s a.context.actor.caller id = some old ∧
        rows = [{ old with
          revision := old.revision + 1
          state := .added
          entry := some a.entry.identity
          reason := none
          attempts := old.attempts ++ a.attempt.toList
          seq := s.counters.change + 1
          updated := facts.now }]) →
      Success s facts ids (.admit a)
        (extend s "admit" a.context.actor.caller [auditFor s a.context "admit" 200 "admitted"]
          [] rows [a.entry] [] [(a.entry.identity, a.receipt)] [] [])
        (.admitted a.entry.identity rows.head?)
  | issue {caller : String} {receipt : Value} :
      Success s facts ids (.issue caller receipt)
        (extend s "issue-reference" caller [] [] [] [] [] [] [receipt] []) .issued
  | failure {r : SemanticFailure} :
      Success s facts ids (.semanticFailure r)
        (extend s "semantic-failure" r.context.actor.caller
          [auditFor s r.context r.route r.status r.outcome] [] [] [] [] [] [] [])
        (.recordedFailure r.status r.outcome)
  | provisionNew {caller : String} {ref : AnyRecordRef} : ref ∉ s.descriptors →
      Success s facts ids (.provision caller ref)
        (extend s "provision" caller [] [] [] [] [] [] [] [ref]) (.provisioned ref)
  | provisionExisting {caller : String} {ref : AnyRecordRef} : ref ∈ s.descriptors →
      Success s facts ids (.provision caller ref) s (.provisioned ref)
  | noop {caller : String} : Success s facts ids (.noop caller) s .noop

end FvapiSpec.Store
