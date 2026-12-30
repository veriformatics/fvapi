import FvapiSpec.Store.Model

/-! Closed command/result relation + ordered guards, allocation + all-or-none batches. -/
namespace FvapiSpec.Store

open Fvapi.Json

def entryIdValid (e : EntryId) : Prop := ScalarDenotes .ident (.str e.id) ∧
  0 < e.revision ∧ e.revision ≤ maxNumber

def commandWellFormed (facts : Facts) : Command → Prop
  | .request ctx intent key => ctx.Valid "request" ∧ intent.Valid ∧
      (∀ k ∈ key, ScalarDenotes .token (.str k)) ∧ facts.now ≤ maxNumber
  | .lookup r => r.context.Valid "lookup" ∧ r.keys.Valid ∧ r.keys.Nonempty ∧
      (∀ e ∈ r.selected, entryIdValid e) ∧
      (r.issuance.isSome = true ↔ r.selected.isSome = true) ∧
      (∀ v ∈ r.issuance, PayloadAdmissible .deliveryReceipt v) ∧ facts.now ≤ maxNumber
  | .check r => r.context.Valid "check" ∧ entryIdValid r.entry ∧
      ScalarDenotes .ident (.str r.spec) ∧ r.input.Valid ∧ r.input.bytes ≤ 65536 ∧
      r.output.Valid ∧ PayloadAdmissible .deliveryReceipt r.issuance ∧ facts.now ≤ maxNumber ∧
      (match r.verification with | .certificate ref => ref.Valid | _ => True)
  | .update u => u.context.Valid u.action ∧ Hex 32 u.id ∧
      u.action ∈ ["claim", "release", "decline", "resolve"] ∧
      0 < u.expected ∧ u.expected ≤ maxNumber ∧ facts.now ≤ maxNumber ∧
      (∀ r ∈ u.resolved, ScalarDenotes .source (.str r.statement)) ∧
      (∀ e ∈ u.entry, entryIdValid e) ∧ (∀ r ∈ u.reason, Between 1 4096 r)
  | .admit a => a.context.Valid "admit" ∧ entryIdValid a.entry.identity ∧
      PayloadAdmissible .entryRevision a.entry.payload ∧
      textAt a.entry.payload "id" = a.entry.identity.id ∧
      numberAt a.entry.payload "revision" = a.entry.identity.revision ∧
      PayloadAdmissible .admissionReceipt a.receipt ∧ a.expected ≤ maxNumber ∧
      (∀ row ∈ a.row, Hex 32 row.1 ∧ 0 < row.2 ∧ row.2 ≤ maxNumber) ∧ facts.now ≤ maxNumber
  | .issue caller receipt => ScalarDenotes .token (.str caller) ∧
      PayloadAdmissible .deliveryReceipt receipt ∧ textAt receipt "caller_id" = caller
  | .semanticFailure r => r.context.Valid r.route ∧ AuditAllowed r.route r.status r.outcome ∧
      r.status ∈ [404, 409] ∧ r.route ∈ ["check", "claim", "release", "decline", "resolve"] ∧
      facts.now ≤ maxNumber
  | .provision caller ref => ScalarDenotes .token (.str caller) ∧ ref.Valid ∧
      ref.kind ∈ [.challenge, .verificationProfile]
  | .noop caller => ScalarDenotes .token (.str caller)

def basisInvalid (s : State) : Command → Prop
  | .lookup r => ¬ (r.basis.ValidAt s ∧ r.expectedCatalog = s.counters.catalog ∧
      r.basis.catalog = r.expectedCatalog)
  | .check r => ¬ (r.basis.ValidAt s ∧ r.expectedCatalog = s.counters.catalog ∧
      r.basis.catalog = r.expectedCatalog)
  | .semanticFailure r => ¬ (r.basis.ValidAt s ∧ r.basis.operation = s.counters.operation ∧
      r.basis.catalog = s.counters.catalog ∧
      r.basis.generation = prefixGeneration s s.counters.operation)
  | _ => False

def BlobMatches (v : Value) (ref : BlobRef) : Prop :=
  textAt v "sha256" = ref.digest.hex ∧ numberAt v "bytes" = ref.bytes

def ActorMatches (actor : Actor) (v : Value) : Prop :=
  textAt v "caller_id" = actor.caller ∧ textAt v "principal" = actor.principal ∧
  textAt v "credential_id" = actor.credential ∧ BlobMatches (field v "scope") actor.scope ∧
  BlobMatches (field v "policy") actor.policy

def CheckOffers (s : State) (r : Check) : Prop :=
  ∀ entry ∈ entryAt s r.entry,
    match r.verification with
    | .certificate certificate => ∃ value,
        arrayAt r.issuance "offered" = [field entry.payload "archive", value] ∧
        BlobMatches value certificate
    | _ => arrayAt r.issuance "offered" = [field entry.payload "archive"]

/-- C06 requires a committed C09 fact; staged descriptors and owner assertions do not qualify. -/
def CommittedChallenge (s : State) (receipt : Value) : Prop :=
  ∃ ref ∈ s.descriptors, ref.kind = .challenge ∧
    textAt (field receipt "challenge") "sha256" = ref.digest.hex ∧
    numberAt (field receipt "challenge") "bytes" = ref.bytes ∧
    ∃ event ∈ s.authority, event.command = "provision" ∧ event.generation ≤ s.generation ∧
      LogicalRef.descriptor ref ∈ event.roots

/-- C07 binds the exact tuple at its serial prestate; later admission cannot justify it. -/
def IssueEntryRetained (s : State) (receipt : Value) : Prop :=
  ∃ entry ∈ s.entries, field receipt "entry" = .obj [
    ("id", .str entry.identity.id), ("revision", .int entry.identity.revision)]

/-- E-A87: only the event of a certified check may offer a certificate without its answer's name. -/
def CertificateNamed (receipt : Value) : Prop :=
  (arrayAt receipt "offered").length = 2 → present receipt "answer"

def callerBindings (s : State) : Command → Prop
  | .request ctx _ _ => ctx.CallerBound
  | .lookup r => r.context.CallerBound ∧ (∀ v ∈ r.issuance, ActorMatches r.context.actor v ∧
        field v "entry" = (match r.selected with
          | some entry => .obj [("id", .str entry.id), ("revision", .int entry.revision)]
          | none => .null) ∧
        ∀ identity ∈ r.selected, ∀ e ∈ entryAt s identity,
          arrayAt v "offered" = [field e.payload "archive"] ∧
          textAt v "terms" = textAt e.payload "terms") ∧
      (∀ identity ∈ r.selected, ∀ e ∈ entryAt s identity, keyMatches r.keys e)
  | .check r => r.context.CallerBound ∧ ActorMatches r.context.actor r.issuance ∧
      CheckOffers s r ∧
      field r.issuance "entry" = .obj [("id", .str r.entry.id), ("revision", .int
        r.entry.revision)] ∧
      textAt (field r.context.content "body") "sha256" = r.input.digest.hex ∧
      numberAt (field r.context.content "body") "bytes" = r.input.bytes ∧
      (∀ e ∈ entryAt s r.entry, present e.payload "checker" ∧
        textAt (field e.payload "checker") "spec_id" = r.spec)
  | .update u => u.context.CallerBound
  | .admit a => a.context.CallerBound ∧ CommittedChallenge s a.receipt ∧
      textAt a.entry.payload "caller_id" = a.context.actor.caller ∧
      textAt a.receipt "caller_id" = a.context.actor.caller ∧
      field a.entry.payload "subject" = field (field a.receipt "binding") "subject" ∧
      field a.entry.payload "targets" = field (field a.receipt "binding") "targets" ∧
      field a.entry.payload "archive" = field (field a.receipt "binding") "archive" ∧
      numberAt a.entry.payload "unpacked_bytes" =
        numberAt (field a.receipt "binding") "unpacked_bytes"
  | .semanticFailure r => r.context.CallerBound
  | .issue _ receipt => IssueEntryRetained s receipt ∧ CertificateNamed receipt
  | .provision caller _ => caller = s.founder
  | _ => True

def ownerAllowed (policy : OwnerPolicy) (s : State) : Command → Prop
  | .lookup r => policy.lookup s r
  | .check r => policy.check s r
  | .update u => ∀ old ∈ latestRow s u.context.actor.caller u.id, policy.workflow s old u
  | .admit a => policy.admission s a
  | .issue caller receipt => policy.issuance s caller receipt
  | .semanticFailure r => policy.semanticFailure s r
  | .provision _ ref => policy.provision s ref
  | _ => True

def requestReplay (s : State) (ctx : Context) (key : Option String) : Option Origin :=
  key.bind fun k => idempotentOrigin s ctx.actor.caller k

def needsRow (s : State) : Command → Bool
  | .request ctx _ key => (requestReplay s ctx key).isNone
  | .lookup r => r.selected.isNone &&
      (coalescingRow s r.context.actor.caller r.keys).isNone
  | _ => false

def needsAnswer : Command → Bool
  | .lookup _ | .check _ => true | _ => false

def allocatedIds (s : State) : List String := rowIds s ++ answerIds s

inductive Allocations (s : State) (c : Command) (facts : Facts) :
    Except AllocationError Selection → Prop
  | none : needsRow s c = false → needsAnswer c = false →
      Allocations s c facts (.ok ⟨none, none, facts.entropy⟩)
  | row {id : String} {rest : List Entropy} : needsRow s c = true → needsAnswer c = false →
      Allocate (allocatedIds s) 8 facts.entropy (.ok id) rest →
      Allocations s c facts (.ok ⟨some id, none, rest⟩)
  | answer {id : String} {rest : List Entropy} : needsRow s c = false → needsAnswer c = true →
      Allocate (allocatedIds s) 8 facts.entropy (.ok id) rest →
      Allocations s c facts (.ok ⟨none, some id, rest⟩)
  | both {row answer : String} {rest remaining : List Entropy} :
      needsRow s c = true → needsAnswer c = true →
      Allocate (allocatedIds s) 8 facts.entropy (.ok row) rest →
      Allocate (row :: allocatedIds s) 8 rest (.ok answer) remaining →
      Allocations s c facts (.ok ⟨some row, some answer, remaining⟩)
  | firstFailure {err : AllocationError} {rest : List Entropy} :
      (needsRow s c = true ∨ needsAnswer c = true) →
      Allocate (allocatedIds s) 8 facts.entropy (.error err) rest →
      Allocations s c facts (.error err)
  | secondFailure {row : String} {err : AllocationError} {rest remaining : List Entropy} :
      needsRow s c = true → needsAnswer c = true →
      Allocate (allocatedIds s) 8 facts.entropy (.ok row) rest →
      Allocate (row :: allocatedIds s) 8 rest (.error err) remaining →
      Allocations s c facts (.error err)

def AttemptAppend (old : Row) (next : Attempt) : Prop := AttemptEvolution old.attempts next

/-- U4 owns uniqueness even under the dev allow-all owner policy. -/
abbrev OpenBindingPreserved (s : State) (old : Row) (u : Update) : Prop :=
  (currentRows s).all (fun other =>
    if old.origin.kind == .miss && (u.state == .queued || u.state == .beingProved) &&
      other.caller == old.caller && other.origin.kind == .miss &&
      other.origin.keys == old.origin.keys && (other.state == .queued || other.state ==
        .beingProved)
    then other.id == old.id else true) = true

def UpdateStructure (s : State) (facts : Facts) (old : Row) (u : Update) : Prop :=
  OpenBindingPreserved s old u ∧
  (old.resolved.isSome = true → u.resolved = old.resolved) ∧
  (old.origin.kind = .request → u.resolved = none) ∧
  (∀ a ∈ u.attempt, AttemptAppend old a) ∧
  (∀ r ∈ u.resolved, old.resolved = none → r.request = s.counters.request + 1) ∧
  (old.state ≠ u.state ∨ old.resolved ≠ u.resolved ∨ old.entry ≠ u.entry ∨
    old.reason ≠ u.reason ∨ u.attempt.isSome = true) ∧
  (updateRow s old u facts.now).Shape ∧
  (u.action = "resolve" → old.resolved = none)

def commandStructure (s : State) (facts : Facts) : Command → Prop
  | .request ctx _ key => (requestReplay s ctx key).isNone → ctx.received ≤ facts.now
  | .lookup r => r.context.received ≤ facts.now ∧
      (∀ old ∈ coalescingRow s r.context.actor.caller r.keys,
        old.origin.created ≤ facts.now)
  | .check r => r.context.received ≤ facts.now
  | .update u => u.context.received ≤ facts.now ∧
      ∀ old ∈ latestRow s u.context.actor.caller u.id, UpdateStructure s facts old u
  | .admit a => a.context.received ≤ facts.now ∧
      numberAt a.entry.payload "admitted_ms" = facts.now ∧
      numberAt a.receipt "at_ms" = facts.now ∧
      field a.receipt "entry" = .obj [("id", .str a.entry.identity.id),
        ("revision", .int a.entry.identity.revision)] ∧
      (∀ row ∈ a.row, ∀ old ∈ latestRow s a.context.actor.caller row.1,
        (∀ attempt ∈ a.attempt, AttemptAppend old attempt) ∧
        ({ old with
          revision := old.revision + 1
          state := .added
          entry := some a.entry.identity
          reason := none
          attempts := old.attempts ++ a.attempt.toList
          seq := s.counters.change + 1
          updated := facts.now } : Row).Shape)
  | _ => True

def counterPairs (s : State) : List (String × Nat) :=
  [("operation", s.counters.operation), ("request", s.counters.request),
   ("answer", s.counters.answer), ("change", s.counters.change), ("catalog", s.counters.catalog)]

def OverflowField (s : State) (field : String) : Prop :=
  (∃ n, (field, n) ∈ counterPairs s ∧ maxNumber < n) ∨
  (∃ r ∈ s.revisions, (field = "row_revision" ∧ maxNumber < r.revision) ∨
    (field = "miss_count" ∧ maxNumber < r.count) ∨
    (field = "attempt_event" ∧ maxNumber < r.attempts.length) ∨
    (field = "attempt_number" ∧ maxNumber < attemptCount r.attempts) ∨
    (∃ a ∈ r.attempts, field = "attempt_version" ∧ maxNumber < a.version))

/-- Violations are independent predicates; FirstFailure fixes precedence without IO. -/
inductive Fails (policy : OwnerPolicy) (s : State) (c : Command) (facts : Facts) : Error → Prop
  | invalid : ¬ commandWellFormed facts c ∨ ¬ commandStructure s facts c →
      Fails policy s c facts .invalid
  | binding : ¬ callerBindings s c → Fails policy s c facts .callerReference
  | basis : basisInvalid s c → Fails policy s c facts .staleBasis
  | missingLookup {r : Lookup} {e : EntryId} : c = .lookup r → r.selected = some e →
      entryAt s e = none → Fails policy s c facts .missingEntry
  | missingCheck {r : Check} : c = .check r → entryAt s r.entry = none →
      Fails policy s c facts .missingEntry
  | missingRow {u : Update} : c = .update u →
      latestRow s u.context.actor.caller u.id = none → Fails policy s c facts .missingRow
  | missingAdmissionRow {a : Admission} {id : String} {rev : Nat} : c = .admit a →
      a.row = some (id, rev) → latestRow s a.context.actor.caller id = none →
      Fails policy s c facts .missingRow
  | rowCAS {u : Update} {old : Row} : c = .update u →
      latestRow s u.context.actor.caller u.id = some old → old.revision ≠ u.expected →
      Fails policy s c facts .revisionConflict
  | entryCAS {a : Admission} : c = .admit a →
      (latestEntryRevision s a.entry.identity.id ≠ a.expected ∨
       (a.expected < maxNumber ∧ entryAt s a.entry.identity = none ∧
         a.entry.identity.revision ≠ a.expected + 1)) →
      Fails policy s c facts .revisionConflict
  | admissionRowCAS {a : Admission} {id : String} {rev : Nat} {old : Row} : c = .admit a →
      a.row = some (id, rev) → latestRow s a.context.actor.caller id = some old →
      old.revision ≠ rev → Fails policy s c facts .revisionConflict
  | duplicateEntry {a : Admission} {e : Entry} : c = .admit a → a.expected < maxNumber →
      entryAt s a.entry.identity = some e → Fails policy s c facts .duplicate
  | entryExhausted {a : Admission} : c = .admit a → a.expected = maxNumber →
      Fails policy s c facts (.overflow "entry_revision")
  | duplicateReceipt {caller : String} {receipt : Value} {n : Nat} : c = .issue caller receipt →
      (n, receipt) ∈ s.deliveries → Fails policy s c facts .duplicate
  | intent {ctx : Context} {intent : Intent} {key : String} {origin : Origin} :
      c = .request ctx intent (some key) → idempotentOrigin s ctx.actor.caller key = some origin →
      origin.intent ≠ some intent → Fails policy s c facts .idempotencyMismatch
  | owner : ¬ ownerAllowed policy s c → Fails policy s c facts .ownerRejected
  | entropy : Allocations s c facts (.error .entropyUnavailable) →
      Fails policy s c facts .entropyUnavailable
  | collision : Allocations s c facts (.error .collisionExhausted) →
      Fails policy s c facts .collisionExhausted
  | overflow {ids : Selection} {next : State} {result : Result} {name : String} :
      Allocations s c facts (.ok ids) → Success s facts ids c next result → OverflowField next
        name →
      Fails policy s c facts (.overflow name)

def errorOrder (e : Error) : Nat :=
  match e with
  | .missingRow => 31 | .duplicate => 41 | .collisionExhausted => 71
  | .overflow field => 80 + (["operation", "request", "answer", "change", "catalog",
      "entry_revision", "row_revision", "miss_count", "attempt_event", "attempt_number",
        "attempt_version"].idxOf field)
  | _ => errorRank e * 10

def FirstFailure (policy : OwnerPolicy) (s : State) (c : Command) (f : Facts) (e : Error) : Prop :=
  Fails policy s c f e ∧ ∀ other, Fails policy s c f other → errorOrder e ≤ errorOrder other

inductive Apply (policy : OwnerPolicy) (s : State) (c : Command) (f : Facts) :
    State → Except Error Result → Prop
  | rejected {e : Error} : FirstFailure policy s c f e → Apply policy s c f s (.error e)
  | accepted {ids : Selection} {next : State} {result : Result} :
      (∀ e, ¬ Fails policy s c f e) → Allocations s c f (.ok ids) →
      Success s f ids c next result → Apply policy s c f next (.ok result)

inductive Serial (policy : OwnerPolicy) :
    State → List (Command × Facts) → State → List (Except Error Result) → Prop
  | nil {s : State} : Serial policy s [] s []
  | cons {s next final : State} {c : Command} {f : Facts} {rest : List (Command × Facts)}
      {result : Except Error Result} {results : List (Except Error Result)} :
      Apply policy s c f next result → Serial policy next rest final results →
      Serial policy s ((c, f) :: rest) final (result :: results)

def abortSuccesses (results : List (Except Error Result)) : List (Except Error Result) :=
  results.map fun r => match r with
    | .ok _ => .error (.overflow "generation")
    | .error e => .error e

inductive Batch (policy : OwnerPolicy) (s : State) (commands : List (Command × Facts)) :
    State → List (Except Error Result) → Prop
  | noEffects {next : State} {results : List (Except Error Result)} :
      Serial policy s commands next results → next.counters.operation = s.counters.operation →
      Batch policy s commands s results
  | publish {next : State} {results : List (Except Error Result)} :
      Serial policy s commands next results → s.counters.operation < next.counters.operation →
      s.generation < maxNumber →
      Batch policy s commands { next with generation := s.generation + 1 } results
  | exhausted {next : State} {results : List (Except Error Result)} :
      Serial policy s commands next results → s.counters.operation < next.counters.operation →
      s.generation = maxNumber → Batch policy s commands s (abortSuccesses results)

end FvapiSpec.Store
