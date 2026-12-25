import Fvapi.Store.Model

/-! Closed command/result relation + ordered guards, allocation + all-or-none batches. -/
namespace Fvapi.Store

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
        BlobMatches value certificate ∧ present r.issuance "answer"
    | _ => arrayAt r.issuance "offered" = [field entry.payload "archive"]

/-! Root membership without building the `LogicalRef`: the derived `∈` built one ref per scanned
root list (Tier B M4 f3a: `CommittedChallenge` one per provision event; `deliveryEventsExact` one
per (event, delivery) and per (event, audit | answer) pair, 64·n² B per call at n deliveries). -/

def rootsHaveDescriptor (roots : List LogicalRef) (ref : AnyRecordRef) : Bool :=
  roots.any fun root => match root with | .descriptor r => r == ref | _ => false

def rootsHaveDelivery (roots : List LogicalRef) (operation : Nat) : Bool :=
  roots.any fun root => match root with | .delivery o => o == operation | _ => false

def rootsHaveAudit (roots : List LogicalRef) (ordinal : Nat) : Bool :=
  roots.any fun root => match root with | .audit o => o == ordinal | _ => false

def rootsHaveAnswer (roots : List LogicalRef) (caller id : String) : Bool :=
  roots.any fun root => match root with | .answer c i => c == caller && i == id | _ => false

theorem rootsHaveDescriptor_iff (roots : List LogicalRef) (ref : AnyRecordRef) :
    rootsHaveDescriptor roots ref = true ↔ LogicalRef.descriptor ref ∈ roots := by
  simp only [rootsHaveDescriptor, List.any_eq_true]
  constructor
  · rintro ⟨root, mem, h⟩
    cases root <;> simp_all
  · intro mem
    exact ⟨_, mem, by simp⟩

theorem rootsHaveDelivery_iff (roots : List LogicalRef) (operation : Nat) :
    rootsHaveDelivery roots operation = true ↔ LogicalRef.delivery operation ∈ roots := by
  simp only [rootsHaveDelivery, List.any_eq_true]
  constructor
  · rintro ⟨root, mem, h⟩
    cases root <;> simp_all
  · intro mem
    exact ⟨_, mem, by simp⟩

theorem rootsHaveAudit_iff (roots : List LogicalRef) (ordinal : Nat) :
    rootsHaveAudit roots ordinal = true ↔ LogicalRef.audit ordinal ∈ roots := by
  simp only [rootsHaveAudit, List.any_eq_true]
  constructor
  · rintro ⟨root, mem, h⟩
    cases root <;> simp_all
  · intro mem
    exact ⟨_, mem, by simp⟩

theorem rootsHaveAnswer_iff (roots : List LogicalRef) (caller id : String) :
    rootsHaveAnswer roots caller id = true ↔ LogicalRef.answer caller id ∈ roots := by
  simp only [rootsHaveAnswer, List.any_eq_true]
  constructor
  · rintro ⟨root, mem, h⟩
    cases root <;> simp_all
  · intro mem
    exact ⟨_, mem, by simp⟩

/-- C06 requires a committed C09 fact; staged descriptors and owner assertions do not qualify. -/
def CommittedChallenge (s : State) (receipt : Value) : Prop :=
  ∃ ref ∈ s.descriptors, ref.kind = .challenge ∧
    textAt (field receipt "challenge") "sha256" = ref.digest.hex ∧
    numberAt (field receipt "challenge") "bytes" = ref.bytes ∧
    ∃ event ∈ s.authority, event.command = "provision" ∧ event.generation ≤ s.generation ∧
      LogicalRef.descriptor ref ∈ event.roots

instance committedChallengeDecidable (s : State) (receipt : Value) :
    Decidable (CommittedChallenge s receipt) := by
  unfold CommittedChallenge
  infer_instance

/-- The receipt's challenge fields read once + root membership in place: the derived decision
re-read them per descriptor and built a `LogicalRef.descriptor` per provision event (Tier B M4
f3a). -/
def committedChallengeFast (s : State) (receipt : Value) : Bool :=
  let challenge := field receipt "challenge"
  let sha := textAt challenge "sha256"
  let bytes := numberAt challenge "bytes"
  s.descriptors.any fun ref => ref.kind == .challenge && sha == ref.digest.hex &&
    bytes == ref.bytes && s.authority.any fun event => event.command == "provision" &&
      decide (event.generation ≤ s.generation) && rootsHaveDescriptor event.roots ref

def committedChallengeDecidableFast (s : State) (receipt : Value) :
    Decidable (CommittedChallenge s receipt) :=
  decidable_of_iff (committedChallengeFast s receipt = true) (by
    simp only [committedChallengeFast, CommittedChallenge, Hist.any, List.any_eq_true,
      Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, rootsHaveDescriptor_iff, and_assoc]
    rfl)

@[csimp] theorem committedChallengeDecidable_eq_fast :
    @committedChallengeDecidable = @committedChallengeDecidableFast := by
  funext s receipt
  exact Subsingleton.elim _ _

/-- C07 binds the exact tuple at its serial prestate; later admission cannot justify it. -/
def IssueEntryRetained (s : State) (receipt : Value) : Prop :=
  ∃ entry ∈ s.entries, field receipt "entry" = .obj [
    ("id", .str entry.identity.id), ("revision", .int entry.identity.revision)]

instance issueEntryRetainedDecidable (s : State) (receipt : Value) :
    Decidable (IssueEntryRetained s receipt) := by
  unfold IssueEntryRetained
  infer_instance

/-- `v = .obj [("id", .str identity.id), ("revision", .int identity.revision)]`, compared in
place. -/
def entryValueMatches (v : Value) (identity : EntryId) : Bool :=
  match v with
  | .obj [("id", .str id), ("revision", .int revision)] =>
    id == identity.id && revision == (identity.revision : Int)
  | _ => false

theorem entryValueMatches_iff (v : Value) (identity : EntryId) :
    entryValueMatches v identity = true ↔
      v = .obj [("id", .str identity.id), ("revision", .int identity.revision)] := by
  constructor
  · intro h
    unfold entryValueMatches at h
    split at h
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    · cases h
  · rintro rfl
    simp [entryValueMatches]

/-- The receipt's entry field read once + one scan of the entries' identities: the derived decision
built that field's `.obj` per OLD entry (Tier B M4 f3a, `IssueEntryRetained`). -/
def issueEntryRetainedFast (s : State) (receipt : Value) : Bool :=
  let expected := field receipt "entry"
  s.entries.any fun entry => entryValueMatches expected entry.identity

def issueEntryRetainedDecidableFast (s : State) (receipt : Value) :
    Decidable (IssueEntryRetained s receipt) :=
  decidable_of_iff (issueEntryRetainedFast s receipt = true) (by
    simp only [issueEntryRetainedFast, IssueEntryRetained, Hist.any, List.any_eq_true,
      entryValueMatches_iff]
    rfl)

@[csimp] theorem issueEntryRetainedDecidable_eq_fast :
    @issueEntryRetainedDecidable = @issueEntryRetainedDecidableFast := by
  funext s receipt
  exact Subsingleton.elim _ _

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
      field r.issuance "entry" = .obj [("id", .str r.entry.id),
        ("revision", .int r.entry.revision)] ∧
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
  | .issue _ receipt => IssueEntryRetained s receipt
  | .provision caller _ => caller = s.founder
  | _ => True

def ownerAllowed (policy : OwnerPolicy) (s : State) : Command → Prop
  | .lookup r => policy.lookup s r = true
  | .check r => policy.check s r = true
  | .update u => ∀ old ∈ latestRow s u.context.actor.caller u.id, policy.workflow s old u = true
  | .admit a => policy.admission s a = true
  | .issue caller receipt => policy.issuance s caller receipt = true
  | .semanticFailure r => policy.semanticFailure s r = true
  | .provision _ ref => policy.provision s ref = true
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

/-- `(allocatedIds s).contains id` without building the id list. -/
def allocatedHas (s : State) (id : String) : Bool :=
  s.origins.any (fun o => o.id == id) || s.answers.any (fun a => a.id == id)

def AttemptAppend (old : Row) (next : Attempt) : Prop := AttemptEvolution old.attempts next

/-- U4 owns uniqueness even under the dev allow-all owner policy. -/
abbrev OpenBindingPreserved (s : State) (old : Row) (u : Update) : Prop :=
  s.revisions.all (fun other =>
    if !(rowIsCurrent s other) then true else
    if old.origin.kind == .miss && (u.state == .queued || u.state == .beingProved) &&
      other.caller == old.caller && other.origin.kind == .miss &&
      other.origin.keys == old.origin.keys &&
      (other.state == .queued || other.state == .beingProved)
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

instance entryIdValidDecidable (e : EntryId) : Decidable (entryIdValid e) := by
  unfold entryIdValid
  infer_instance
instance commandWellFormedDecidable (f : Facts) (c : Command) :
    Decidable (commandWellFormed f c) := by
  cases c <;> simp only [commandWellFormed]
  all_goals repeat' first | infer_instance | split
instance basisInvalidDecidable (s : State) (c : Command) : Decidable (basisInvalid s c) := by
  cases c <;> simp only [basisInvalid] <;> infer_instance
instance blobMatchesDecidable (v : Value) (ref : BlobRef) : Decidable (BlobMatches v ref) := by
  unfold BlobMatches
  infer_instance
instance actorMatchesDecidable (actor : Actor) (v : Value) : Decidable (ActorMatches actor v) := by
  unfold ActorMatches
  infer_instance
instance checkOffersDecidable (s : State) (r : Check) : Decidable (CheckOffers s r) := by
  unfold CheckOffers
  letI (e : Entry) : Decidable (match r.verification with
    | .certificate certificate => ∃ value,
        arrayAt r.issuance "offered" = [field e.payload "archive", value] ∧
          BlobMatches value certificate ∧ present r.issuance "answer"
    | _ => arrayAt r.issuance "offered" = [field e.payload "archive"]) := by
    cases r.verification <;> simp only
    · exact decidable_of_iff
        (arrayAt r.issuance "offered" = [field e.payload "archive",
          (arrayAt r.issuance "offered")[1]?.getD .null] ∧
          BlobMatches ((arrayAt r.issuance "offered")[1]?.getD .null) _ ∧
          present r.issuance "answer") (by
            constructor
            · intro h
              exact ⟨_, h⟩
            · rintro ⟨value, equal, binding, present⟩
              simpa only [equal, List.getElem?_cons_succ, List.getElem?_cons_zero,
                Option.getD_some] using And.intro equal (And.intro binding present))
    · infer_instance
    · infer_instance
  infer_instance
instance callerBindingsDecidable (s : State) (c : Command) : Decidable (callerBindings s c) := by
  cases c <;> simp only [callerBindings] <;> infer_instance
instance ownerAllowedDecidable (p : OwnerPolicy) (s : State) (c : Command) :
    Decidable (ownerAllowed p s c) := by
  cases c <;> simp only [ownerAllowed] <;> infer_instance
instance openBindingPreservedDecidable (s : State) (old : Row) (u : Update) :
    Decidable (OpenBindingPreserved s old u) := by
  unfold OpenBindingPreserved
  infer_instance
instance attemptAppendDecidable (old : Row) (next : Attempt) :
    Decidable (AttemptAppend old next) := by
  unfold AttemptAppend
  infer_instance
instance updateStructureDecidable (s : State) (f : Facts) (old : Row) (u : Update) :
    Decidable (UpdateStructure s f old u) := by
  unfold UpdateStructure
  infer_instance
instance commandStructureDecidable (s : State) (f : Facts) (c : Command) :
    Decidable (commandStructure s f c) := by
  cases c <;> simp only [commandStructure] <;> infer_instance

end Fvapi.Store
