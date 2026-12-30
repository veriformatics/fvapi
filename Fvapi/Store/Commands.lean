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

def BlobMatches (v : Value) (ref : BlobRef) : Prop :=
  textAt v "sha256" = ref.digest.hex ∧ numberAt v "bytes" = ref.bytes

/-- E-A87: only the event of a certified check may offer a certificate without its answer's name. -/
def CertificateNamed (receipt : Value) : Prop :=
  (arrayAt receipt "offered").length = 2 → present receipt "answer"

instance certificateNamedDecidable (receipt : Value) : Decidable (CertificateNamed receipt) := by
  unfold CertificateNamed
  infer_instance

def ActorMatches (actor : Actor) (v : Value) : Prop :=
  textAt v "caller_id" = actor.caller ∧ textAt v "principal" = actor.principal ∧
  textAt v "credential_id" = actor.credential ∧ BlobMatches (field v "scope") actor.scope ∧
  BlobMatches (field v "policy") actor.policy

def rootsHaveDelivery (roots : List LogicalRef) (operation : Nat) : Bool :=
  roots.any fun root => match root with | .delivery o => o == operation | _ => false

def rootsHaveAudit (roots : List LogicalRef) (ordinal : Nat) : Bool :=
  roots.any fun root => match root with | .audit o => o == ordinal | _ => false

def rootsHaveAnswer (roots : List LogicalRef) (caller id : String) : Bool :=
  roots.any fun root => match root with | .answer c i => c == caller && i == id | _ => false

def needsAnswer : Command → Bool
  | .lookup _ | .check _ => true | _ => false

def counterPairs (s : State) : List (String × Nat) :=
  [("operation", s.counters.operation), ("request", s.counters.request),
   ("answer", s.counters.answer), ("change", s.counters.change), ("catalog", s.counters.catalog)]

instance entryIdValidDecidable (e : EntryId) : Decidable (entryIdValid e) := by
  unfold entryIdValid
  infer_instance
instance commandWellFormedDecidable (f : Facts) (c : Command) :
    Decidable (commandWellFormed f c) := by
  cases c <;> simp only [commandWellFormed]
  all_goals repeat' first | infer_instance | split

instance blobMatchesDecidable (v : Value) (ref : BlobRef) : Decidable (BlobMatches v ref) := by
  unfold BlobMatches
  infer_instance
instance actorMatchesDecidable (actor : Actor) (v : Value) : Decidable (ActorMatches actor v) := by
  unfold ActorMatches
  infer_instance

end Fvapi.Store
