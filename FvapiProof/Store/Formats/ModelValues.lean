import FvapiSpec.StoreModel
import FvapiProof.Store.Formats.CrossRecord
import FvapiProof.Store.HistModel

namespace FvapiProof.Store.Formats

open FvapiSpec.Store.Formats FvapiSpec.Store FvapiSpec.StoreModel Fvapi.Json

@[simp] theorem model_kind (kind : Fvapi.Store.Kind) : toKind kind = Convert.kind kind := by
  cases kind <;> rfl

@[simp] theorem model_digest (value : Fvapi.Store.Digest) :
    toDigest value = Convert.digest value := rfl

@[simp] theorem model_blob (value : Fvapi.Store.BlobRef) :
    toBlobRef value = Convert.blob value := rfl

@[simp] theorem model_record (value : Fvapi.Store.AnyRecordRef) :
    toAnyRecordRef value = Convert.record value := by
  simp only [toAnyRecordRef, Convert.record, model_kind]
  rfl

@[simp] theorem blob_value_exact (value : Fvapi.Store.BlobRef) :
    blobValue (Convert.blob value) = Fvapi.Store.blobValue value := rfl

@[simp] theorem ref_value_exact (value : Fvapi.Store.AnyRecordRef) :
    refValue (Convert.record value) = Fvapi.Store.refValue value := by
  simp only [refValue, Fvapi.Store.refValue, Convert.record, kind_name]
  rfl

@[simp] theorem entry_value_exact (value : Fvapi.Store.EntryId) :
    entryValue (toEntryId value) = Fvapi.Store.entryValue value := rfl

@[simp] theorem keys_value_exact (value : Fvapi.Store.Keys) :
    keysValue (toKeys value) = Fvapi.Store.keysValue value := rfl

@[simp] theorem basis_value_exact (value : Fvapi.Store.Basis) :
    basisValue (toBasis value) = Fvapi.Store.basisValue value := rfl

@[simp] theorem row_state_name_exact (value : Fvapi.Store.RowState) :
    rowStateName (toRowState value) = Fvapi.Store.rowStateName value := by cases value <;> rfl

@[simp] theorem attempt_state_name_exact (value : Fvapi.Store.AttemptState) :
    attemptStateName (toAttemptState value) = Fvapi.Store.attemptStateName value := by
  cases value <;> rfl

@[simp] theorem attempt_value_exact (caller row : String) (value : Fvapi.Store.Attempt) :
    attemptValue caller row (toAttempt value) = Fvapi.Store.attemptValue caller row value := by
  simp only [attemptValue, Fvapi.Store.attemptValue, toAttempt, attempt_state_name_exact]
  rfl

@[simp] theorem verification_value_exact (value : Fvapi.Store.CheckVerification) :
    verificationValue (toCheckVerification value) = Fvapi.Store.verificationValue value := by
  cases value <;> simp only [verificationValue, Fvapi.Store.verificationValue,
    toCheckVerification, model_blob, blob_value_exact]
  all_goals rfl

@[simp] theorem answer_result_value_exact (value : Fvapi.Store.AnswerResult) :
    answerResultValue (toAnswerResult value) = Fvapi.Store.answerResultValue value := by
  cases value with
  | lookup keys entry =>
    cases entry <;> simp only [answerResultValue, Fvapi.Store.answerResultValue,
      toAnswerResult, Option.map_none, Option.map_some, keys_value_exact]
    all_goals rfl
  | check entry spec input output accept full verification =>
    simp only [answerResultValue, Fvapi.Store.answerResultValue, toAnswerResult,
      entry_value_exact, model_blob, blob_value_exact, verification_value_exact]
    rfl

theorem entry_id_beq (left right : Fvapi.Store.EntryId) :
    (toEntryId left == toEntryId right) = (left == right) := by
  change decide (toEntryId left = toEntryId right) = decide (left = right)
  by_cases same : left = right
  · subst right
    simp
  · have different : toEntryId left ≠ toEntryId right := by
      intro equality
      apply same
      simpa only [entryIdRoundTrip] using congrArg fromEntryId equality
    simp [same, different]

theorem entry_at_exact (state : Fvapi.Store.State) (identity : Fvapi.Store.EntryId) :
    (Fvapi.Store.entryAt state identity).map toEntry =
      entryAt (toState state) (toEntryId identity) := by
  unfold Fvapi.Store.entryAt entryAt
  simp only [chron_eq, toState, FvapiProof.Store.Hist.find?_eq]
  rw [List.find?_map]
  simp only [Function.comp_def, toEntry, entry_id_beq]

@[simp] theorem attempt_count_exact (values : Fvapi.Store.Hist Fvapi.Store.Attempt) :
    attemptCount (values.toList.map toAttempt) = Fvapi.Store.attemptCount values := by
  simp only [attemptCount, FvapiProof.Store.TierB.attemptCount_listMeaning, List.map_map,
    Function.comp_def, toAttempt]

theorem origin_value_exact (production : Fvapi.Store.AddressMap) (model : AddressMap)
    (mapping : ∀ ref, model (toLogicalRef ref) = Convert.record (production ref))
    (value : Fvapi.Store.Origin) :
    originValue model (toOrigin value) = Fvapi.Store.originValue production value := by
  have auditAt (ordinal : Nat) : model (.audit ordinal) =
      Convert.record (production (.audit ordinal)) := mapping (.audit ordinal)
  cases value with
  | mk caller id kind keys intent key created request =>
    cases kind <;> cases intent <;>
      simp [originValue, Fvapi.Store.originValue, toOrigin, toOriginKind, toIntent,
        optionalValue, Fvapi.Store.optionalValue, auditAt]
    all_goals rfl

theorem audit_value_exact (reference : Fvapi.Store.AnyRecordRef) (value : Fvapi.Store.Audit) :
    auditValue (Convert.record reference) (toAudit value) =
      Fvapi.Store.auditValue reference value := by
  simp only [auditValue, Fvapi.Store.auditValue, toAudit, toContext, toActor,
    model_blob, blob_value_exact, ref_value_exact]
  rfl

theorem answer_value_exact (production : Fvapi.Store.AddressMap) (model : AddressMap)
    (mapping : ∀ ref, model (toLogicalRef ref) = Convert.record (production ref))
    (value : Fvapi.Store.Answer) :
    answerValue model (toAnswer value) = Fvapi.Store.answerValue production value := by
  have auditAt (ordinal : Nat) : model (.audit ordinal) =
      Convert.record (production (.audit ordinal)) := mapping (.audit ordinal)
  simp only [answerValue, Fvapi.Store.answerValue, toAnswer, auditAt,
    ref_value_exact, basis_value_exact, answer_result_value_exact]
  rfl

theorem row_value_exact (production : Fvapi.Store.AddressMap) (model : AddressMap)
    (mapping : ∀ ref, model (toLogicalRef ref) = Convert.record (production ref))
    (head : Value) (value : Fvapi.Store.Row) :
    rowValue model head (toRow value) = Fvapi.Store.rowValue production head value := by
  have auditAt (ordinal : Nat) : model (.audit ordinal) =
      Convert.record (production (.audit ordinal)) := mapping (.audit ordinal)
  have originAt (caller id : String) : model (.origin caller id) =
      Convert.record (production (.origin caller id)) := mapping (.origin caller id)
  cases resolvedAt : value.resolved <;> cases entryAt : value.entry <;>
    simp [rowValue, Fvapi.Store.rowValue, toRow, resolvedAt, entryAt, toResolved,
      optionalValue, Fvapi.Store.optionalValue, originAt, auditAt]
  all_goals rfl

@[simp] theorem root_member_exact (value : Fvapi.Store.LogicalRef) :
    rootMember (toLogicalRef value) = Fvapi.Store.rootMember value := by cases value <;> rfl

theorem event_value_exact (production : Fvapi.Store.AddressMap) (model : AddressMap)
    (mapping : ∀ ref, model (toLogicalRef ref) = Convert.record (production ref))
    (value : Fvapi.Store.Event) :
    eventValue model (toEvent value) = Fvapi.Store.eventValue production value := by
  simp only [eventValue, Fvapi.Store.eventValue, toEvent, List.map_map, Function.comp_def,
    root_member_exact, mapping, ref_value_exact]
  rfl

theorem entries_exists_exact (state : Fvapi.Store.State) (predicate : Entry → Prop) :
    (∃ entry ∈ (toState state).entries, predicate entry) ↔
      ∃ entry ∈ state.entries, predicate (toEntry entry) := by
  change (∃ entry ∈ state.entries.toList.map toEntry, predicate entry) ↔ _
  simp only [List.mem_map, FvapiProof.Store.Hist.mem_toList]
  constructor
  · rintro ⟨entry, ⟨original, found, rfl⟩, valid⟩
    exact ⟨original, found, valid⟩
  · rintro ⟨original, found, valid⟩
    exact ⟨toEntry original, ⟨original, found, rfl⟩, valid⟩

#print axioms origin_value_exact
#print axioms audit_value_exact
#print axioms answer_value_exact
#print axioms row_value_exact
#print axioms event_value_exact

end FvapiProof.Store.Formats
