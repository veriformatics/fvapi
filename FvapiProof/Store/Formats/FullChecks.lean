import FvapiProof.Store.Formats.HistoryAt
import FvapiProof.Store.HistModel

namespace FvapiProof.Store.Formats

open FvapiSpec.Store.Formats FvapiSpec.Store FvapiSpec.StoreModel Fvapi.Json

theorem related_lists_exact (relation : Value → Value → Bool) (left right : List Value) :
    Fvapi.Store.relatedLists relation left right = true ↔
      RelatedLists (fun a b => relation a b = true) left right := by
  induction left generalizing right with
  | nil => cases right <;> simp [Fvapi.Store.relatedLists, RelatedLists]
  | cons head rest ih =>
    cases right <;> simp [Fvapi.Store.relatedLists, RelatedLists, ih]

theorem related_lists_map_right {α β γ : Type} (relation : α → γ → Prop) (map : β → γ)
    (left : List α) (right : List β) :
    RelatedLists relation left (right.map map) ↔
      RelatedLists (fun a b => relation a (map b)) left right := by
  induction left generalizing right with
  | nil => cases right <;> simp [RelatedLists]
  | cons head rest ih => cases right <;> simp [RelatedLists, ih]

theorem history_check_exact (state : Fvapi.Store.State) (world : Fvapi.Store.World)
    (locals : ∀ ref payload, world.records ref = some payload →
      Fvapi.Store.PayloadAdmissible ref.kind payload)
    (head : Value) (headLocal : Fvapi.Store.HeadLocal head) (stream : Fvapi.Store.Stream)
    (check : List Value → Bool) :
    (match Fvapi.Store.historyItems? state world head stream with
     | none => false | some items => check items) = true ↔
      ∃ items, HistoryAt (toState state) (Convert.world world) head (toStream stream) items ∧
        check items = true := by
  simp only [← history_items_exact state world locals head headLocal stream]
  cases Fvapi.Store.historyItems? state world head stream <;> simp

theorem row_head_local (payload : Value)
    (valid : Fvapi.Store.PayloadAdmissible .rowRevision payload) :
    Fvapi.Store.HeadLocal (Fvapi.Store.field payload "attempts") := valid.2.1

theorem admission_head_local (payload : Value)
    (valid : Fvapi.Store.PayloadAdmissible .admissionReceipt payload) :
    Fvapi.Store.HeadLocal (Fvapi.Store.field payload "evidence") := valid.2.2.1

theorem cross_record_admission_exact (hash : Fvapi.Store.Hash) (state : Fvapi.Store.State)
    (world : Fvapi.Store.World)
    (locals : ∀ ref payload, world.records ref = some payload →
      Fvapi.Store.PayloadAdmissible ref.kind payload)
    (payload : Value) (valid : Fvapi.Store.PayloadAdmissible .admissionReceipt payload) :
    Fvapi.Store.crossRecord hash state world .admissionReceipt payload = true ↔
      CrossRecord (Convert.hash hash) (toState state) (Convert.world world)
        .admissionReceipt payload := by
  have headLocal := admission_head_local payload valid
  have exactHistory := history_check_exact state world locals
    (Fvapi.Store.field payload "evidence") headLocal
    (.evidence ⟨Fvapi.Store.textAt (Fvapi.Store.field payload "entry") "id",
      Fvapi.Store.numberAt (Fvapi.Store.field payload "entry") "revision"⟩)
    (fun evidence => decide (evidence ≠ []) && Fvapi.Store.relatedLists (fun ref target =>
      Fvapi.Store.recordCheck world ref fun report => decide (
        Fvapi.Store.field report "target" = target ∧
        Fvapi.Store.field report "entry" = Fvapi.Store.field payload "entry" ∧
        Fvapi.Store.field report "challenge" = Fvapi.Store.field payload "challenge" ∧
        Fvapi.Store.field report "profile" = Fvapi.Store.field payload "profile" ∧
        Fvapi.Store.textAt report "caller_id" = Fvapi.Store.textAt payload "caller_id")) evidence
          (Fvapi.Store.arrayAt (Fvapi.Store.field payload "binding") "targets"))
  cases output : Fvapi.Store.historyItems? state world (Fvapi.Store.field payload "evidence")
      (.evidence ⟨Fvapi.Store.textAt (Fvapi.Store.field payload "entry") "id",
        Fvapi.Store.numberAt (Fvapi.Store.field payload "entry") "revision"⟩) <;>
    simpa only [Fvapi.Store.crossRecord, CrossRecord, output, Bool.and_eq_true,
      decide_eq_true_eq, related_lists_exact, record_check_exact, field_equal, text_equal,
      number_equal, array_equal, and_assoc, toStream, toEntryId] using exactHistory

theorem row_attempt_history_exact (state : Fvapi.Store.State) (world : Fvapi.Store.World)
    (locals : ∀ ref payload, world.records ref = some payload →
      Fvapi.Store.PayloadAdmissible ref.kind payload)
    (head : Value) (headLocal : Fvapi.Store.HeadLocal head) (caller id : String)
    (attempts : List Fvapi.Store.Attempt) :
    (match Fvapi.Store.historyItems? state world head (.attempts caller id) with
     | none => false
     | some items => Fvapi.Store.relatedLists (fun item event =>
        Fvapi.Store.recordCheck world item (fun stored => decide (stored = event))) items
          (attempts.map (Fvapi.Store.attemptValue caller id))) = true ↔
      ∃ items, HistoryAt (toState state) (Convert.world world) head (.attempts caller id) items ∧
        RelatedLists (fun item attempt => ∃ stored,
          (Convert.world world).recordAt item = some stored ∧
          stored = attemptValue caller id attempt) items (attempts.map toAttempt) := by
  simp only [history_check_exact state world locals head headLocal,
    related_lists_exact, related_lists_map_right, record_check_exact, decide_eq_true_eq,
    attempt_value_exact, toStream]

theorem meaning_row_exact (state : Fvapi.Store.State) (world : Fvapi.Store.World)
    (locals : ∀ ref payload, world.records ref = some payload →
      Fvapi.Store.PayloadAdmissible ref.kind payload)
    (production : Fvapi.Store.AddressMap) (model : AddressMap)
    (mapping : ∀ logical, model (toLogicalRef logical) = Convert.record (production logical))
    (caller id : String) (revision : Nat) (reference : Fvapi.Store.AnyRecordRef) (payload : Value)
    (headLocal : Fvapi.Store.HeadLocal (Fvapi.Store.field payload "attempts")) :
    Fvapi.Store.meaning state production world (.row caller id revision) reference payload = true ↔
      Meaning (toState state) model (Convert.world world) (.row caller id revision)
        (Convert.record reference) payload := by
  have selected : model (.row caller id revision) =
      Convert.record (production (.row caller id revision)) := mapping (.row caller id revision)
  have revisions : (toState state).revisions = state.revisions.toList.map toRow := rfl
  simp only [Fvapi.Store.meaning, FvapiProof.Store.Hist.any_eq, Meaning,
    selected, bool_guard_exact, record_eq_exact,
    world_records_exact, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq,
    record_kind, kind_expected, Convert.kindBack, revisions, list_exists_map_exact,
    row_value_exact production model mapping, and_assoc, field_equal]
  have itemsExact (items : List Value) :
      Fvapi.Store.historyItems? state world (Fvapi.Store.field payload "attempts")
        (.attempts caller id) = some items ↔
      HistoryAt (toState state) (Convert.world world) (Fvapi.Store.field payload "attempts")
        (.attempts caller id) items := by
    simpa only [toStream] using history_items_exact state world locals
      (Fvapi.Store.field payload "attempts") headLocal (.attempts caller id) items
  simp only [← itemsExact]
  cases output : Fvapi.Store.historyItems? state world
      (Fvapi.Store.field payload "attempts") (.attempts caller id) <;>
    simp [related_lists_exact, related_lists_map_right, record_check_exact,
      attempt_value_exact, toRow]

theorem cross_record_exact (hash : Fvapi.Store.Hash) (state : Fvapi.Store.State)
    (world : Fvapi.Store.World)
    (locals : ∀ ref payload, world.records ref = some payload →
      Fvapi.Store.PayloadAdmissible ref.kind payload)
    (kind : Fvapi.Store.Kind) (payload : Value)
    (valid : Fvapi.Store.PayloadAdmissible kind payload) :
    Fvapi.Store.crossRecord hash state world kind payload = true ↔
      CrossRecord (Convert.hash hash) (toState state) (Convert.world world)
        (Convert.kind kind) payload := by
  cases kind with
  | entryRevision => exact cross_record_entry_exact hash world state (toState state) payload
  | rowOrigin => exact cross_record_origin_exact hash world state (toState state) payload
  | rowRevision => exact cross_record_row_exact hash world state (toState state) payload
  | requestRecord => exact cross_record_request_exact hash world state (toState state) payload
  | answer => exact cross_record_answer_exact hash world state (toState state) payload
  | verificationProfile => exact cross_record_profile_exact hash world state (toState state) payload
  | evidence => exact cross_record_evidence_exact hash world state (toState state) payload
  | admissionReceipt => exact cross_record_admission_exact hash state world locals payload valid
  | deliveryReceipt => exact cross_record_delivery_exact hash world state payload
  | rowAttempt | requestContent | challenge | segment | historyNode | indexChunk |
      indexCheckpoint | generation =>
    simp [Fvapi.Store.crossRecord, CrossRecord, Convert.kind]

theorem meaning_exact (state : Fvapi.Store.State) (world : Fvapi.Store.World)
    (locals : ∀ ref payload, world.records ref = some payload →
      Fvapi.Store.PayloadAdmissible ref.kind payload)
    (production : Fvapi.Store.AddressMap) (model : AddressMap)
    (mapping : ∀ logical, model (toLogicalRef logical) = Convert.record (production logical))
    (logical : Fvapi.Store.LogicalRef) (reference : Fvapi.Store.AnyRecordRef) (payload : Value)
    (valid : Fvapi.Store.PayloadAdmissible reference.kind payload) :
    Fvapi.Store.meaning state production world logical reference payload = true ↔
      Meaning (toState state) model (Convert.world world) (toLogicalRef logical)
        (Convert.record reference) payload := by
  cases logical with
  | entry identity => exact meaning_entry_exact state world production model mapping identity _ _
  | origin caller id =>
    exact meaning_origin_exact state world production model mapping caller id _ _
  | row caller id revision =>
    by_cases rowKind : reference.kind = .rowRevision
    · have rowValid : Fvapi.Store.PayloadAdmissible .rowRevision payload := rowKind ▸ valid
      exact meaning_row_exact state world locals production model mapping caller id revision
        reference payload (row_head_local payload rowValid)
    · simp [Fvapi.Store.meaning, Meaning, toLogicalRef, record_kind, kind_expected,
        Convert.kindBack, rowKind]
  | audit ordinal => exact meaning_audit_exact state world production model mapping ordinal _ _
  | answer caller id =>
    exact meaning_answer_exact state world production model mapping caller id _ _
  | admission identity =>
    exact meaning_admission_exact state world production model mapping identity _ _
  | delivery operation =>
    exact meaning_delivery_exact state world production model mapping operation _ _
  | descriptor original =>
    simpa only [toLogicalRef, model_record] using
      meaning_descriptor_exact state world production model mapping original reference payload

#print axioms cross_record_exact
#print axioms meaning_exact
#print axioms related_lists_exact
#print axioms cross_record_admission_exact
#print axioms meaning_row_exact

end FvapiProof.Store.Formats
