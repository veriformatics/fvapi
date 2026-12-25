import FvapiProof.Store.Formats.Delivery
import FvapiProof.Store.HistModel

namespace FvapiProof.Store.Formats

open FvapiSpec.Store.Formats FvapiSpec.Store FvapiSpec.StoreModel Fvapi.Json

theorem bool_guard_exact (guard : Prop) [Decidable guard] (value : Bool) :
    (if ¬ guard then false else value) = true ↔ guard ∧ value = true := by
  by_cases good : guard <;> simp [good]

theorem record_eq_exact (left right : Fvapi.Store.AnyRecordRef) :
    Convert.record left = Convert.record right ↔ left = right := by
  constructor
  · intro same
    simpa only [record_roundtrip_prod] using congrArg Convert.recordBack same
  · intro same
    cases same
    rfl

theorem entry_id_eq_exact (left right : Fvapi.Store.EntryId) :
    toEntryId left = toEntryId right ↔ left = right := by
  constructor
  · intro same
    simpa only [entryIdRoundTrip] using congrArg fromEntryId same
  · intro same
    cases same
    rfl

theorem kind_expected (kind : Fvapi.Store.Kind) (expected : Kind) :
    Convert.kind kind = expected ↔ kind = Convert.kindBack expected := by
  constructor
  · intro same
    simpa only [kind_back] using congrArg Convert.kindBack same
  · intro same
    rw [same, kind_forward]

@[simp] theorem record_kind (ref : Fvapi.Store.AnyRecordRef) :
    (Convert.record ref).kind = Convert.kind ref.kind := rfl

@[simp] theorem world_records_exact (world : Fvapi.Store.World)
    (ref : Fvapi.Store.AnyRecordRef) :
    (Convert.world world).records (Convert.record ref) = world.records ref := by
  simp only [Convert.world, record_roundtrip_prod]

theorem list_exists_map_exact {α β : Type} (values : List α) (map : α → β)
    (predicate : β → Prop) : (∃ value ∈ values.map map, predicate value) ↔
      ∃ value ∈ values, predicate (map value) := by
  simp only [List.mem_map]
  constructor
  · rintro ⟨value, ⟨original, found, rfl⟩, valid⟩
    exact ⟨original, found, valid⟩
  · rintro ⟨original, found, valid⟩
    exact ⟨map original, ⟨original, found, rfl⟩, valid⟩

theorem meaning_entry_exact (state : Fvapi.Store.State) (world : Fvapi.Store.World)
    (production : Fvapi.Store.AddressMap) (model : AddressMap)
    (mapping : ∀ logical, model (toLogicalRef logical) = Convert.record (production logical))
    (identity : Fvapi.Store.EntryId) (ref : Fvapi.Store.AnyRecordRef) (payload : Value) :
    Fvapi.Store.meaning state production world (.entry identity) ref payload = true ↔
      Meaning (toState state) model (Convert.world world) (.entry (toEntryId identity))
        (Convert.record ref) payload := by
  have entryAt : model (.entry (toEntryId identity)) =
      Convert.record (production (.entry identity)) := mapping (.entry identity)
  have receiptAt : model (.admission (toEntryId identity)) =
      Convert.record (production (.admission identity)) := mapping (.admission identity)
  simp only [Fvapi.Store.meaning, FvapiProof.Store.Hist.any_eq, Meaning, entryAt, receiptAt,
    bool_guard_exact,
    record_eq_exact, world_records_exact, List.any_eq_true, FvapiProof.Store.Hist.mem_toList,
      Bool.and_eq_true,
    decide_eq_true_eq, entries_exists_exact, toEntry, entry_id_eq_exact,
    record_kind, kind_expected, Convert.kindBack, ref_value_exact, field_equal, and_assoc]

theorem meaning_origin_exact (state : Fvapi.Store.State) (world : Fvapi.Store.World)
    (production : Fvapi.Store.AddressMap) (model : AddressMap)
    (mapping : ∀ logical, model (toLogicalRef logical) = Convert.record (production logical))
    (caller id : String) (ref : Fvapi.Store.AnyRecordRef) (payload : Value) :
    Fvapi.Store.meaning state production world (.origin caller id) ref payload = true ↔
      Meaning (toState state) model (Convert.world world) (.origin caller id)
        (Convert.record ref) payload := by
  have selected : model (.origin caller id) =
      Convert.record (production (.origin caller id)) := mapping (.origin caller id)
  simp only [Fvapi.Store.meaning, FvapiProof.Store.Hist.any_eq, Meaning, selected, bool_guard_exact,
    record_eq_exact,
    world_records_exact, List.any_eq_true, FvapiProof.Store.Hist.mem_toList, Bool.and_eq_true,
      decide_eq_true_eq,
    chron_eq, toState, list_exists_map_exact, record_kind, kind_expected, Convert.kindBack,
    origin_value_exact production model mapping, and_assoc]
  simp only [toOrigin]

theorem meaning_answer_exact (state : Fvapi.Store.State) (world : Fvapi.Store.World)
    (production : Fvapi.Store.AddressMap) (model : AddressMap)
    (mapping : ∀ logical, model (toLogicalRef logical) = Convert.record (production logical))
    (caller id : String) (ref : Fvapi.Store.AnyRecordRef) (payload : Value) :
    Fvapi.Store.meaning state production world (.answer caller id) ref payload = true ↔
      Meaning (toState state) model (Convert.world world) (.answer caller id)
        (Convert.record ref) payload := by
  have selected : model (.answer caller id) =
      Convert.record (production (.answer caller id)) := mapping (.answer caller id)
  simp only [Fvapi.Store.meaning, FvapiProof.Store.Hist.any_eq, Meaning, selected, bool_guard_exact,
    record_eq_exact,
    world_records_exact, List.any_eq_true, FvapiProof.Store.Hist.mem_toList, Bool.and_eq_true,
      decide_eq_true_eq,
    chron_eq, toState, list_exists_map_exact, record_kind, kind_expected, Convert.kindBack,
    answer_value_exact production model mapping, and_assoc]
  simp only [toAnswer]

#print axioms meaning_entry_exact
#print axioms meaning_origin_exact
#print axioms meaning_answer_exact

theorem pair_any_mem_exact {α β : Type} [DecidableEq α] [DecidableEq β]
    (values : List (α × β)) (left : α) (right : β) :
    values.any (fun value => decide (value.1 = left ∧ value.2 = right)) = true ↔
      (left, right) ∈ values := by
  simp only [List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a, b⟩, found, rfl, rfl⟩
    exact found
  · intro found
    exact ⟨(left, right), found, rfl, rfl⟩

theorem admissions_mem_exact (state : Fvapi.Store.State) (identity : Fvapi.Store.EntryId)
    (payload : Value) : (toEntryId identity, payload) ∈ (toState state).admissions ↔
      (identity, payload) ∈ state.admissions := by
  simp only [chron_eq, toState, List.mem_map, FvapiProof.Store.Hist.mem_toList, Prod.mk.injEq,
    entry_id_eq_exact]
  constructor
  · rintro ⟨⟨id, value⟩, found, rfl, rfl⟩
    exact found
  · intro found
    exact ⟨(identity, payload), found, rfl, rfl⟩

theorem meaning_admission_exact (state : Fvapi.Store.State) (world : Fvapi.Store.World)
    (production : Fvapi.Store.AddressMap) (model : AddressMap)
    (mapping : ∀ logical, model (toLogicalRef logical) = Convert.record (production logical))
    (identity : Fvapi.Store.EntryId) (ref : Fvapi.Store.AnyRecordRef) (payload : Value) :
    Fvapi.Store.meaning state production world (.admission identity) ref payload = true ↔
      Meaning (toState state) model (Convert.world world) (.admission (toEntryId identity))
        (Convert.record ref) payload := by
  have selected : model (.admission (toEntryId identity)) =
      Convert.record (production (.admission identity)) := mapping (.admission identity)
  simp only [Fvapi.Store.meaning, FvapiProof.Store.Hist.any_eq, Meaning, selected, bool_guard_exact,
    record_eq_exact,
    world_records_exact, Bool.and_eq_true, decide_eq_true_eq, record_kind, kind_expected,
    Convert.kindBack, pair_any_mem_exact, FvapiProof.Store.Hist.mem_toList, admissions_mem_exact,
      and_assoc]

theorem meaning_delivery_exact (state : Fvapi.Store.State) (world : Fvapi.Store.World)
    (production : Fvapi.Store.AddressMap) (model : AddressMap)
    (mapping : ∀ logical, model (toLogicalRef logical) = Convert.record (production logical))
    (operation : Nat) (ref : Fvapi.Store.AnyRecordRef) (payload : Value) :
    Fvapi.Store.meaning state production world (.delivery operation) ref payload = true ↔
      Meaning (toState state) model (Convert.world world) (.delivery operation)
        (Convert.record ref) payload := by
  have selected : model (.delivery operation) =
      Convert.record (production (.delivery operation)) := mapping (.delivery operation)
  simp only [Fvapi.Store.meaning, FvapiProof.Store.Hist.any_eq, Meaning, selected, bool_guard_exact,
    record_eq_exact,
    world_records_exact, Bool.and_eq_true, decide_eq_true_eq, record_kind, kind_expected,
    Convert.kindBack, pair_any_mem_exact, FvapiProof.Store.Hist.mem_toList, chron_eq, toState,
    and_assoc]

theorem meaning_descriptor_exact (state : Fvapi.Store.State) (world : Fvapi.Store.World)
    (production : Fvapi.Store.AddressMap) (model : AddressMap)
    (mapping : ∀ logical, model (toLogicalRef logical) = Convert.record (production logical))
    (original ref : Fvapi.Store.AnyRecordRef) (payload : Value) :
    Fvapi.Store.meaning state production world (.descriptor original) ref payload = true ↔
      Meaning (toState state) model (Convert.world world) (.descriptor (Convert.record original))
        (Convert.record ref) payload := by
  have selected : model (.descriptor (Convert.record original)) =
      Convert.record (production (.descriptor original)) := by
    simpa only [toLogicalRef, model_record] using mapping (.descriptor original)
  simp only [Fvapi.Store.meaning, Meaning, selected, bool_guard_exact, record_eq_exact,
    world_records_exact, chron_eq, toState, List.mem_map, FvapiProof.Store.Hist.mem_toList,
    model_record,
      and_assoc, record_eq_exact]
  simp [and_assoc]

#print axioms meaning_admission_exact
#print axioms meaning_delivery_exact
#print axioms meaning_descriptor_exact

section AuditProjection

attribute [local simp] Fvapi.Store.jsonObject Value.object Value.sortMembers
  List.mergeSort List.MergeSort.Internal.splitInTwo List.splitAt List.splitAt.go

@[simp] theorem kind_of_name_self (kind : Fvapi.Store.Kind) :
    Fvapi.Store.kindOfName (Fvapi.Store.kindName kind) = some kind := by
  cases kind <;> rfl

theorem object_ref_value (reference : Fvapi.Store.AnyRecordRef) :
    Fvapi.Store.objectRefOf (Fvapi.Store.refValue reference) = some (.record reference) := by
  simp [Fvapi.Store.objectRefOf, Fvapi.Store.refValue, Fvapi.Store.member]

theorem audit_content_field (reference : Fvapi.Store.AnyRecordRef) (audit : Fvapi.Store.Audit) :
    Fvapi.Store.field (Fvapi.Store.auditValue reference audit) "content" =
      Fvapi.Store.refValue reference := by
  simp [Fvapi.Store.auditValue, Fvapi.Store.field, Fvapi.Store.member]

end AuditProjection

theorem record_exists_exact (predicate : AnyRecordRef → Prop) :
    (∃ ref, predicate ref) ↔ ∃ ref : Fvapi.Store.AnyRecordRef, predicate (Convert.record ref) := by
  constructor
  · rintro ⟨ref, valid⟩
    exact ⟨Convert.recordBack ref, by simpa only [record_roundtrip_spec] using valid⟩
  · rintro ⟨ref, valid⟩
    exact ⟨Convert.record ref, valid⟩

theorem audit_binding_exact (world : Fvapi.Store.World) (audit : Fvapi.Store.Audit)
    (payload : Value) :
    (match Fvapi.Store.objectRefOf (Fvapi.Store.field payload "content") with
     | some (.record content) => decide (content.kind = .requestContent ∧
        world.records content = some audit.context.content ∧
        payload = Fvapi.Store.auditValue content audit)
     | _ => false) = true ↔
      ∃ content, content.kind = .requestContent ∧
        (Convert.world world).records content = some (toAudit audit).context.content ∧
        payload = auditValue content (toAudit audit) := by
  rw [record_exists_exact]
  simp only [record_kind, kind_expected, Convert.kindBack, world_records_exact,
    audit_value_exact]
  simp only [toAudit, toContext]
  constructor
  · intro accepted
    cases found : Fvapi.Store.objectRefOf (Fvapi.Store.field payload "content") with
    | none => simp only [found, Bool.false_eq_true] at accepted
    | some ref =>
      cases ref with
      | blob ref => simp only [found, Bool.false_eq_true] at accepted
      | record ref =>
        exact ⟨ref, of_decide_eq_true (by simpa only [found] using accepted)⟩
  · rintro ⟨ref, kind, stored, same⟩
    rw [same, audit_content_field, object_ref_value]
    simp only [decide_eq_true_eq]
    exact ⟨kind, stored, True.intro⟩

theorem meaning_audit_exact (state : Fvapi.Store.State) (world : Fvapi.Store.World)
    (production : Fvapi.Store.AddressMap) (model : AddressMap)
    (mapping : ∀ logical, model (toLogicalRef logical) = Convert.record (production logical))
    (ordinal : Nat) (ref : Fvapi.Store.AnyRecordRef) (payload : Value) :
    Fvapi.Store.meaning state production world (.audit ordinal) ref payload = true ↔
      Meaning (toState state) model (Convert.world world) (.audit ordinal)
        (Convert.record ref) payload := by
  have selected : model (.audit ordinal) =
      Convert.record (production (.audit ordinal)) := mapping (.audit ordinal)
  simp only [Fvapi.Store.meaning, FvapiProof.Store.Hist.any_eq, Meaning, selected, bool_guard_exact,
    record_eq_exact,
    world_records_exact, Bool.and_eq_true, List.any_eq_true, FvapiProof.Store.Hist.mem_toList,
      decide_eq_true_eq,
    record_kind, kind_expected, Convert.kindBack, chron_eq, toState, list_exists_map_exact,
    ← audit_binding_exact, and_assoc]
  simp only [toAudit]
  cases found : Fvapi.Store.objectRefOf (Fvapi.Store.field payload "content") with
  | none => simp
  | some content => cases content <;> simp

#print axioms audit_binding_exact
#print axioms meaning_audit_exact

end FvapiProof.Store.Formats
