import FvapiProof.Store.Formats.ModelValues
import FvapiProof.Store.HistModel

namespace FvapiProof.Store.Formats

open FvapiSpec.Store.Formats FvapiSpec.Store FvapiSpec.StoreModel Fvapi.Json

theorem offers_unnamed_exact (payload archive : Value) :
    Fvapi.Store.offersUnnamed payload archive = true ↔ member payload "answer" = none ∧
      ∃ certificate, field payload "offered" = .arr [archive, certificate] := by
  unfold Fvapi.Store.offersUnnamed
  rw [Bool.and_eq_true, Option.isNone_iff_eq_none, member_equal, field_equal]
  refine and_congr Iff.rfl ?_
  split
  · next first second same =>
    rw [same]
    simp [eq_comm]
  · next other =>
    simp only [Bool.false_eq_true, false_iff, not_exists]
    exact fun certificate same => other _ _ same

theorem delivery_binding_exact (state : Fvapi.Store.State) (world : Fvapi.Store.World)
    (payload : Value) : Fvapi.Store.deliveryBinding state world payload = true ↔
      ∃ entry ∈ (toState state).entries,
        entryValue entry.identity = field payload "entry" ∧
        textAt entry.payload "terms" = textAt payload "terms" ∧
        ((field payload "offered" = .arr [field entry.payload "archive"] ∧
          ∀ answerRef ∈ member payload "answer", ∀ answer,
            (Convert.world world).recordAt answerRef = some answer →
              textAt (field (field answer "result") "verification") "status" ≠
                "kernel_certificate") ∨
         (member payload "answer" = none ∧
          ∃ certificate, field payload "offered" =
            .arr [field entry.payload "archive", certificate]) ∨
         ∃ answerRef answer, member payload "answer" = some answerRef ∧
          (Convert.world world).recordAt answerRef = some answer ∧
          field (field answer "result") "entry" = field payload "entry" ∧
          textAt (field (field answer "result") "verification") "status" =
            "kernel_certificate" ∧
          field payload "offered" = .arr [field entry.payload "archive",
            field (field (field answer "result") "verification") "certificate"]) := by
  rw [entries_exists_exact]
  simp only [Fvapi.Store.deliveryBinding, Fvapi.Store.receiptBinds, offers_unnamed_exact,
    FvapiProof.Store.Hist.any_eq,
    List.any_eq_true, FvapiProof.Store.Hist.mem_toList, Bool.and_eq_true,
    Bool.or_eq_true, decide_eq_true_eq, option_all_exact, option_any_exact,
    record_check_exact, toEntry, entry_value_exact, field_equal, text_equal, member_equal,
    record_at_exact, Option.mem_def, and_assoc]
  apply exists_congr
  intro entry
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  apply or_congr Iff.rfl
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨reference, present, answer, stored, selected, status, offered⟩
    exact ⟨reference, answer, present, stored, selected, status, offered⟩
  · rintro ⟨reference, answer, present, stored, selected, status, offered⟩
    exact ⟨reference, present, answer, stored, selected, status, offered⟩

theorem cross_record_delivery_exact (hash : Fvapi.Store.Hash) (world : Fvapi.Store.World)
    (state : Fvapi.Store.State) (payload : Value) :
    Fvapi.Store.crossRecord hash state world .deliveryReceipt payload = true ↔
      CrossRecord (Convert.hash hash) (toState state) (Convert.world world)
        .deliveryReceipt payload := by
  simp only [Fvapi.Store.crossRecord, CrossRecord, record_check_exact, Bool.and_eq_true,
    List.all_eq_true, decide_eq_true_eq, option_all_exact, delivery_binding_exact,
    field_equal, text_equal, member_equal, and_assoc]

#print axioms delivery_binding_exact
#print axioms cross_record_delivery_exact

theorem delivery_answer_exact (state : Fvapi.Store.State)
    (production : Fvapi.Store.AddressMap) (model : AddressMap)
    (mapping : ∀ logical, model (toLogicalRef logical) = Convert.record (production logical))
    (payload : Value) (answer : Fvapi.Store.Answer) :
    Fvapi.Store.deliveryAnswer state production payload answer = true ↔
      let expected := toAnswer answer
      (∀ declared ∈ member payload "answer",
        declared = refValue (model (.answer expected.caller expected.id))) ∧
      (match expected.result with
       | .lookup _ none => False
       | .lookup _ (some identity) => field payload "entry" = entryValue identity ∧
           ∃ entry, entryAt (toState state) identity = some entry ∧
             field payload "offered" = .arr [field entry.payload "archive"]
       | .check identity _ _ _ _ _ verification =>
           field payload "entry" = entryValue identity ∧
           ∃ entry, entryAt (toState state) identity = some entry ∧
             (match verification with
              | .certificate ref =>
                  field payload "offered" = .arr [field entry.payload "archive", blobValue ref]
              | _ => field payload "offered" = .arr [field entry.payload "archive"])) := by
  have answerAt (caller id : String) : model (.answer caller id) =
      Convert.record (production (.answer caller id)) := mapping (.answer caller id)
  cases answer with
  | mk caller id request timestamp basis result =>
    cases result with
    | lookup keys entry =>
      cases entry with
      | none => simp [Fvapi.Store.deliveryAnswer, toAnswer, toAnswerResult]
      | some identity =>
        have lookup := entry_at_exact state identity
        cases found : Fvapi.Store.entryAt state identity with
        | none =>
          simp only [found, Option.map_none] at lookup
          simp [Fvapi.Store.deliveryAnswer, toAnswer, toAnswerResult, ← lookup, found,
            answerAt, ref_value_exact, field_equal]
        | some entry =>
          simp only [found, Option.map_some] at lookup
          simp [Fvapi.Store.deliveryAnswer, toAnswer, toAnswerResult, ← lookup, found,
            option_all_exact, answerAt, ref_value_exact, field_equal, toEntry]
    | check identity spec input output accept full verification =>
      have lookup := entry_at_exact state identity
      cases found : Fvapi.Store.entryAt state identity with
      | none =>
        simp only [found, Option.map_none] at lookup
        simp [Fvapi.Store.deliveryAnswer, toAnswer, toAnswerResult, ← lookup, found,
          answerAt, ref_value_exact, field_equal]
      | some entry =>
        simp only [found, Option.map_some] at lookup
        cases verification <;>
          simp [Fvapi.Store.deliveryAnswer, toAnswer, toAnswerResult, toCheckVerification,
            ← lookup, found, option_all_exact, answerAt, ref_value_exact, field_equal, toEntry]

#print axioms delivery_answer_exact

theorem forall_mem_map_exact {α β : Type} (values : List α) (map : α → β)
    (predicate : β → Prop) : (∀ value ∈ values.map map, predicate value) ↔
      ∀ value ∈ values, predicate (map value) := by
  constructor
  · intro valid value found
    exact valid (map value) (List.mem_map.mpr ⟨value, found, rfl⟩)
  · intro valid value found
    obtain ⟨original, member, rfl⟩ := List.mem_map.mp found
    exact valid original member

theorem logical_mem_expected (reference : LogicalRef) (roots : List Fvapi.Store.LogicalRef) :
    reference ∈ roots.map toLogicalRef ↔ fromLogicalRef reference ∈ roots := by
  simp only [List.mem_map]
  constructor
  · rintro ⟨original, found, same⟩
    have back := congrArg fromLogicalRef same
    simp only [logicalRefRoundTrip] at back
    exact back ▸ found
  · intro found
    exact ⟨fromLogicalRef reference, found, logicalRefSpecRoundTrip reference⟩

theorem bool_if_true_exact (guard : Prop) [Decidable guard] (value : Bool) :
    (if guard then value else true) = true ↔ (guard → value = true) := by
  by_cases good : guard <;> simp [good]

@[simp] theorem audit_ordinal_exact (audit : Fvapi.Store.Audit) :
    (toAudit audit).ordinal = audit.ordinal := rfl

@[simp] theorem answer_caller_exact (answer : Fvapi.Store.Answer) :
    (toAnswer answer).caller = answer.caller := rfl

@[simp] theorem answer_id_exact (answer : Fvapi.Store.Answer) :
    (toAnswer answer).id = answer.id := rfl

theorem answer_rooted_exact (event : Fvapi.Store.Event) (receipt : Value) :
    Fvapi.Store.answerRooted event.roots receipt = true ↔ AnswerRooted (toEvent event) receipt := by
  unfold Fvapi.Store.answerRooted AnswerRooted
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, List.any_eq_true]
  constructor
  · rintro ((other | named) | ⟨root, inside, answers⟩) two absent
    · exact absurd two other
    · change (member receipt "answer").isSome = true at named
      rw [absent] at named
      cases named
    · cases root with
      | answer caller id => exact ⟨caller, id, (logical_mem_expected _ _).mpr inside⟩
      | _ => cases answers
  · intro rule
    by_cases two : (arrayAt receipt "offered").length = 2
    · cases found : member receipt "answer" with
      | some value =>
        refine .inl (.inr ?_)
        change (member receipt "answer").isSome = true
        rw [found]
        rfl
      | none =>
        obtain ⟨caller, id, inside⟩ := rule two found
        exact .inr ⟨.answer caller id, (logical_mem_expected _ _).mp inside, rfl⟩
    · exact .inl (.inl two)

theorem delivery_events_exact (state : Fvapi.Store.State)
    (production : Fvapi.Store.AddressMap) (model : AddressMap)
    (mapping : ∀ logical, model (toLogicalRef logical) = Convert.record (production logical)) :
    Fvapi.Store.deliveryEventsExact state production = true ↔
      DeliveryEventExact (toState state) model := by
  have auditAt (ordinal : Nat) : model (.audit ordinal) =
      Convert.record (production (.audit ordinal)) := mapping (.audit ordinal)
  have answers (delivery : Value) (answer : Fvapi.Store.Answer) :=
    delivery_answer_exact state production model mapping delivery answer
  simp only [toState, field_equal, answer_caller_exact, answer_id_exact] at answers
  simp only [Fvapi.Store.deliveryEventsExact, FvapiProof.Store.Hist.all_eq,
    DeliveryEventExact, List.all_eq_true, FvapiProof.Store.Hist.mem_toList,
    Bool.and_eq_true, bool_if_true_exact, decide_eq_true_eq, chron_eq, toState,
    forall_mem_map_exact, toEvent,
    logical_mem_expected, fromLogicalRef, audit_ordinal_exact, answer_caller_exact,
    answer_id_exact, auditAt, ref_value_exact, field_equal, answer_rooted_exact, and_assoc]
  constructor
  · intro valid event eventAt delivery deliveryAt active
    obtain ⟨rooted, audits, paired⟩ := valid event eventAt delivery deliveryAt active
    refine ⟨rooted, audits, ?_⟩
    intro answer found selected
    exact (answers delivery.2 answer).mp (paired answer found selected)
  · intro valid event eventAt delivery deliveryAt active
    obtain ⟨rooted, audits, paired⟩ := valid event eventAt delivery deliveryAt active
    refine ⟨rooted, audits, ?_⟩
    intro answer found selected
    exact (answers delivery.2 answer).mpr (paired answer found selected)

#print axioms delivery_events_exact

end FvapiProof.Store.Formats
