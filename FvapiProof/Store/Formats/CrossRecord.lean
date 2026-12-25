import FvapiProof.Store.Formats.Profile

namespace FvapiProof.Store.Formats

open FvapiSpec.Store.Formats FvapiSpec.Store Fvapi.Json

theorem record_at_exact (world : Fvapi.Store.World) (reference : Value) :
    (Convert.world world).recordAt reference = world.recordAt reference := by
  have projected := object_ref_of reference
  unfold World.recordAt Fvapi.Store.World.recordAt
  cases found : Fvapi.Store.objectRefOf reference with
  | none =>
    simp only [found, Option.map_none] at projected
    rw [← projected]
  | some ref =>
    cases ref with
    | blob ref =>
      simp only [found, Option.map_some, Convert.object] at projected
      rw [← projected]
    | record ref =>
      simp only [found, Option.map_some, Convert.object] at projected
      rw [← projected]
      simp only [Convert.world, record_roundtrip_prod]

theorem record_check_exact (world : Fvapi.Store.World) (reference : Value)
    (check : Value → Bool) : Fvapi.Store.recordCheck world reference check = true ↔
      ∃ payload, (Convert.world world).recordAt reference = some payload ∧
        check payload = true := by
  unfold Fvapi.Store.recordCheck
  rw [record_at_exact]
  cases world.recordAt reference <;> simp

theorem option_all_exact {α : Type} (items : Option α) (check : α → Bool) :
    items.all check = true ↔ ∀ item ∈ items, check item = true := by
  cases items <;> simp

theorem option_any_exact {α : Type} (items : Option α) (check : α → Bool) :
    items.any check = true ↔ ∃ item, items = some item ∧ check item = true := by
  cases items <;> simp

theorem present_exact (value : Value) (name : String) :
    present value name ↔ Fvapi.Store.present value name := by
  simp only [present, Fvapi.Store.present, member_equal]

theorem cross_record_entry_exact (hash : Fvapi.Store.Hash) (world : Fvapi.Store.World)
    (production : Fvapi.Store.State) (model : State) (payload : Value) :
    Fvapi.Store.crossRecord hash production world .entryRevision payload = true ↔
      CrossRecord (Convert.hash hash) model (Convert.world world) .entryRevision payload := by
  simp only [Fvapi.Store.crossRecord, CrossRecord, record_check_exact, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, field_equal, text_equal, number_equal, and_assoc]
  rfl

theorem cross_record_origin_exact (hash : Fvapi.Store.Hash) (world : Fvapi.Store.World)
    (production : Fvapi.Store.State) (model : State) (payload : Value) :
    Fvapi.Store.crossRecord hash production world .rowOrigin payload = true ↔
      CrossRecord (Convert.hash hash) model (Convert.world world) .rowOrigin payload := by
  simp only [Fvapi.Store.crossRecord, CrossRecord, record_check_exact, decide_eq_true_eq,
    field_equal, text_equal]

theorem cross_record_row_exact (hash : Fvapi.Store.Hash) (world : Fvapi.Store.World)
    (production : Fvapi.Store.State) (model : State) (payload : Value) :
    Fvapi.Store.crossRecord hash production world .rowRevision payload = true ↔
      CrossRecord (Convert.hash hash) model (Convert.world world) .rowRevision payload := by
  simp only [Fvapi.Store.crossRecord, CrossRecord, record_check_exact, Bool.and_eq_true,
    decide_eq_true_eq, option_all_exact, field_equal, text_equal, number_equal,
    present_exact, member_equal, and_assoc]

theorem cross_record_request_exact (hash : Fvapi.Store.Hash) (world : Fvapi.Store.World)
    (production : Fvapi.Store.State) (model : State) (payload : Value) :
    Fvapi.Store.crossRecord hash production world .requestRecord payload = true ↔
      CrossRecord (Convert.hash hash) model (Convert.world world) .requestRecord payload := by
  simp only [Fvapi.Store.crossRecord, CrossRecord, record_check_exact, decide_eq_true_eq,
    option_all_exact, text_equal, member_equal]

theorem cross_record_answer_exact (hash : Fvapi.Store.Hash) (world : Fvapi.Store.World)
    (production : Fvapi.Store.State) (model : State) (payload : Value) :
    Fvapi.Store.crossRecord hash production world .answer payload = true ↔
      CrossRecord (Convert.hash hash) model (Convert.world world) .answer payload := by
  by_cases checker : Fvapi.Store.textAt (Fvapi.Store.field payload "result") "operation" = "check"
  · simp only [Fvapi.Store.crossRecord, CrossRecord, record_check_exact, Bool.and_eq_true,
      decide_eq_true_eq, field_equal, text_equal, checker, ite_eq_left, true_implies, and_assoc]
  · simp [Fvapi.Store.crossRecord, CrossRecord, record_check_exact, field_equal,
      text_equal, checker]

#print axioms cross_record_entry_exact
#print axioms cross_record_origin_exact
#print axioms cross_record_row_exact
#print axioms cross_record_request_exact
#print axioms cross_record_answer_exact

theorem cross_record_evidence_exact (hash : Fvapi.Store.Hash) (world : Fvapi.Store.World)
    (production : Fvapi.Store.State) (model : State) (payload : Value) :
    Fvapi.Store.crossRecord hash production world .evidence payload = true ↔
      CrossRecord (Convert.hash hash) model (Convert.world world) .evidence payload := by
  simp only [Fvapi.Store.crossRecord, CrossRecord, record_check_exact,
    field_equal, text_equal, array_equal]
  constructor
  · rintro ⟨profile, profileAt, result⟩
    cases found : Fvapi.Store.profileRaw? hash world profile with
    | none => simp only [found, Bool.false_eq_true] at result
    | some raw =>
      have accepted : Fvapi.Store.recordCheck world (Fvapi.Store.field payload "challenge")
          (fun challenge => decide (
            Fvapi.Store.textAt challenge "caller_id" = Fvapi.Store.textAt payload "caller_id" ∧
            (Fvapi.Store.arrayAt payload "kernels").map (fun run => Fvapi.Store.textAt run "name") =
              (Fvapi.Store.arrayAt raw "kernels").map (fun run => Fvapi.Store.textAt run "name"))) =
          true := by simpa only [found] using result
      obtain ⟨challenge, challengeAt, facts⟩ := (record_check_exact _ _ _).mp accepted
      exact ⟨profile, raw, challenge, profileAt,
        (profile_raw_exact hash world profile raw).mp found, challengeAt,
        of_decide_eq_true facts⟩
  · rintro ⟨profile, raw, challenge, profileAt, profileValid, challengeAt, caller, kernels⟩
    refine ⟨profile, profileAt, ?_⟩
    have found := (profile_raw_exact hash world profile raw).mpr profileValid
    rw [found]
    apply (record_check_exact _ _ _).mpr
    exact ⟨challenge, challengeAt, by simpa only [decide_eq_true_eq] using And.intro caller kernels⟩

theorem cross_record_structural_exact (hash : Fvapi.Store.Hash) (world : Fvapi.Store.World)
    (production : Fvapi.Store.State) (model : State) (payload : Value) (kind : Fvapi.Store.Kind)
    (structural : kind ∈ [.rowAttempt, .requestContent, .challenge, .segment, .historyNode,
      .indexChunk, .indexCheckpoint, .generation]) :
    Fvapi.Store.crossRecord hash production world kind payload = true ↔
      CrossRecord (Convert.hash hash) model (Convert.world world) (Convert.kind kind) payload := by
  cases kind <;> simp_all [Fvapi.Store.crossRecord, CrossRecord, Convert.kind]

#print axioms cross_record_evidence_exact
#print axioms cross_record_structural_exact

end FvapiProof.Store.Formats
