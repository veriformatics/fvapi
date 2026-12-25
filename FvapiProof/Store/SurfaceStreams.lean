import FvapiProof.Store.Formats.History

namespace FvapiProof.Store.Formats

open FvapiSpec.Store FvapiSpec.StoreModel Fvapi.Json

@[simp] theorem stream_valid_exact (stream : Fvapi.Store.Stream) :
    (toStream stream).Valid ↔ stream.Valid := by cases stream <;> rfl

theorem head_valid_exact (head : Fvapi.Store.Head) :
    (toHead head).Valid ↔ head.Valid := by
  cases rootAt : head.root <;>
    simp [Head.Valid, Fvapi.Store.Head.Valid, toHead, rootAt, stream_valid_exact,
      directory_model_root_valid, directory_stream_exact, stream_eq_exact,
      directory_range_exact, directory_blocks_exact, range_count_exact]

theorem empty_head_valid (stream : Fvapi.Store.Stream) :
    (Fvapi.Store.Head.mk stream 0 0 none).Valid ↔ stream.Valid := by
  simp [Fvapi.Store.Head.Valid]

theorem reviewed_empty_head_valid (stream : Stream) :
    (Head.mk stream 0 0 none).Valid ↔ stream.Valid := by simp [Head.Valid]

theorem invalid_empty_attempts_production :
    ¬ (Fvapi.Store.Head.mk (.attempts "" "") 0 0 none).Valid := by
  simp [Fvapi.Store.Head.Valid, Fvapi.Store.Stream.Valid, Fvapi.Store.ScalarDenotes,
    Fvapi.Store.Between]

theorem invalid_empty_attempts_reviewed :
    ¬ (Head.mk (.attempts "" "") 0 0 none).Valid := by
  simp [Head.Valid, Stream.Valid, ScalarDenotes, Between]

theorem valid_empty_attempts_production (caller row : String)
    (callerValid : Fvapi.Store.ScalarDenotes .token (.str caller))
    (rowValid : Fvapi.Store.Hex 32 row) :
    (Fvapi.Store.Head.mk (.attempts caller row) 0 0 none).Valid :=
  (empty_head_valid _).mpr ⟨callerValid, rowValid⟩

theorem valid_empty_attempts_reviewed (caller row : String)
    (callerValid : ScalarDenotes .token (.str caller)) (rowValid : Hex 32 row) :
    (Head.mk (.attempts caller row) 0 0 none).Valid :=
  (reviewed_empty_head_valid _).mpr ⟨callerValid, rowValid⟩

theorem state_streams_valid (state : State) (valid : state.Valid) :
    (∀ origin ∈ state.origins, (Stream.attempts origin.caller origin.id).Valid) ∧
    (∀ row ∈ state.revisions, (Stream.attempts row.caller row.id).Valid) ∧
    (∀ entry ∈ state.entries, (Stream.evidence entry.identity).Valid) ∧
    (∀ receipt ∈ state.admissions, (Stream.evidence receipt.1).Valid) ∧
    (∀ stream ∈ [Stream.authority, .requests, .answers, .changes], stream.Valid) ∧
    (∀ kind, (Stream.checkpoint kind).Valid) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, origins, rows, _, entries, admissions, _⟩ := valid
  refine ⟨?_, ?_, ?_, ?_, ?_, fun _ => True.intro⟩
  · intro origin member
    exact ⟨(origins origin member).1.2.2.1, (origins origin member).1.1⟩
  · intro row member
    have shape := (rows row member).1.1
    have origin := (origins row.origin (rows row member).2.1).1
    change ScalarDenotes .token (.str row.caller) ∧ Hex 32 row.id
    rw [shape.1]
    exact ⟨origin.2.2.1, shape.2.2.1⟩
  · intro entry member
    exact (entries entry member).1
  · intro receipt member
    exact (admissions receipt member).2.1
  · intro stream member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl <;> exact True.intro

theorem production_state_streams_valid (state : Fvapi.Store.State) (valid : state.Valid) :
    (∀ origin ∈ state.origins, (Fvapi.Store.Stream.attempts origin.caller origin.id).Valid) ∧
    (∀ row ∈ state.revisions, (Fvapi.Store.Stream.attempts row.caller row.id).Valid) ∧
    (∀ entry ∈ state.entries, (Fvapi.Store.Stream.evidence entry.identity).Valid) ∧
    (∀ receipt ∈ state.admissions, (Fvapi.Store.Stream.evidence receipt.1).Valid) ∧
    (∀ stream ∈ [Fvapi.Store.Stream.authority, .requests, .answers, .changes], stream.Valid) ∧
    (∀ kind, (Fvapi.Store.Stream.checkpoint kind).Valid) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, origins, rows, _, entries, admissions, _⟩ := valid
  refine ⟨?_, ?_, ?_, ?_, ?_, fun _ => True.intro⟩
  · intro origin member
    exact ⟨(origins origin member).1.2.2.1, (origins origin member).1.1⟩
  · intro row member
    have shape := (rows row member).1.1
    have origin := (origins row.origin (rows row member).2.1).1
    change Fvapi.Store.ScalarDenotes .token (.str row.caller) ∧ Fvapi.Store.Hex 32 row.id
    rw [shape.1]
    exact ⟨origin.2.2.1, shape.2.2.1⟩
  · intro entry member
    exact (entries entry member).1
  · intro receipt member
    exact (admissions receipt member).2.1
  · intro stream member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl <;> exact True.intro

#print axioms production_state_streams_valid
#print axioms stream_valid_exact
#print axioms head_valid_exact
#print axioms state_streams_valid
#print axioms invalid_empty_attempts_production
#print axioms invalid_empty_attempts_reviewed
#print axioms valid_empty_attempts_production
#print axioms valid_empty_attempts_reviewed

end FvapiProof.Store.Formats
