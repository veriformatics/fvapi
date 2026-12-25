import FvapiProof.Store.Model.Preserves

namespace FvapiProof.Store.Model

open FvapiSpec.Store

theorem serialUnique {policy : OwnerPolicy} {state first second : State}
    {commands : List (Command × Facts)} {firstResults secondResults : List (Except Error Result)}
    (left : Serial policy state commands first firstResults)
    (right : Serial policy state commands second secondResults) :
    first = second ∧ firstResults = secondResults := by
  induction left generalizing second secondResults with
  | nil => cases right; exact ⟨rfl, rfl⟩
  | cons applied serial ih =>
    cases right with
    | cons otherApplied otherSerial =>
      rcases applyUnique applied otherApplied with ⟨states, results⟩
      cases states
      cases results
      rcases ih otherSerial with ⟨states, results⟩
      exact ⟨states, congrArg (fun tail => _ :: tail) results⟩

theorem serialTotalOfPreserves (preserves : FvapiSpec.StoreCoherence.ApplyPreserves)
    (policy : OwnerPolicy) (state : State) (commands : List (Command × Facts))
    (laws : policy.Laws) (valid : state.Valid)
    (factsValid : ∀ command ∈ commands, command.2.Valid) :
    ∃ next results, Serial policy state commands next results ∧ next.Valid := by
  induction commands generalizing state with
  | nil => exact ⟨state, [], Serial.nil, valid⟩
  | cons head rest ih =>
    rcases head with ⟨command, facts⟩
    have factsValidHead : facts.Valid := factsValid (command, facts) (by simp)
    obtain ⟨next, result, relation, _⟩ := applyModelExact policy state command facts valid
      factsValidHead
    have nextValid := preserves policy state command facts next result laws valid factsValidHead
      relation
    obtain ⟨final, results, serial, finalValid⟩ := ih next nextValid
      (fun input member => factsValid input (by simp [member]))
    exact ⟨final, result :: results, Serial.cons relation serial, finalValid⟩

theorem serialGeneration {policy : OwnerPolicy} {state next : State}
    {commands : List (Command × Facts)} {results : List (Except Error Result)}
    (relation : Serial policy state commands next results) :
    next.generation = state.generation := by
  induction relation with
  | nil => rfl
  | cons applied serial ih => exact ih.trans (applyGeneration applied)

theorem serialOperation {policy : OwnerPolicy} {state next : State}
    {commands : List (Command × Facts)} {results : List (Except Error Result)}
    (relation : Serial policy state commands next results) :
    state.counters.operation ≤ next.counters.operation := by
  induction relation with
  | nil => exact Nat.le_refl _
  | cons applied serial ih => exact Nat.le_trans (applyOperation applied) ih

theorem serialNoEffectsIdentity {policy : OwnerPolicy} {state next : State}
    {commands : List (Command × Facts)} {results : List (Except Error Result)}
    (relation : Serial policy state commands next results)
    (same : next.counters.operation = state.counters.operation) : next = state := by
  induction relation with
  | nil => rfl
  | cons applied serial ih =>
    have firstBound := applyOperation applied
    have lastBound := serialOperation serial
    have firstSame : _ := Nat.le_antisymm (by omega) firstBound
    have firstIdentity := applyNoEffectsIdentity applied firstSame
    exact (ih (by omega)).trans firstIdentity

theorem serialAuthority {policy : OwnerPolicy} {state next : State}
    {commands : List (Command × Facts)} {results : List (Except Error Result)}
    (relation : Serial policy state commands next results) :
    ∃ added, next.authority = state.authority ++ added ∧
      (∀ event ∈ added, event.generation = state.generation + 1) ∧
      next.counters.operation = state.counters.operation + added.length := by
  induction relation with
  | nil => exact ⟨[], by simp, by simp, by simp⟩
  | cons applied serial ih =>
    rcases ih with ⟨added, authority, generations, operations⟩
    rcases applyStep applied with same | ⟨event, generation, operation, appended, eventGeneration⟩
    · subst_vars
      exact ⟨added, authority, generations, operations⟩
    · refine ⟨event :: added, ?_, ?_, ?_⟩
      · rw [authority, appended, List.append_assoc]
        rfl
      · intro selected member
        rcases List.mem_cons.mp member with same | member
        · subst selected
          exact eventGeneration
        · rw [← generation]
          exact generations selected member
      · simp only [List.length_cons]
        omega

theorem batchUnique {policy : OwnerPolicy} {state first second : State}
    {commands : List (Command × Facts)} {firstResults secondResults : List (Except Error Result)}
    (left : Batch policy state commands first firstResults)
    (right : Batch policy state commands second secondResults) :
    first = second ∧ firstResults = secondResults := by
  cases left <;> cases right <;> grind [serialUnique]

private theorem groupsCons (head : Nat) (tail : List Nat) :
    generationGroups (head :: tail) =
      if (generationGroups tail).head? = some head then generationGroups tail
      else head :: generationGroups tail := rfl

private theorem groupsMem (items : List Nat) (value : Nat) :
    value ∈ generationGroups items ↔ value ∈ items := by
  induction items with
  | nil => simp [generationGroups]
  | cons head tail ih =>
    rw [groupsCons]
    cases grouped : generationGroups tail with
    | nil => simp_all
    | cons first rest =>
      by_cases same : first = head
      · subst first
        simp_all
        grind
      · simp_all

private theorem groupsAppendFresh (items : List Nat) (value : Nat) (fresh : value ∉ items) :
    generationGroups (items ++ [value]) = generationGroups items ++ [value] := by
  induction items with
  | nil => simp [generationGroups]
  | cons head tail ih =>
    have different : value ≠ head := fun equal => fresh (List.mem_cons.mpr (Or.inl equal))
    have tailFresh : value ∉ tail := by simp_all
    rw [List.cons_append, groupsCons, ih tailFresh, groupsCons]
    cases grouped : generationGroups tail with
    | nil => simp [different]
    | cons first rest => by_cases equal : first = head <;> simp [equal]

private theorem groupsConstant (items : List Nat) (value : Nat) (nonempty : items ≠ [])
    (constant : ∀ item ∈ items, item = value) : generationGroups items = [value] := by
  cases items with
  | nil => contradiction
  | cons head tail =>
    have headEqual := constant head (by simp)
    subst head
    by_cases empty : tail = []
    · simp [empty, generationGroups]
    · rw [groupsCons, groupsConstant tail value empty (fun item member =>
        constant item (by simp [member]))]
      simp
termination_by items.length

private theorem groupsSuffix (before left right : List Nat)
    (equal : generationGroups left = generationGroups right) :
    generationGroups (before ++ left) = generationGroups (before ++ right) := by
  simp only [generationGroups, List.foldr_append] at equal ⊢
  rw [equal]

theorem serialCommittedGroup {policy : OwnerPolicy} {state next : State}
    {commands : List (Command × Facts)} {results : List (Except Error Result)}
    (committed : CommittedState state) (relation : Serial policy state commands next results)
    (advanced : state.counters.operation < next.counters.operation) :
    generationGroups (next.authority.map Event.generation) =
      List.range' 1 (state.generation + 1) := by
  rcases serialAuthority relation with ⟨added, authority, generations, operations⟩
  have nonempty : added ≠ [] := by intro empty; simp [empty] at operations; omega
  have fresh : state.generation + 1 ∉ state.authority.map Event.generation := by
    intro member
    have grouped := (groupsMem (state.authority.map Event.generation) _).mpr member
    rw [committed.2] at grouped
    rcases List.mem_range'.mp grouped with ⟨index, bound, equal⟩
    omega
  have constant : generationGroups (added.map Event.generation) = [state.generation + 1] :=
    groupsConstant _ _ (by simpa using nonempty) (by simpa using generations)
  rw [authority, List.map_append]
  calc
    generationGroups (state.authority.map Event.generation ++ added.map Event.generation) =
        generationGroups (state.authority.map Event.generation ++ [state.generation + 1]) :=
      groupsSuffix _ _ _ (by simpa [generationGroups] using constant)
    _ = generationGroups (state.authority.map Event.generation) ++ [state.generation + 1] :=
      groupsAppendFresh _ _ fresh
    _ = List.range' 1 (state.generation + 1) := by
      rw [committed.2, List.range'_1_concat]
      simp [Nat.add_comm]

theorem validGeneration {state : State} (valid : state.Valid) (generation : Nat)
    (bound : generation ≤ maxNumber) : ({ state with generation := generation } : State).Valid := by
  rcases valid with ⟨store, _, rest⟩
  exact ⟨store, bound, rest⟩

theorem batchModelExactOfPreserves (preserves : FvapiSpec.StoreCoherence.ApplyPreserves) :
    FvapiSpec.StoreCoherence.BatchModelExact := by
  intro policy state commands laws committed factsValid
  obtain ⟨next, results, serial, nextValid⟩ :=
    serialTotalOfPreserves preserves policy state commands laws committed.1 factsValid
  by_cases same : next.counters.operation = state.counters.operation
  · have relation : Batch policy state commands state results := Batch.noEffects serial same
    exact ⟨_, _, relation, committed, fun _ _ other => batchUnique relation other⟩
  · have advances : state.counters.operation < next.counters.operation := by
      have bound := serialOperation serial
      omega
    by_cases generation : state.generation < maxNumber
    · have relation : Batch policy state commands { next with generation := state.generation + 1 }
          results := Batch.publish serial advances generation
      refine ⟨_, _, relation, ?_, fun _ _ other => batchUnique relation other⟩
      have grouped := serialCommittedGroup committed serial advances
      exact ⟨validGeneration nextValid _ (by omega), grouped⟩
    · have exhausted : state.generation = maxNumber := by
        have bound := committed.1.2.1
        omega
      have relation : Batch policy state commands state (abortSuccesses results) :=
        Batch.exhausted serial advances exhausted
      exact ⟨_, _, relation, committed, fun _ _ other => batchUnique relation other⟩

end FvapiProof.Store.Model
