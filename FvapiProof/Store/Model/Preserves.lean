import FvapiProof.Store.Model.Apply

namespace FvapiProof.Store.Model

open FvapiSpec.Store

theorem acceptedGuards {policy : OwnerPolicy} {state next : State} {command : Command}
    {facts : Facts} {result : Result}
    (relation : Apply policy state command facts next (.ok result)) :
    commandWellFormed facts command ∧ commandStructure state facts command ∧
      callerBindings state command ∧ ¬ basisInvalid state command ∧
      ownerAllowed policy state command ∧ ∀ field, ¬ OverflowField next field := by
  classical
  cases relation with
  | accepted noFailure allocation success =>
    have wellFormed : commandWellFormed facts command := by
      by_cases good : commandWellFormed facts command
      · exact good
      · exact False.elim (noFailure _ (Fails.invalid (Or.inl good)))
    have structural : commandStructure state facts command := by
      by_cases good : commandStructure state facts command
      · exact good
      · exact False.elim (noFailure _ (Fails.invalid (Or.inr good)))
    have bindings : callerBindings state command := by
      by_cases good : callerBindings state command
      · exact good
      · exact False.elim (noFailure _ (Fails.binding good))
    have owner : ownerAllowed policy state command := by
      by_cases good : ownerAllowed policy state command
      · exact good
      · exact False.elim (noFailure _ (Fails.owner good))
    exact ⟨wellFormed, structural, bindings, fun bad => noFailure _ (Fails.basis bad), owner,
      fun field bad => noFailure _ (Fails.overflow allocation success bad)⟩

theorem successStep {state next : State} {command : Command} {facts : Facts}
    {ids : Selection} {result : Result} (relation : Success state facts ids command next result) :
    next = state ∨ ∃ event, next.generation = state.generation ∧
      next.counters.operation = state.counters.operation + 1 ∧
      next.authority = state.authority ++ [event] ∧ event.generation = state.generation + 1 := by
  cases relation
  all_goals first | exact Or.inl rfl | exact Or.inr ⟨_, rfl, rfl, rfl, rfl⟩

theorem applyStep {policy : OwnerPolicy} {state next : State} {command : Command} {facts : Facts}
    {result : Except Error Result} (relation : Apply policy state command facts next result) :
    next = state ∨ ∃ event, next.generation = state.generation ∧
      next.counters.operation = state.counters.operation + 1 ∧
      next.authority = state.authority ++ [event] ∧ event.generation = state.generation + 1 := by
  cases relation with
  | rejected => exact Or.inl rfl
  | accepted _ _ success => exact successStep success

theorem applyGeneration {policy : OwnerPolicy} {state next : State} {command : Command}
    {facts : Facts} {result : Except Error Result}
    (relation : Apply policy state command facts next result) :
    next.generation = state.generation := by
  rcases applyStep relation with equal | ⟨event, generation, _⟩
  · rw [equal]
  · exact generation

theorem applyOperation {policy : OwnerPolicy} {state next : State} {command : Command}
    {facts : Facts} {result : Except Error Result}
    (relation : Apply policy state command facts next result) :
    state.counters.operation ≤ next.counters.operation := by
  rcases applyStep relation with equal | ⟨_, _, operation, _⟩
  · simp [equal]
  · omega

theorem applyNoEffectsIdentity {policy : OwnerPolicy} {state next : State} {command : Command}
    {facts : Facts} {result : Except Error Result}
    (relation : Apply policy state command facts next result)
    (same : next.counters.operation = state.counters.operation) : next = state := by
  rcases applyStep relation with equal | ⟨_, _, operation, _⟩
  · exact equal
  · omega

end FvapiProof.Store.Model
