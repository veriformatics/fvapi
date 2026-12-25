import FvapiProof.Store.Model.Basic

namespace FvapiProof.Store.Model

open FvapiSpec.Store

theorem allocateUnique {used : List String} {budget : Nat}
    {input firstRest secondRest : List Entropy}
    {first second : Except AllocationError String}
    (left : Allocate used budget input first firstRest)
    (right : Allocate used budget input second secondRest) :
    first = second ∧ firstRest = secondRest := by
  induction left with
  | empty positive => cases right; exact ⟨rfl, rfl⟩
  | unavailable positive => cases right; exact ⟨rfl, rfl⟩
  | fresh positive grammar unused =>
    cases right with
    | fresh => exact ⟨rfl, rfl⟩
    | exhausted _ member => exact False.elim (unused member)
    | collision _ _ member _ => exact False.elim (unused member)
  | exhausted grammar member =>
    cases right with
    | fresh _ _ unused => exact False.elim (unused member)
    | exhausted => exact ⟨rfl, rfl⟩
    | collision positive _ _ _ => omega
  | collision positive grammar member rest ih =>
    cases right with
    | fresh _ _ unused => exact False.elim (unused member)
    | exhausted => omega
    | collision _ _ _ relation => exact ih relation

theorem allocateTotal (used : List String) (budget : Nat) (input : List Entropy)
    (positive : 0 < budget) (valid : EntropyValid input) :
    ∃ result remaining, Allocate used budget input result remaining := by
  induction budget generalizing used input with
  | zero => omega
  | succ budget ih =>
    cases input with
    | nil => exact ⟨_, _, Allocate.empty (by omega)⟩
    | cons event rest =>
      cases event with
      | unavailable => exact ⟨_, _, Allocate.unavailable (by omega)⟩
      | candidate candidate =>
        have grammar : Hex 32 candidate := valid.2 (.candidate candidate) (by simp)
        by_cases member : candidate ∈ used
        · cases budget with
          | zero => exact ⟨_, _, Allocate.exhausted grammar member⟩
          | succ budget =>
            have restValid : EntropyValid rest :=
              ⟨valid.1, fun event found => valid.2 event (by simp [found])⟩
            rcases ih used rest (by omega) restValid with ⟨result, remaining, relation⟩
            exact ⟨result, remaining, Allocate.collision (by omega) grammar member relation⟩
        · exact ⟨_, _, Allocate.fresh (by omega) grammar member⟩

theorem allocationsUnique {state : State} {command : Command} {facts : Facts}
    {first second : Except AllocationError Selection}
    (left : Allocations state command facts first)
    (right : Allocations state command facts second) : first = second := by
  cases left <;> cases right <;> simp_all <;> grind [allocateUnique]

theorem allocationRestValid {used : List String} {budget : Nat} {input remaining : List Entropy}
    {result : Except AllocationError String} (valid : EntropyValid input)
    (relation : Allocate used budget input result remaining) : EntropyValid remaining := by
  rcases FvapiProof.Store.allocationConsumes relation with ⟨consumed, equal, _, _⟩
  refine ⟨valid.1, fun event member => valid.2 event ?_⟩
  rw [equal]
  exact List.mem_append_right consumed member

theorem allocationsTotal (state : State) (command : Command) (facts : Facts)
    (valid : facts.Valid) : ∃ result, Allocations state command facts result := by
  have entropyValid : EntropyValid facts.entropy := ⟨by simp [maxNumber], valid.2⟩
  cases row : needsRow state command <;> cases answer : needsAnswer command
  · exact ⟨_, Allocations.none row answer⟩
  · rcases allocateTotal (allocatedIds state) 8 facts.entropy (by decide) entropyValid with
      ⟨result, rest, relation⟩
    cases result with
    | error error => exact ⟨_, Allocations.firstFailure (Or.inr answer) relation⟩
    | ok id => exact ⟨_, Allocations.answer row answer relation⟩
  · rcases allocateTotal (allocatedIds state) 8 facts.entropy (by decide) entropyValid with
      ⟨result, rest, relation⟩
    cases result with
    | error error => exact ⟨_, Allocations.firstFailure (Or.inl row) relation⟩
    | ok id => exact ⟨_, Allocations.row row answer relation⟩
  · rcases allocateTotal (allocatedIds state) 8 facts.entropy (by decide) entropyValid with
      ⟨result, rest, relation⟩
    cases result with
    | error error => exact ⟨_, Allocations.firstFailure (Or.inl row) relation⟩
    | ok id =>
      rcases allocateTotal (id :: allocatedIds state) 8 rest (by decide)
          (allocationRestValid entropyValid relation) with ⟨result, remaining, second⟩
      cases result with
      | error error => exact ⟨_, Allocations.secondFailure row answer relation second⟩
      | ok answerId => exact ⟨_, Allocations.both row answer relation second⟩

theorem successUnique {state first second : State} {command : Command} {facts : Facts}
    {ids : Selection} {firstResult secondResult : Result}
    (left : Success state facts ids command first firstResult)
    (right : Success state facts ids command second secondResult) :
    first = second ∧ firstResult = secondResult := by
  cases left <;> cases right <;> simp_all <;> grind

private def errorFields : List String :=
  ["operation", "request", "answer", "change", "catalog", "entry_revision", "row_revision",
    "miss_count", "attempt_event", "attempt_number", "attempt_version"]

private def possibleErrors : List Error :=
  [.invalid, .callerReference, .staleBasis, .missingEntry, .missingRow, .revisionConflict,
    .duplicate, .idempotencyMismatch, .ownerRejected, .entropyUnavailable, .collisionExhausted] ++
    errorFields.map Error.overflow

theorem overflowFieldNamed {state : State} {field : String} (relation : OverflowField state field) :
    field ∈ errorFields := by
  simp only [OverflowField, counterPairs, List.mem_cons, Prod.mk.injEq] at relation
  simp only [errorFields, List.mem_cons]
  grind

theorem failureListed {policy : OwnerPolicy} {state : State} {command : Command} {facts : Facts}
    {error : Error} (relation : Fails policy state command facts error) :
    error ∈ possibleErrors := by
  cases relation <;> simp [possibleErrors]
  · simp [errorFields]
  · exact overflowFieldNamed (by assumption)

theorem mappedUnique {α β : Type} (key : α → β) (items : List α)
    (unique : (items.map key).Nodup) (first second : α) (left : first ∈ items)
    (right : second ∈ items) (equal : key first = key second) : first = second := by
  induction items with
  | nil => simp at left
  | cons head tail ih =>
    simp only [List.map_cons, List.nodup_cons] at unique
    rcases List.mem_cons.mp left with left | left
    · subst first
      rcases List.mem_cons.mp right with right | right
      · exact right.symm
      · exact False.elim (unique.1 (equal ▸ List.mem_map.mpr ⟨second, right, rfl⟩))
    · rcases List.mem_cons.mp right with right | right
      · subst second
        exact False.elim (unique.1 (equal ▸ List.mem_map.mpr ⟨first, left, rfl⟩))
      · exact ih unique.2 left right

theorem failureOrderInjective {policy : OwnerPolicy} {state : State} {command : Command}
    {facts : Facts} {first second : Error} (left : Fails policy state command facts first)
    (right : Fails policy state command facts second)
    (equal : errorOrder first = errorOrder second) :
    first = second := by
  have leftListed := failureListed left
  have rightListed := failureListed right
  have ordered : (possibleErrors.map errorOrder).Nodup := by decide
  exact mappedUnique errorOrder possibleErrors ordered first second leftListed rightListed equal

theorem firstFailureExists (policy : OwnerPolicy) (state : State) (command : Command)
    (facts : Facts)
    (failure : ∃ error, Fails policy state command facts error) :
    ∃ error, FirstFailure policy state command facts error := by
  classical
  have least : ∀ order, (∃ error,
      Fails policy state command facts error ∧ errorOrder error = order) →
      ∃ error, FirstFailure policy state command facts error := by
    intro order
    induction order using Nat.strongRecOn with
    | ind order ih =>
      rintro ⟨error, failed, rank⟩
      by_cases earlier : ∃ other, Fails policy state command facts other ∧ errorOrder other < order
      · rcases earlier with ⟨other, otherFailed, earlier⟩
        exact ih (errorOrder other) earlier ⟨other, otherFailed, rfl⟩
      · refine ⟨error, failed, ?_⟩
        intro other otherFailed
        have notEarlier : ¬ errorOrder other < order := fun lower =>
          earlier ⟨other, otherFailed, lower⟩
        omega
  rcases failure with ⟨error, failed⟩
  exact least (errorOrder error) ⟨error, failed, rfl⟩

theorem firstFailureUnique {policy : OwnerPolicy} {state : State} {command : Command}
    {facts : Facts} {first second : Error} (left : FirstFailure policy state command facts first)
    (right : FirstFailure policy state command facts second) : first = second :=
  failureOrderInjective left.1 right.1 (Nat.le_antisymm (left.2 second right.1)
    (right.2 first left.1))

theorem allocationsRow {state : State} {command : Command} {facts : Facts} {ids : Selection}
    (relation : Allocations state command facts (.ok ids))
    (needed : needsRow state command = true) :
    ∃ id, ids.row = some id := by
  cases relation <;> simp_all

theorem allocationsAnswer {state : State} {command : Command} {facts : Facts} {ids : Selection}
    (relation : Allocations state command facts (.ok ids)) (needed : needsAnswer command = true) :
    ∃ id, ids.answer = some id := by
  cases relation <;> simp_all

theorem idempotentHasRow {state : State} {caller key : String} {origin : Origin}
    (valid : state.Valid) (found : idempotentOrigin state caller key = some origin) :
    ∃ row, latestRow state caller origin.id = some row := by
  have member := List.mem_of_find?_eq_some found
  have selected := List.find?_some found
  simp only [Bool.and_eq_true, beq_iff_eq] at selected
  rcases valid with ⟨_, _, _, _, _, _, _, _, _, _, _, _, origins, _⟩
  rw [← selected.1.1]
  exact (origins origin member).2.1

theorem successTotal {policy : OwnerPolicy} {state : State} {command : Command} {facts : Facts}
    {ids : Selection} (valid : state.Valid) (allocation : Allocations state command facts (.ok ids))
    (noFailure : ∀ error, ¬ Fails policy state command facts error) :
    ∃ next result, Success state facts ids command next result := by
  classical
  have wellFormed : commandWellFormed facts command := by
    by_cases good : commandWellFormed facts command
    · exact good
    · exact False.elim (noFailure .invalid (Fails.invalid (Or.inl good)))
  cases command with
  | request context intent key =>
    cases replay : requestReplay state context key with
    | none =>
      obtain ⟨id, rowId⟩ := allocationsRow allocation (by simp [needsRow, replay])
      have absent : ∀ k ∈ key, idempotentOrigin state context.actor.caller k = none := by
        cases key <;> simp_all [requestReplay]
      exact ⟨_, _, Success.requestNew rowId absent rfl rfl⟩
    | some origin =>
      cases key with
      | none => simp [requestReplay] at replay
      | some key =>
        have found : idempotentOrigin state context.actor.caller key = some origin := replay
        have sameIntent : origin.intent = some intent := by
          by_cases same : origin.intent = some intent
          · exact same
          · exact False.elim (noFailure .idempotencyMismatch (Fails.intent rfl found same))
        obtain ⟨row, foundRow⟩ := idempotentHasRow valid found
        exact ⟨_, _, Success.requestReplay found sameIntent foundRow⟩
  | lookup request =>
    obtain ⟨id, answerId⟩ := allocationsAnswer allocation rfl
    cases selected : request.selected with
    | some entry =>
      have someIssuance : request.issuance.isSome = true := by
        exact (wellFormed.2.2.2.2.1).mpr (by simp [selected])
      obtain ⟨receipt, issuance⟩ := Option.isSome_iff_exists.mp someIssuance
      exact ⟨_, _, Success.lookupHit selected issuance answerId rfl⟩
    | none =>
      cases old : coalescingRow state request.context.actor.caller request.keys with
      | none =>
        obtain ⟨rowId, rowSelection⟩ := allocationsRow allocation (by
          simp [needsRow, selected, old])
        exact ⟨_, _, Success.missNew selected old rowSelection answerId rfl rfl rfl⟩
      | some row => exact ⟨_, _, Success.missCoalesce selected old answerId rfl rfl⟩
  | check request =>
    obtain ⟨id, answerId⟩ := allocationsAnswer allocation rfl
    exact ⟨_, _, Success.check answerId rfl rfl⟩
  | update request =>
    cases old : latestRow state request.context.actor.caller request.id with
    | none => exact False.elim (noFailure .missingRow (Fails.missingRow rfl old))
    | some row => exact ⟨_, _, Success.update old rfl⟩
  | admit request =>
    cases row : request.row with
    | none => exact ⟨_, _, Success.admit (Or.inl ⟨row, rfl⟩)⟩
    | some pair =>
      rcases pair with ⟨id, expected⟩
      cases old : latestRow state request.context.actor.caller id with
      | none => exact False.elim (noFailure .missingRow (Fails.missingAdmissionRow rfl row old))
      | some previous =>
        exact ⟨_, _, Success.admit (Or.inr ⟨id, expected, previous, row, old, rfl⟩)⟩
  | issue caller receipt => exact ⟨_, _, Success.issue⟩
  | semanticFailure request => exact ⟨_, _, Success.failure⟩
  | provision caller ref =>
    by_cases member : ref ∈ state.descriptors
    · exact ⟨_, _, Success.provisionExisting member⟩
    · exact ⟨_, _, Success.provisionNew member⟩
  | noop caller => exact ⟨_, _, Success.noop⟩

theorem applyUnique {policy : OwnerPolicy} {state first second : State} {command : Command}
    {facts : Facts} {firstResult secondResult : Except Error Result}
    (left : Apply policy state command facts first firstResult)
    (right : Apply policy state command facts second secondResult) :
    first = second ∧ firstResult = secondResult := by
  cases left with
  | rejected firstFailure =>
    cases right with
    | rejected secondFailure => exact ⟨rfl, congrArg Except.error
        (firstFailureUnique firstFailure secondFailure)⟩
    | accepted noFailure _ _ => exact False.elim (noFailure _ firstFailure.1)
  | accepted noFailure firstAllocation firstSuccess =>
    cases right with
    | rejected failed => exact False.elim (noFailure _ failed.1)
    | accepted _ secondAllocation secondSuccess =>
      have equal := allocationsUnique firstAllocation secondAllocation
      cases equal
      rcases successUnique firstSuccess secondSuccess with ⟨states, results⟩
      exact ⟨states, congrArg Except.ok results⟩

theorem applyModelExact : FvapiSpec.StoreCoherence.ApplyModelExact := by
  classical
  intro policy state command facts valid factsValid
  by_cases failed : ∃ error, Fails policy state command facts error
  · obtain ⟨error, first⟩ := firstFailureExists policy state command facts failed
    have relation : Apply policy state command facts state (.error error) := Apply.rejected first
    exact ⟨_, _, relation, fun _ _ other => applyUnique relation other⟩
  · have noFailure : ∀ error, ¬ Fails policy state command facts error := by
      intro error relation
      exact failed ⟨error, relation⟩
    obtain ⟨allocation, relation⟩ := allocationsTotal state command facts factsValid
    cases allocation with
    | error error =>
      cases error with
      | entropyUnavailable => exact False.elim (noFailure _ (Fails.entropy relation))
      | collisionExhausted => exact False.elim (noFailure _ (Fails.collision relation))
    | ok ids =>
      obtain ⟨next, result, success⟩ := successTotal valid relation noFailure
      have relation : Apply policy state command facts next (.ok result) :=
        Apply.accepted noFailure relation success
      exact ⟨_, _, relation, fun _ _ other => applyUnique relation other⟩

end FvapiProof.Store.Model
