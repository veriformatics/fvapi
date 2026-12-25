import FvapiProof.Store.SurfaceAccepted

namespace FvapiProof.Store.Model

open FvapiSpec.Store

/-- Total inert proposal needs the early guards, not an assumption excluding its own overflow. -/
theorem successTotalBeforeOverflow {policy : OwnerPolicy} {state : State} {command : Command}
    {facts : Facts} {ids : Selection} (valid : state.Valid)
    (allocation : Allocations state command facts (.ok ids))
    (wellFormed : commandWellFormed facts command)
    (noIntent : ¬ Fails policy state command facts .idempotencyMismatch)
    (noMissingRow : ¬ Fails policy state command facts .missingRow) :
    ∃ next result, Success state facts ids command next result := by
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
          · exact False.elim (noIntent (Fails.intent rfl found same))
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
    | none => exact False.elim (noMissingRow (Fails.missingRow rfl old))
    | some row => exact ⟨_, _, Success.update old rfl⟩
  | admit request =>
    cases row : request.row with
    | none => exact ⟨_, _, Success.admit (Or.inl ⟨row, rfl⟩)⟩
    | some pair =>
      rcases pair with ⟨id, expected⟩
      cases old : latestRow state request.context.actor.caller id with
      | none => exact False.elim (noMissingRow (Fails.missingAdmissionRow rfl row old))
      | some previous =>
        exact ⟨_, _, Success.admit (Or.inr ⟨id, expected, previous, row, old, rfl⟩)⟩
  | issue caller receipt => exact ⟨_, _, Success.issue⟩
  | semanticFailure request => exact ⟨_, _, Success.failure⟩
  | provision caller ref =>
    by_cases member : ref ∈ state.descriptors
    · exact ⟨_, _, Success.provisionExisting member⟩
    · exact ⟨_, _, Success.provisionNew member⟩
  | noop caller => exact ⟨_, _, Success.noop⟩

#print axioms successTotalBeforeOverflow

end FvapiProof.Store.Model
