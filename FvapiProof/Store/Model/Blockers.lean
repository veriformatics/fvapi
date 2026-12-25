import FvapiSpec.Store

namespace FvapiProof.Store.Blockers

open FvapiSpec.Store

/-- A missing attempts target has an explicit outcome in the pinned snapshot. -/
theorem missingAttemptsReturnsMissingRow (hash : Hash) (limits : Limits)
    (policy : CollectionPolicy) (snapshot : SnapshotData) (query : Query)
    (queryValid : query.Valid)
    (represented : Representation hash limits snapshot.state snapshot.address
      snapshot.world snapshot.root)
    (attempts : query.collection = .attempts) (emptyRows : snapshot.state.revisions = []) :
    SnapshotRead hash limits policy snapshot query (.error .missingRow) := by
  apply SnapshotRead.missing queryValid represented
  simp only [missingTarget, attempts, emptyRows, List.any_nil, Bool.false_eq_true, ↓reduceIte]

private theorem malformedEntropyNoAllocation (used : List String) (budget : Nat)
    (result : Except AllocationError String) (remaining : List Entropy) :
    ¬ Allocate used budget [.candidate "bad"] result remaining := by
  intro relation
  have malformed : ¬ Hex 32 "bad" := by
    intro h
    have size : "bad".utf8ByteSize = 3 := rfl
    have length := h.1
    omega
  cases relation with
  | fresh _ grammar _ => exact malformed grammar
  | exhausted grammar _ => exact malformed grammar
  | collision _ grammar _ _ => exact malformed grammar

private theorem fittingReservationNoError (limits : Limits) (used add : Usage)
    (fits : UsageFits limits used add) (resource : Resource) :
    ¬ Reservation limits used add (.error resource) := by
  intro reservation
  cases reservation with
  | busy exhausted _ =>
    rcases fits with ⟨commands, retained, reply, handles, cursor, pinned⟩
    cases resource <;> simp only [Exhausted] at exhausted <;> omega

/-- Malformed facts have no allocation relation; conformance excludes this input domain. -/
theorem malformedCursorEntropyHasNoOutcome (limits : Limits) (context : CursorContext)
    (valid : context.Valid) (clock : limits.cursorLifetime ≤ maxNumber)
    (fits : UsageFits limits {} ⟨0, 0, 0, 1, 0, 0⟩)
    (result : Except PinError (Cursor × List Entropy)) :
    ¬ CursorAllocation limits [] 0 context 0 0 0 [.candidate "bad"] result := by
  intro relation
  cases relation with
  | invalid bad => exact bad.elim (fun bad => bad valid) (by simp [maxNumber])
  | overflow _ _ tooLarge => omega
  | busy _ _ _ reservation =>
    exact fittingReservationNoError limits {} ⟨0, 0, 0, 1, 0, 0⟩ fits _ reservation
  | entropyError _ _ _ _ allocation => exact malformedEntropyNoAllocation _ _ _ _ allocation
  | collisionError _ _ _ _ allocation => exact malformedEntropyNoAllocation _ _ _ _ allocation
  | ok _ _ _ _ allocation => exact malformedEntropyNoAllocation _ _ _ _ allocation

theorem malformedCursorEntropyExcluded : ¬ EntropyValid [.candidate "bad"] := by
  intro valid
  have grammar := valid.2 (.candidate "bad") (by simp)
  have size : "bad".utf8ByteSize = 3 := rfl
  have length := grammar.1
  omega

/-- The actual cursor conformance domain includes the validated-fact requirement. -/
example (surface : PureSurface) : AllocationExactFor surface =
    ((∀ old amount result, surface.counter old amount = result ↔ CounterOutcome old amount result) ∧
      (∀ limits used add result, surface.reserve limits used add = result ↔
        Reservation limits used add result) ∧
      ∀ limits table now context position retained pinned entropy result, limits.Valid →
        CursorTableValid table → EntropyValid entropy →
        (surface.allocateCursor limits table now context position retained pinned entropy = result ↔
          CursorAllocation limits table now context position retained pinned entropy result)) := rfl

/-- E-A17 stays structural even when the owning admission predicate permits everything. -/
theorem unprovisionedAdmissionBinding (policy : OwnerPolicy) (state : State)
    (admission : Admission) (facts : Facts)
    (absent : ¬ CommittedChallenge state admission.receipt) :
    Fails policy state (.admit admission) facts .callerReference := by
  apply Fails.binding
  intro binding
  exact absent binding.2.1

theorem stagedProvisionInsufficient (state : State) (receipt : Fvapi.Json.Value)
    (staged : ∀ event ∈ state.authority, event.command = "provision" →
      state.generation < event.generation) : ¬ CommittedChallenge state receipt := by
  rintro ⟨reference, _, _, _, _, event, member, tag, committed, _⟩
  have later := staged event member tag
  omega

end FvapiProof.Store.Blockers
