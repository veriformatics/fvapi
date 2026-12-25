import FvapiProof.Store.Model.TransitionBridge
import FvapiProof.Store.HistModel

namespace FvapiProof.Store.Model

open FvapiSpec.Store FvapiSpec.StoreModel

private theorem optionMapEq {α β : Type} (forward : α → β) (back : β → α)
    (roundtrip : ∀ value, back (forward value) = value) (left right : Option α) :
    left.map forward = right.map forward ↔ left = right := by
  constructor
  · intro equal
    have mapped := congrArg (Option.map back) equal
    simpa only [Option.map_map, Function.comp_def, roundtrip, Option.map_id'] using mapped
  · exact congrArg (Option.map forward)

@[simp] theorem fromRowStateEq (left right : RowState) :
    fromRowState left = fromRowState right ↔ left = right := by
  constructor
  · intro equal
    simpa only [rowStateSpecRoundTrip] using congrArg toRowState equal
  · exact congrArg fromRowState

@[simp] theorem fromOriginKindEq (left right : OriginKind) :
    fromOriginKind left = fromOriginKind right ↔ left = right := by
  constructor
  · intro equal
    simpa only [originKindSpecRoundTrip] using congrArg toOriginKind equal
  · exact congrArg fromOriginKind

@[simp] theorem fromRowStateBeq (left right : RowState) :
    (fromRowState left == fromRowState right) = (left == right) := by
  change decide (fromRowState left = fromRowState right) = decide (left = right)
  simp only [fromRowStateEq]

@[simp] theorem fromOriginKindBeq (left right : OriginKind) :
    (fromOriginKind left == fromOriginKind right) = (left == right) := by
  change decide (fromOriginKind left = fromOriginKind right) = decide (left = right)
  simp only [fromOriginKindEq]

@[simp] theorem fromKeysBeq (left right : Keys) :
    (fromKeys left == fromKeys right) = (left == right) := by
  have mapped := keysBeq (fromKeys left) (fromKeys right)
  simpa only [keysSpecRoundTrip] using mapped.symm

@[simp] theorem fromIntentEq (left right : Intent) :
    fromIntent left = fromIntent right ↔ left = right := by
  constructor
  · intro equal
    simpa only [intentSpecRoundTrip] using congrArg toIntent equal
  · exact congrArg fromIntent

@[simp] theorem fromIntentSomeEq (left : Option Intent) (right : Intent) :
    left.map fromIntent = some (fromIntent right) ↔ left = some right :=
  optionMapEq _ _ intentSpecRoundTrip left (some right)

@[simp] theorem fromResolvedOptionEq (left right : Option Resolved) :
    left.map fromResolved = right.map fromResolved ↔ left = right :=
  optionMapEq _ _ resolvedSpecRoundTrip _ _

@[simp] theorem fromEntryOptionEq (left right : Option EntryId) :
    left.map fromEntryId = right.map fromEntryId ↔ left = right :=
  optionMapEq _ _ entryIdSpecRoundTrip _ _

@[simp] theorem latestAttemptFrom (past : List Attempt) (number : Nat) :
    Fvapi.Store.latestAttempt (Fvapi.Store.Hist.ofList (past.map fromAttempt)) number =
      (latestAttempt past number).map fromAttempt := by
  simp [FvapiProof.Store.TierB.latestAttempt_listMeaning, latestAttempt, ← List.map_reverse,
    List.find?_map, Function.comp_def, fromAttempt]

@[simp] theorem attemptCountFrom (past : List Attempt) :
    Fvapi.Store.attemptCount (Fvapi.Store.Hist.ofList (past.map fromAttempt)) =
      attemptCount past := by
  simp [FvapiProof.Store.TierB.attemptCount_listMeaning, attemptCount, List.map_map,
    Function.comp_def, fromAttempt]

@[simp] theorem attemptShapeFrom (attempt : Attempt) :
    (fromAttempt attempt).Shape ↔ attempt.Shape := by
  cases state : attempt.state <;>
    simp [Fvapi.Store.Attempt.Shape, Attempt.Shape, fromAttempt, fromAttemptState, state,
      Fvapi.Store.maxNumber, maxNumber]

@[simp] theorem attemptEvolutionFrom (past : List Attempt) (next : Attempt) :
    Fvapi.Store.AttemptEvolution (Fvapi.Store.Hist.ofList (past.map fromAttempt))
        (fromAttempt next) ↔
      AttemptEvolution past next := by
  simp only [Fvapi.Store.AttemptEvolution, AttemptEvolution, attemptShapeFrom,
    FvapiProof.Store.Hist.length_ofList, List.length_map, latestAttemptFrom, attemptCountFrom]
  cases chosen : latestAttempt past next.number <;> simp [chosen, fromAttempt]

@[simp] theorem rowShapeFrom (row : Row) : (fromRow row).Shape ↔ row.Shape := by
  simp only [Fvapi.Store.Row.Shape, Row.Shape, fromRow, fromOrigin,
    FvapiProof.Store.Hist.mem_ofList, FvapiProof.Store.TierB.eventsExact_listMeaning,
    FvapiProof.Store.Hist.toList_ofList, List.forall_mem_map, List.length_map,
    attemptShapeFrom, List.map_map, Function.comp_def]
  cases state : row.state <;> cases kind : row.origin.kind <;>
    simp [fromRowState, fromOriginKind, fromAttempt, Fvapi.Store.Hex, Hex,
      Fvapi.Store.lowerHex, lowerHex, Fvapi.Store.Between, Between,
      Fvapi.Store.maxNumber, maxNumber]

@[simp] theorem currentRowsFrom (state : State) :
    Fvapi.Store.currentRows (fromState state) = (currentRows state).map fromRow := by
  have mapped := congrArg (List.map fromRow) (currentRowsExact (fromState state))
  simpa only [List.map_map, Function.comp_def, rowRoundTrip, stateSpecRoundTrip,
    List.map_id'] using mapped

@[simp] theorem openBindingFrom (state : State) (old : Row) (request : Update) :
    Fvapi.Store.OpenBindingPreserved (fromState state) (fromRow old) (fromUpdate request) ↔
      OpenBindingPreserved state old request := by
  simp only [Fvapi.Store.OpenBindingPreserved, FvapiProof.Store.TierB.currentRows_all_eq,
    OpenBindingPreserved, currentRowsFrom,
    List.all_map, Function.comp_def, fromRow, fromOrigin, fromUpdate]
  have misses : Fvapi.Store.OriginKind.miss = fromOriginKind OriginKind.miss := rfl
  have queued : Fvapi.Store.RowState.queued = fromRowState RowState.queued := rfl
  have proving : Fvapi.Store.RowState.beingProved = fromRowState RowState.beingProved := rfl
  simp only [misses, queued, proving, fromRowStateBeq, fromOriginKindBeq, fromKeysBeq]

@[simp] theorem attemptAppendFrom (old : Row) (next : Attempt) :
    Fvapi.Store.AttemptAppend (fromRow old) (fromAttempt next) ↔ AttemptAppend old next :=
  attemptEvolutionFrom old.attempts next

@[simp] theorem updateStructureFrom (state : State) (facts : Facts) (old : Row)
    (request : Update) :
    Fvapi.Store.UpdateStructure (fromState state) (fromFacts facts) (fromRow old)
      (fromUpdate request) ↔ UpdateStructure state facts old request := by
  simp only [Fvapi.Store.UpdateStructure, UpdateStructure, openBindingFrom,
    ← fromUpdateRow, rowShapeFrom]
  simp only [fromUpdate, Option.mem_def, Option.map_eq_some_iff, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, attemptAppendFrom]
  have requests : Fvapi.Store.OriginKind.request = fromOriginKind OriginKind.request := rfl
  simp [fromRow, fromOrigin, fromResolved, fromFacts, fromState, fromCounters,
    requests, fromOriginKindEq, fromRowStateEq]

@[simp] theorem fromAdmissionRow (state : State) (old : Row) (request : Admission) (now : Nat) :
    fromRow ({ old with
      revision := old.revision + 1
      state := .added
      entry := some request.entry.identity
      reason := none
      attempts := old.attempts ++ request.attempt.toList
      seq := state.counters.change + 1
      updated := now } : Row) =
    ({ fromRow old with
      revision := old.revision + 1
      state := .added
      entry := some (fromAdmission request).entry.identity
      reason := none
      attempts := (fromRow old).attempts ++ (fromAdmission request).attempt.toList
      seq := (fromState state).counters.change + 1
      updated := now } : Fvapi.Store.Row) := by
  cases chosen : request.attempt <;>
    simp [chosen, fromRow, fromAdmission, fromEntry, fromRowState, fromState, fromCounters]

theorem commandStructureFrom (state : State) (facts : Facts) (command : Command) :
    Fvapi.Store.commandStructure (fromState state) (fromFacts facts) (fromCommand command) ↔
      commandStructure state facts command := by
  cases command <;>
    simp only [Fvapi.Store.commandStructure, commandStructure, fromCommand, latestRowFrom,
      Option.mem_def, Option.map_eq_some_iff, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, updateStructureFrom]
  all_goals first | rfl | skip
  case request =>
    rw [requestReplayFrom, Option.isNone_map]
    rfl
  all_goals
    simp [fromFacts, fromLookup, fromAdmission, fromContext, fromActor, fromEntry]
  all_goals first | (intros; rfl) | skip
  case admit request =>
    have rowBridge (old : Row) := rowShapeFrom ({ old with
      revision := old.revision + 1
      state := .added
      entry := some request.entry.identity
      reason := none
      attempts := old.attempts ++ request.attempt.toList
      seq := state.counters.change + 1
      updated := facts.now } : Row)
    simp only [fromAdmissionRow state _ request facts.now] at rowBridge
    simp only [fromAdmission, fromEntry, fromEntryId] at rowBridge
    intros received admitted receipt
    apply and_congr Iff.rfl
    exact forall_congr' fun id => forall_congr' fun revision =>
      imp_congr_right fun _ => forall_congr' fun old => imp_congr_right fun _ =>
        and_congr Iff.rfl (rowBridge old)

end FvapiProof.Store.Model
