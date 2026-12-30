import FvapiProof.Store.SurfacePrivate
import Fvapi.Store.Apply
import FvapiRef.Store.Apply

open private Fvapi.Store.checkedBatch Fvapi.Store.finalizeBatch from FvapiRef.Store.Apply

namespace FvapiProof.Store.Model

private abbrev BatchAccumulator := Fvapi.Store.State ×
  List (Except Fvapi.Store.DecisionError Fvapi.Store.Effect) ×
  List (List Fvapi.Store.ObjectKey) × List (List Fvapi.Store.Entropy)

private def batchStep (run : Fvapi.Store.CheckedInput → Fvapi.Store.CheckedDecision)
    (input : Fvapi.Store.CheckedInput) (acc : BatchAccumulator) : BatchAccumulator :=
  let decision := run { input with before := acc.1 }
  match decision.outcome with
  | .ok effect => (effect.state, decision.outcome :: acc.2.1,
      decision.reads :: acc.2.2.1, decision.remaining :: acc.2.2.2)
  | _ => (acc.1, decision.outcome :: acc.2.1,
      decision.reads :: acc.2.2.1, decision.remaining :: acc.2.2.2)

private abbrev batchLoopStep (run : Fvapi.Store.CheckedInput → Fvapi.Store.CheckedDecision)
    (input : Fvapi.Store.CheckedInput) (acc : BatchAccumulator) : Id (ForInStep BatchAccumulator) :=
  let decision := run { input with before := acc.1 }
  match decision.outcome with
  | .ok effect => pure (.yield (effect.state, decision.outcome :: acc.2.1,
      decision.reads :: acc.2.2.1, decision.remaining :: acc.2.2.2))
  | _ => pure (.yield (acc.1, decision.outcome :: acc.2.1,
      decision.reads :: acc.2.2.1, decision.remaining :: acc.2.2.2))

private theorem batchLoopYields (run : Fvapi.Store.CheckedInput → Fvapi.Store.CheckedDecision) :
    batchLoopStep run = fun input acc => pure (.yield (batchStep run input acc)) := by
  funext input acc
  dsimp only [batchLoopStep, batchStep]
  cases (run { input with before := acc.1 }).outcome <;> simp

/-- Audit fold only: each serial position calls the supplied real decision; finalizer is reused. -/
def checkedBatchFold (run : Fvapi.Store.CheckedInput → Fvapi.Store.CheckedDecision)
    (base : Fvapi.Store.State) (inputs : List Fvapi.Store.CheckedInput) :
    Fvapi.Store.CheckedBatch :=
  let acc := inputs.foldl (fun acc input => batchStep run input acc) (base, [], [], [])
  let final := Fvapi.Store.finalizeBatch base acc.1 acc.2.1.reverse
  ⟨final.1, final.2.map (fun outcome => outcome.map Fvapi.Store.Effect.result),
    acc.2.2.1.reverse, acc.2.2.2.reverse⟩

theorem checkedBatchEqualsFold (run : Fvapi.Store.CheckedInput → Fvapi.Store.CheckedDecision)
    (base : Fvapi.Store.State) (inputs : List Fvapi.Store.CheckedInput) :
    Fvapi.Store.checkedBatch run base inputs = checkedBatchFold run base inputs := by
  unfold Fvapi.Store.checkedBatch
  change ((do
    let acc ← forIn inputs (base, [], [], []) (batchLoopStep run)
    match Fvapi.Store.finalizeBatch base acc.1 acc.2.1.reverse with
    | (final, outcomes) => pure ⟨final, outcomes.map (fun outcome =>
        outcome.map Fvapi.Store.Effect.result), acc.2.2.1.reverse, acc.2.2.2.reverse⟩) :
      Id Fvapi.Store.CheckedBatch).run = _
  rw [batchLoopYields, List.forIn_pure_yield_eq_foldl]
  unfold checkedBatchFold
  cases Fvapi.Store.finalizeBatch base
    (inputs.foldl (fun acc input => batchStep run input acc) (base, [], [], [])).1
    (inputs.foldl (fun acc input => batchStep run input acc) (base, [], [], [])).2.1.reverse
  rfl

theorem decideBatchEqualsFold (policy : Fvapi.Store.OwnerPolicy) (hash : Fvapi.Store.Hash)
    (base : Fvapi.Store.State) (inputs : List Fvapi.Store.CheckedInput) :
    Fvapi.Store.decideBatch policy hash base inputs =
      checkedBatchFold (Fvapi.Store.decide policy hash) base inputs :=
  checkedBatchEqualsFold _ _ _

private theorem batchStepLengths (run : Fvapi.Store.CheckedInput → Fvapi.Store.CheckedDecision)
    (input : Fvapi.Store.CheckedInput) (acc : BatchAccumulator) :
    (batchStep run input acc).2.1.length = acc.2.1.length + 1 ∧
      (batchStep run input acc).2.2.1.length = acc.2.2.1.length + 1 ∧
      (batchStep run input acc).2.2.2.length = acc.2.2.2.length + 1 := by
  dsimp only [batchStep]
  cases (run { input with before := acc.1 }).outcome <;> simp

private theorem batchFoldLengths (run : Fvapi.Store.CheckedInput → Fvapi.Store.CheckedDecision)
    (inputs : List Fvapi.Store.CheckedInput) (acc : BatchAccumulator) :
    let final := inputs.foldl (fun acc input => batchStep run input acc) acc
    final.2.1.length = acc.2.1.length + inputs.length ∧
      final.2.2.1.length = acc.2.2.1.length + inputs.length ∧
      final.2.2.2.length = acc.2.2.2.length + inputs.length := by
  induction inputs generalizing acc with
  | nil => simp
  | cons input rest ih =>
    have step := batchStepLengths run input acc
    have suffix := ih (batchStep run input acc)
    dsimp only at step suffix ⊢
    simp only [List.foldl_cons, List.length_cons]
    omega

private theorem finalizedLength (base state : Fvapi.Store.State)
    (outcomes : List (Except Fvapi.Store.DecisionError Fvapi.Store.Effect)) :
    (Fvapi.Store.finalizeBatch base state outcomes).2.length = outcomes.length := by
  unfold Fvapi.Store.finalizeBatch
  split
  · rfl
  · split <;> simp

theorem checkedBatchLengths (run : Fvapi.Store.CheckedInput → Fvapi.Store.CheckedDecision)
    (base : Fvapi.Store.State) (inputs : List Fvapi.Store.CheckedInput) :
    (Fvapi.Store.checkedBatch run base inputs).results.length = inputs.length ∧
      (Fvapi.Store.checkedBatch run base inputs).reads.length = inputs.length ∧
      (Fvapi.Store.checkedBatch run base inputs).remaining.length = inputs.length := by
  rw [checkedBatchEqualsFold]
  simp only [checkedBatchFold, List.length_map, List.length_reverse, finalizedLength]
  simpa only [List.length_nil, Nat.zero_add] using batchFoldLengths run inputs (base, [], [], [])

theorem decideBatchLengths (policy : Fvapi.Store.OwnerPolicy) (hash : Fvapi.Store.Hash)
    (base : Fvapi.Store.State) (inputs : List Fvapi.Store.CheckedInput) :
    (Fvapi.Store.decideBatch policy hash base inputs).results.length = inputs.length ∧
      (Fvapi.Store.decideBatch policy hash base inputs).reads.length = inputs.length ∧
      (Fvapi.Store.decideBatch policy hash base inputs).remaining.length = inputs.length :=
  checkedBatchLengths _ _ _

end FvapiProof.Store.Model
