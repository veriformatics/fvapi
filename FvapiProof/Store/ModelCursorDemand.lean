import FvapiProof.Store.ModelDemand
import Fvapi.Store.Read

open private Fvapi.Store.emitBoundPage Fvapi.Store.emitBoundPageDemand from Fvapi.Store.Read

/-! W4 (E-A41/E-A26 over C23/C24): the resumable cursor-page evaluators — each cursor handle
through a suspended `EntropyDemand` — equal the pure page traces over the realized entropy tape:
the run's result + untouched suffix = the trace's value or failure + its remaining tape. -/
namespace FvapiProof.Store.ModelCursorDemand

open Fvapi.Store FvapiProof.Store.ModelDemand

theorem bind_pure {α β : Type} (v : α) (k : α → EntropyDemand β) :
    (pure v >>= k : EntropyDemand β) = k v := rfl

/-- A page trace's outcome as a demand run reports it. -/
def ofTrace : Except PageFailure (ReadState × Fvapi.Json.Value × List Entropy) →
    Except RuntimeError (ReadState × Fvapi.Json.Value) × List Entropy
  | .error failure => (.error failure.error, failure.remaining)
  | .ok (reads, value, remaining) => (.ok (reads, value), remaining)

theorem emitBoundPageDemand_run (limits : Limits) (reads : ReadState) (bound : BoundCollection)
    (position limit budget now : Nat) (tape : List Entropy) :
    (Fvapi.Store.emitBoundPageDemand limits reads bound position limit budget now).run tape =
      ofTrace (Fvapi.Store.emitBoundPage limits reads bound position limit budget now tape) := by
  simp only [Fvapi.Store.emitBoundPageDemand, Fvapi.Store.emitBoundPage, BoundCollection.page]
  by_cases g : limit = 0 ∨ 1000 < limit ∨ budget = 0 ∨ maxNumber < budget ∨
      bound.items.length < position
  · simp only [g, ↓reduceIte]
    rfl
  · simp only [g, ↓reduceIte, BoundCollection.retained]
    generalize 512 + (Fvapi.Json.print bound.context.filters).size +
      (Fvapi.Json.print (Fvapi.Json.Value.arr bound.items)).size = retained
    split
    · rfl
    · rename_i next _
      simp only [ReadState.room]
      by_cases hv : bound.context.Valid
      · simp only [hv, not_true_eq_false, ↓reduceIte]
        by_cases hexp : maxNumber < now + limits.cursorLifetime
        · simp only [hexp, ↓reduceIte]
          rfl
        · simp only [hexp, ↓reduceIte]
          cases hres : reserve limits reads.usage
              { cursorCount := 1, cursorBytes := retained, pinnedBytes := bound.pinned } with
          | error resource => rfl
          | ok used =>
            dsimp only
            simp only [allocateCursorTrace, hv, not_true_eq_false, false_or, hexp, ↓reduceIte]
            by_cases hnext : maxNumber < next
            · simp only [hnext, ↓reduceIte]
              rfl
            · simp only [hnext, ↓reduceIte]
              cases hres' : reserve limits (cursorUsage reads.cursors)
                  { cursorCount := 1, cursorBytes := retained, pinnedBytes := bound.pinned } with
              | error resource => rfl
              | ok used' =>
                dsimp only
                rw [run_allocateDemand_bind]
                generalize ((allocateDemand (List.map Cursor.handle reads.cursors) 8).run
                  tape).1.2 = consumed
                generalize allocate (List.map Cursor.handle reads.cursors) 8 tape = out
                obtain ⟨allocation, rest⟩ := out
                cases allocation with
                | error e => cases e <;> rfl
                | ok handle =>
                  dsimp only
                  rw [bind_pure]
                  simp only [ReadState.install]
                  cases hinst : installCursor reads.cursors ⟨handle, bound.context, next,
                    now + limits.cursorLifetime, retained, bound.pinned⟩ with
                  | error e =>
                    simp only [hinst, Except.mapError, Bind.bind, Except.bind]
                    rfl
                  | ok cursors =>
                    simp only [hinst, Except.mapError, Bind.bind, Except.bind]
                    rfl
      · simp only [hv, not_false_eq_true, ↓reduceIte]
        rfl

theorem continuePageDemand_run (limits : Limits) (reads : ReadState)
    (instanceId handle caller collection : String) (filter : Fvapi.Json.Value)
    (pin : Option String) (limit budget now : Nat) (tape : List Entropy) :
    (continuePageDemand limits reads instanceId handle caller collection filter pin limit budget
        now).run tape =
      ofTrace (continuePageTrace limits reads instanceId handle caller collection filter pin limit
        budget now tape) := by
  simp only [continuePageDemand, continuePageTrace, ReadState.resume]
  cases purposeOfCollection collection with
  | none => rfl
  | some purpose =>
    cases reads.cursors.find? (fun cursor => cursor.handle == handle) with
    | none => rfl
    | some found =>
      dsimp only
      cases reads.collections.find? (fun bound =>
          bound.context.collectionId == found.context.collectionId) with
      | none => rfl
      | some bound =>
        dsimp only
        by_cases g : bound.context.instanceId ≠ instanceId ∨ bound.context.caller ≠ caller ∨
            bound.context.purpose ≠ purpose ∨ bound.context.filters ≠ filter ∨
            pin.any (fun source => source != bound.sourcePin)
        · simp only [g, ↓reduceIte]
          rfl
        · simp only [g, ↓reduceIte]
          cases cursor reads.cursors now handle bound.context with
          | invalid => rfl
          | valid position => exact emitBoundPageDemand_run limits reads _ _ limit budget now tape

/-- A first page's cursor tail: the bound page, then the new collection id recorded. -/
theorem first_tail (limits : Limits) (reads : ReadState) (bound : BoundCollection)
    (limit budget now collectionId : Nat) (tape : List Entropy) :
    (Fvapi.Store.emitBoundPageDemand limits reads bound 0 limit budget now >>= fun result =>
        pure (result.map fun x => ({ x.1 with lastCollection := collectionId }, x.2))).run tape =
      ofTrace (do
        let (reads', result, remaining) ←
          Fvapi.Store.emitBoundPage limits reads bound 0 limit budget now tape
        pure ({ reads' with lastCollection := collectionId }, result, remaining)) := by
  rw [run_bindM, emitBoundPageDemand_run]
  cases Fvapi.Store.emitBoundPage limits reads bound 0 limit budget now tape with
  | error f => rfl
  | ok x => rfl

theorem firstPageDemand_run (limits : Limits) (reads : ReadState) (pin : ReadPin)
    (data : CandidateData) (caller collection : String) (filter : Fvapi.Json.Value)
    (owner : Option BlobRef) (position limit budget now : Nat) (tape : List Entropy) :
    (firstPageDemand limits reads pin data caller collection filter owner position limit budget
        now).run tape =
      ofTrace (firstPageTrace limits reads pin data caller collection filter owner position limit
        budget now tape) := by
  simp only [firstPageDemand]
  cases hp : purposeOfCollection collection with
  | none =>
    simp only [firstPageTrace, hp]
    cases readCollection pin.root data caller collection filter owner with
    | error e => rfl
    | ok items =>
      simp only [Except.mapError, Bind.bind, Except.bind]
      by_cases hc : position > items.length ∨ limit = 0 ∨ 1000 < limit ∨ budget = 0
      · simp only [hc, ↓reduceIte]
        rfl
      · simp only [hc, ↓reduceIte]
        rfl
  | some purpose =>
    simp only [firstPageTrace, hp]
    cases readCollection pin.root data caller collection filter owner with
    | error e => rfl
    | ok items =>
      dsimp only
      rw [bind_pure]
      by_cases hpos : position ≠ 0
      · simp only [ne_eq, hpos, not_false_eq_true, ↓reduceIte]
        rfl
      · simp only [hpos, ↓reduceIte]
        cases counter reads.lastCollection 1 with
        | error e => rfl
        | ok value =>
          dsimp only
          rw [bind_pure]
          exact first_tail limits reads _ limit budget now value tape

#print axioms emitBoundPageDemand_run
#print axioms firstPageDemand_run
#print axioms continuePageDemand_run

end FvapiProof.Store.ModelCursorDemand
