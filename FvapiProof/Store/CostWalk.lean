import FvapiProof.Store.CostEdges

/-! E-A40 slice 2a (iv): the DFS charge (`visitListCharge`) is monotone in its per-read charge;
with each read charged its reference's read + edge bound and no separate edge charge it is the
bound walk (`visitListBound`). Both walks follow the same control flow (the reads' results, the
cache, the fuel), so the bound covers the walk step by step. -/

namespace FvapiProof.Store.CostWalk

open Fvapi.Json Fvapi.Store Fvapi.Store.Cost
open FvapiProof.Store.Cost FvapiProof.Store.CostJson FvapiProof.Store.CostGraph
open FvapiProof.Store.CostBound FvapiProof.Store.CostRead FvapiProof.Store.CostEdges

/-- A read charge `read'` covering `read` + the edges of the value read. -/
def Covers (hash : Hash) (read read' : ObjectRef → SourceRead → Bool → Charge)
    (edgesCost : ObjectValue → Charge) : Prop :=
  ∀ ref source held, read ref source held + (match readObject hash ref source with
    | .ok v => edgesCost v
    | .error _ => {}) ≤ read' ref source held

theorem covers_read {hash : Hash} {read read' : ObjectRef → SourceRead → Bool → Charge}
    {edgesCost : ObjectValue → Charge} (h : Covers hash read read' edgesCost)
    (ref : ObjectRef) (source : SourceRead) (held : Bool) :
    read ref source held ≤ read' ref source held :=
  le_trans' (le_add_right' _ _) (h ref source held)

theorem covers_ok {hash : Hash} {read read' : ObjectRef → SourceRead → Bool → Charge}
    {edgesCost : ObjectValue → Charge} (h : Covers hash read read' edgesCost)
    {ref : ObjectRef} {source : SourceRead} {v : ObjectValue}
    (hv : readObject hash ref source = .ok v) (held : Bool) :
    read ref source held + edgesCost v ≤ read' ref source held := by
  have := h ref source held
  rw [hv] at this
  exact this

theorem traverse_le (hash : Hash) (observed : ObjectObservations)
    (observeCost : ObjectKey → Charge) (read read' : ObjectRef → SourceRead → Bool → Charge)
    (edgesCost : ObjectValue → Charge) (fresh : ObjectRef → SourceRead → Bool)
    (h : Covers hash read read' edgesCost) :
    ∀ (fuel : Nat) (cache : FastCache) (shape : CacheShape) (tasks : List VisitTask),
    traverseFastCharge hash observed observeCost read edgesCost fresh fuel cache shape tasks ≤
      traverseFastCharge hash observed observeCost read' (fun _ => {}) fresh fuel cache shape
        tasks
  | fuel, cache, shape, [] => by
    unfold traverseFastCharge
    exact le_rfl' _
  | fuel, cache, shape, .finish key :: rest => by
    unfold traverseFastCharge
    simp only
    exact add_le_add' (le_rfl' _)
      (traverse_le hash observed observeCost read read' edgesCost fresh h fuel
        (cache.blacken key) _ rest)
  | fuel, cache, shape, .enter reference :: rest => by
    unfold traverseFastCharge
    refine add_le_add' (le_rfl' _) ?_
    split
    · exact le_rfl' _
    · simp only
      refine add_le_add' (le_rfl' _) ?_
      split
      · next entry hfind =>
        rw [add_assoc', add_assoc']
        refine add_le_add' (le_rfl' _)
          (add_le_add' (covers_read h reference _ false) ?_)
        split
        · exact le_rfl' _
        · split
          · exact le_rfl' _
          · exact traverse_le hash observed observeCost read read' edgesCost fresh h fuel cache
              shape rest
      · next hfind =>
        cases hro : readObject hash reference (observed (objectKey reference)) with
        | error e =>
          simp only
          exact add_le_add' (add_le_add' (le_rfl' _) (covers_read h reference _ true))
            (le_rfl' _)
        | ok value =>
          simp only
          split
          · next bytes hsrc =>
            split
            · exact add_le_add' (add_le_add' (le_rfl' _) (covers_read h reference _ true))
                (le_rfl' _)
            · next remaining =>
              have hcov := covers_ok h hro true
              have ih := traverse_le hash observed observeCost read read' edgesCost fresh h
                remaining (cache.push (objectKey reference) bytes) (shape.push).2
                ((valueEdges value).map VisitTask.enter ++
                  .finish (objectKey reference) :: rest)
              calc _ = observeCost (objectKey reference) +
                    (read reference (observed (objectKey reference)) true + edgesCost value) +
                    (predCharge (remaining + 1) + (shape.push).1 +
                      times (valueEdges value).length (ctor 1) + cell +
                      traverseFastCharge hash observed observeCost read edgesCost fresh
                        remaining (cache.push (objectKey reference) bytes) (shape.push).2
                        ((valueEdges value).map VisitTask.enter ++
                          .finish (objectKey reference) :: rest)) := by ac_rfl
                _ ≤ observeCost (objectKey reference) +
                    read' reference (observed (objectKey reference)) true +
                    (predCharge (remaining + 1) + (shape.push).1 +
                      times (valueEdges value).length (ctor 1) + cell +
                      traverseFastCharge hash observed observeCost read' (fun _ => {}) fresh
                        remaining (cache.push (objectKey reference) bytes) (shape.push).2
                        ((valueEdges value).map VisitTask.enter ++
                          .finish (objectKey reference) :: rest)) :=
                  add_le_add' (add_le_add' (le_rfl' _) hcov)
                    (add_le_add' (le_rfl' _) ih)
                _ = _ := by rw [add_empty']
          · exact add_le_add' (add_le_add' (le_rfl' _) (covers_read h reference _ true))
              (le_rfl' _)
termination_by fuel _ _ tasks => (fuel, tasks.length)

/-- The DFS charge of reading `references` fits the bound walk, given the decoder's linear
bound. -/
theorem visitList_le (hdec : ∀ b : ByteArray, decodeCharge b ≤ decodeRate.at b.size)
    (hash : Hash) (observed : ObjectObservations) (observeCost : ObjectKey → Charge)
    (references : List ObjectRef) :
    visitListCharge hash observed observeCost (readObjectCharge payloadAdmissibleCharge)
        valueEdgesCharge readFresh references ≤
      visitListBound hash observed observeCost references := by
  unfold visitListBound visitListCharge
  refine add_le_add' (add_le_add' (le_rfl' _) ?_) (le_rfl' _)
  exact traverse_le hash observed observeCost _ _ valueEdgesCharge readFresh
    (fun ref source held => read_edges_le hdec hash ref source held) _ _ _ _

end FvapiProof.Store.CostWalk
