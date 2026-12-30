import FvapiProof.Store.CostGuard
import FvapiRef.Store.TraversalAdm

/-! E-A40 C3b / erratum E-A54: the guard charge F (`DevBudget.chargedBytes`) and the enqueue
analysis charge A (`DevBudget.admissionBytes`). (1) `chargedBytes_le`: F ≤ the legacy counter
whenever F's resident set holds the selected keys (so C2's `legacy_le` bounds F too).
(2) `traverse_mismatch`: a length-mismatched first read ends the closure walk with the byte-free
`corrupt length` error and no cache (E-A54 (2): no loan; native evidence = the compiled
`readObject` mismatch branch + the W observer frames). -/

open private Fvapi.Store.DevBudget.observedKeys Fvapi.Store.DevBudget.sourceBytes
  Fvapi.Store.DevBudget.decodedBytes from FvapiRef.Store.DevBudget

namespace FvapiProof.Store.CostAdmission

open Fvapi.Json Fvapi.Store Fvapi.Store.Cost FvapiProof.Store.CostInput
open FvapiProof.Store.CostGuard

/-! ### (1) F ≤ the legacy counter -/

theorem recordView_fst (data : CandidateData) (k : ObjectKey) :
    (DevBudget.recordView data.observe k).1 = Fvapi.Store.DevBudget.decodedBytes data k := by
  unfold DevBudget.recordView Fvapi.Store.DevBudget.decodedBytes
  by_cases h : k.space = .blob
  · simp [h]
  · simp only [h, ↓reduceIte]
    rcases hobs : data.observe k with _ | _ | _ | b
    · rfl
    · rfl
    · rfl
    · dsimp only
      rcases hdec : Fvapi.Json.decode b with e | v <;> rfl

theorem ownedSource_le (data : CandidateData) (owned : Std.HashSet ObjectKey) (k : ObjectKey) :
    DevBudget.ownedSource data.observe owned k ≤ Fvapi.Store.DevBudget.sourceBytes data k := by
  unfold DevBudget.ownedSource Fvapi.Store.DevBudget.sourceBytes
  rcases hobs : data.observe k with _ | _ | _ | b
  · exact Nat.le_refl _
  · exact Nat.le_refl _
  · exact Nat.le_refl _
  · dsimp only
    split <;> omega

theorem sources_le (resident : Std.HashSet ObjectKey) (selected : List ObjectKey)
    (hres : ∀ k, (Std.HashSet.ofList selected).contains k = true → resident.contains k = true)
    (data : CandidateData) (owned : Std.HashSet ObjectKey) (keys : List ObjectKey) :
    keys.foldl (fun total key => total +
      if resident.contains key then 0 else DevBudget.ownedSource data.observe owned key) 0 ≤
    keys.foldl (fun total key => total +
      if (Std.HashSet.ofList selected).contains key then 0
      else Fvapi.Store.DevBudget.sourceBytes data key) 0 := by
  rw [foldl_add, foldl_add, Nat.zero_add, Nat.zero_add]
  refine sum_map_le _ _ keys (fun k _ => ?_)
  cases hr : resident.contains k
  · have hs : (Std.HashSet.ofList selected).contains k = false := by
      cases h : (Std.HashSet.ofList selected).contains k
      · rfl
      · rw [hres k h] at hr
        exact absurd hr (by decide)
    simp only [hs, Bool.false_eq_true, ↓reduceIte]
    exact ownedSource_le data owned k
  · simp only [↓reduceIte]
    exact Nat.zero_le _

/-- (1) The guard charge never exceeds the legacy counter on the same data (the selected keys
resident in both). -/
theorem chargedBytes_le (resident : Std.HashSet ObjectKey) (selected : List ObjectKey)
    (hres : ∀ k, (Std.HashSet.ofList selected).contains k = true → resident.contains k = true)
    (data : CandidateData) (header : Value) (commands : List Value) :
    DevBudget.chargedBytes sha256 resident data.observe ⟨header, []⟩ commands ≤
      DevBudget.retainedBytes sha256 selected data ⟨header, []⟩ commands := by
  rw [retainedBytes_eq]
  have hk : (commands.map (DevBudget.commandCharge sha256 data.observe)).map (fun x => x.1) =
      commands.map (Fvapi.Store.DevBudget.observedKeys sha256 data) := by
    rw [List.map_map]
    rfl
  have hd : ((commands.map (DevBudget.commandCharge sha256 data.observe)).map
    (fun x => x.2.1)).sum =
      legacyDecoded data commands := by
    rw [List.map_map, legacyDecoded, List.map_map]
    congr 1
    apply List.map_congr_left
    intro c _
    simp only [Function.comp_apply, DevBudget.commandCharge, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact recordView_fst data k
  have hsrc := sources_le resident selected hres data
    (Std.HashSet.ofList ((commands.map (DevBudget.commandCharge sha256 data.observe)).flatMap
      (fun x => x.2.2))) (inputKeys data commands)
  unfold DevBudget.chargedBytes
  simp only [hk, hd, List.map_nil, List.sum_nil, Nat.add_zero]
  rw [← inputKeys_eq]
  omega

/-! ### (2) A mismatched read ends the walk byte-free -/

/-- (2) The first read of a key whose stored length differs from the reference's assertion: the
walk returns `corrupt length` (no bytes) + the reads so far, its cache dropped. -/
theorem traverse_mismatch (hash : Hash) (observed : ObjectObservations) (fuel : Nat)
    (cache : ReadCache) (reference : ObjectRef) (rest : List VisitTask)
    (readsRev : List ObjectKey) (bytes : Bytes) (valid : reference.Valid)
    (hc : cached cache (objectKey reference) = none)
    (hobs : observed (objectKey reference) = .bytes bytes)
    (hlen : bytes.size ≠ reference.bytes) :
    traverse hash observed fuel cache (.enter reference :: rest) readsRev =
      (.error (.corrupt .length), (objectKey reference :: readsRev).reverse) := by
  have hread : readObject hash reference (.bytes bytes) = .error (.corrupt .length) := by
    simp [readObject, valid, hlen]
  unfold traverse
  simp [valid, hc, hobs, hread]

#print axioms chargedBytes_le
#print axioms traverse_mismatch
#print axioms Fvapi.Store.traverseAdmFast_spec
#print axioms Fvapi.Store.visitAdm_eq_fast

end FvapiProof.Store.CostAdmission
