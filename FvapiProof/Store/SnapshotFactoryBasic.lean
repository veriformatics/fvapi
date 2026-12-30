import FvapiRef.Store.ReadValues
import FvapiProof.Store.SnapshotReadBridge
import FvapiProof.Store.SnapshotPageBounds

open private Fvapi.Store.selectedRows from FvapiRef.Store.ReadValues

namespace FvapiProof.Store.Snapshot

open FvapiSpec.Store FvapiSpec.StoreModel FvapiProof.Store.Formats

def policyOfSelector (select : CollectionSelector) : CollectionPolicy where
  rows := fun state caller filters rows => rows = select.rows state caller filters
  catalog := fun state caller members => members = select.catalog state caller
  otherMatches := fun state caller keys hit members => members = select.otherMatches state
    caller keys hit
  keyMatches := fun state caller keys name members => members = select.keyMatches state caller
    keys name

theorem policyOfSelectorBridge (select : CollectionSelector) :
    FvapiSpec.Store.CollectionBridge select (policyOfSelector select) := by
  exact ⟨fun _ _ _ _ _ _ => Iff.rfl, fun _ _ _ _ => Iff.rfl,
    fun _ _ _ _ _ _ => Iff.rfl, fun _ _ _ _ _ _ => Iff.rfl⟩

theorem policyOfSelectorLaws (select : CollectionSelector)
    (rows : ∀ state caller filters, state.Valid → Denotes (purposeFilterSchema .rows) filters →
      (select.rows state caller filters).Nodup ∧ ∀ row,
        row ∈ select.rows state caller filters ↔ row ∈ currentRows state ∧ row.caller = caller ∧
          (∀ wanted ∈ member filters "state", wanted = .str (rowStateName row.state)))
    (catalog : ∀ state caller, state.Valid → KnownMembers state (select.catalog state caller))
    (otherMatches : ∀ state caller keys hit, state.Valid →
      KnownMembers state (select.otherMatches state caller keys hit))
    (keyMatches : ∀ state caller keys name, state.Valid →
      KnownMembers state (select.keyMatches state caller keys name)) :
    (policyOfSelector select).Laws := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro state caller filters valid schema
    obtain ⟨unique, members⟩ := rows state caller filters valid schema
    exact ⟨select.rows state caller filters, rfl, unique, members, fun _ same => same⟩
  · intro state caller valid
    exact ⟨select.catalog state caller, rfl, catalog state caller valid, fun _ same => same⟩
  · intro state caller keys hit valid
    exact ⟨select.otherMatches state caller keys hit, rfl,
      otherMatches state caller keys hit valid, fun _ same => same⟩
  · intro state caller keys name valid
    exact ⟨select.keyMatches state caller keys name, rfl,
      keyMatches state caller keys name valid, fun _ same => same⟩

theorem stateRowsNodup {state : State} (valid : state.Valid) : state.revisions.Nodup := by
  obtain ⟨_, _, _, _, _, _, _, _, _, sequence, _⟩ := valid
  have unique : (state.revisions.map Row.seq).Nodup := by
    rw [sequence]
    exact List.nodup_range'
  exact (List.pairwise_map.mp unique).imp (by
    intro a b different same
    exact different (congrArg Row.seq same))

theorem optionalEqualExact (filters : Fvapi.Json.Value) (key : String) (actual : Fvapi.Json.Value) :
    Fvapi.Store.optionalEqual filters key actual =
      decide (∀ wanted ∈ member filters key, wanted = actual) := by
  unfold Fvapi.Store.optionalEqual
  rw [← member_equal]
  cases member filters key <;> simp [eq_comm]

theorem structuralRowsExact (state : State) (caller : String) (filters : Fvapi.Json.Value)
    (valid : state.Valid) :
    let rows := (toCollectionSelector Fvapi.Store.structuralCollectionSelector).rows state
      caller filters
    rows.Nodup ∧ ∀ row, row ∈ rows ↔ row ∈ currentRows state ∧ row.caller = caller ∧
      (∀ wanted ∈ member filters "state", wanted = .str (rowStateName row.state)) := by
  let expected := (currentRows state).filter fun row => decide (row.caller = caller ∧
    ∀ wanted ∈ member filters "state", wanted = .str (rowStateName row.state))
  have current := FvapiProof.Store.Model.currentRowsExact (fromState state)
  simp only [stateSpecRoundTrip] at current
  have selected : (Fvapi.Store.selectedRows (fromState state) caller filters).map toRow =
    expected := by
    unfold expected Fvapi.Store.selectedRows
    rw [← current, List.filter_map]
    congr 1
    congr 1
    funext row
    by_cases same : row.caller = caller <;>
      simp [toRow, optionalEqualExact, same, row_state_name_exact]
  have perm : ((toCollectionSelector Fvapi.Store.structuralCollectionSelector).rows state caller
    filters).Perm
      expected := by
    unfold toCollectionSelector Fvapi.Store.structuralCollectionSelector
    rw [← selected]
    exact (List.mergeSort_perm _ _).map toRow
  refine ⟨?_, ?_⟩
  · have currentUnique : (currentRows state).Nodup := (stateRowsNodup valid).filter _
    have expectedUnique : expected.Nodup := currentUnique.filter _
    exact expectedUnique.perm perm.symm
  · intro row
    rw [perm.mem_iff]
    simp [expected]

end FvapiProof.Store.Snapshot
