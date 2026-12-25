import FvapiProof.Store.SnapshotFactoryBasic

namespace FvapiProof.Store.Snapshot

open FvapiSpec.Store FvapiSpec.StoreModel

def headIdentities (items : List IndexItem) : List EntryId :=
  items.filterMap fun item => match item with | .entryHead identity => some identity | _ => none

theorem headIdentityMembers (items : List IndexItem) (identity : EntryId) :
    identity ∈ headIdentities items ↔ IndexItem.entryHead identity ∈ items := by
  induction items with
  | nil => simp [headIdentities]
  | cons head tail ih => cases head <;> simp_all [headIdentities]

theorem headIdentitiesNodup (items : List IndexItem) (unique : items.Nodup) :
    (headIdentities items).Nodup := by
  induction items with
  | nil => simp [headIdentities]
  | cons head tail ih =>
    obtain ⟨absent, tailUnique⟩ := List.nodup_cons.mp unique
    cases head
    all_goals first | exact ih tailUnique | skip
    case entryHead identity =>
      change (identity :: headIdentities tail).Nodup
      exact List.nodup_cons.mpr ⟨fun member => absent ((headIdentityMembers tail identity).mp
        member),
        ih tailUnique⟩

theorem entryHeadMembersKnown {state : State} {items : List IndexItem}
    (indexed : IndexExact state .entryHeads items) : KnownMembers state (headIdentities items) := by
  have unique : items.Nodup := (List.pairwise_map.mp indexed.1).imp (by
    intro a b different same
    exact different (congrArg indexKey same))
  refine ⟨headIdentitiesNodup items unique, ?_⟩
  intro identity member
  have denotes := (indexed.2.2 (.entryHead identity)).mp ((headIdentityMembers items
    identity).mp member)
  obtain ⟨entry, member, same, _⟩ := denotes
  cases found : entryAt state identity with
  | some entry => exact ⟨entry, rfl⟩
  | none =>
    have absent := List.find?_eq_none.mp found entry member
    simp [same] at absent

theorem structuralCatalogKnown (state : State) (caller : String) (valid : state.Valid) :
    KnownMembers state
      ((toCollectionSelector Fvapi.Store.structuralCollectionSelector).catalog state caller) := by
  have mappedValid : (toState (fromState state)).Valid := by
    simpa only [stateSpecRoundTrip] using valid
  have checked := FvapiProof.Store.Model.indexExact (fromState state) .entryHeads mappedValid
  have verified : IndexExact state .entryHeads
      ((Fvapi.Store.index (fromState state) .entryHeads).map toIndexItem) := by
    simpa only [stateSpecRoundTrip, toIndexKind] using checked
  have mapped :
      (toCollectionSelector Fvapi.Store.structuralCollectionSelector).catalog state caller =
        headIdentities ((Fvapi.Store.index (fromState state) .entryHeads).map toIndexItem) := by
    simp only [toCollectionSelector, Fvapi.Store.structuralCollectionSelector, headIdentities,
      List.map_filterMap, List.filterMap_map, Function.comp_def]
    congr 1
    funext item
    cases item <;> rfl
  rw [mapped]
  exact entryHeadMembersKnown verified

def structuralCollectionPolicy : CollectionPolicy :=
  policyOfSelector (toCollectionSelector Fvapi.Store.structuralCollectionSelector)

theorem structuralCollectionLaws : structuralCollectionPolicy.Laws := by
  apply policyOfSelectorLaws
  · intro state caller filters valid schema
    exact structuralRowsExact state caller filters valid
  · exact structuralCatalogKnown
  · intro state caller keys hit valid
    simp [toCollectionSelector, Fvapi.Store.structuralCollectionSelector, KnownMembers]
  · intro state caller keys name valid
    simp [toCollectionSelector, Fvapi.Store.structuralCollectionSelector, KnownMembers]

theorem structuralCollectionBridge : FvapiSpec.Store.CollectionBridge
    (toCollectionSelector Fvapi.Store.structuralCollectionSelector) structuralCollectionPolicy :=
  policyOfSelectorBridge _

end FvapiProof.Store.Snapshot
