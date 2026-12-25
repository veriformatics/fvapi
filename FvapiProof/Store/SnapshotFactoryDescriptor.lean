import FvapiProof.Store.SnapshotFactoryStructural

namespace FvapiProof.Store.Snapshot

open FvapiSpec.Store FvapiSpec.StoreModel

def descriptorSelector (source : State) (caller collection : String) (filters : Fvapi.Json.Value)
    (members : List EntryId) : CollectionSelector :=
  toCollectionSelector (Fvapi.Store.descriptorCollectionSelector (fromState source) caller
    collection
    filters (members.map fromEntryId))

def descriptorCollectionPolicy (source : State) (caller collection : String)
    (filters : Fvapi.Json.Value) (members : List EntryId) : CollectionPolicy :=
  policyOfSelector (descriptorSelector source caller collection filters members)

theorem descriptorCollectionBridge (source : State) (caller collection : String)
    (filters : Fvapi.Json.Value) (members : List EntryId) : FvapiSpec.Store.CollectionBridge
    (descriptorSelector source caller collection filters members)
    (descriptorCollectionPolicy source caller collection filters members) :=
      policyOfSelectorBridge _

theorem descriptorCollectionLaws (source : State) (caller collection : String)
    (filters : Fvapi.Json.Value) (members : List EntryId) (known : KnownMembers source members) :
    (descriptorCollectionPolicy source caller collection filters members).Laws := by
  apply policyOfSelectorLaws
  · intro state owner queryFilters valid schema
    simpa only [descriptorSelector, toCollectionSelector, Fvapi.Store.descriptorCollectionSelector]
      using structuralRowsExact state owner queryFilters valid
  · intro state owner valid
    simpa only [descriptorSelector, toCollectionSelector, Fvapi.Store.descriptorCollectionSelector]
      using structuralCatalogKnown state owner valid
  · intro state owner keys hit valid
    by_cases selected : fromState state = fromState source ∧ owner = caller ∧
        collection = "other_matches" ∧
        Fvapi.Store.keysValue (fromKeys keys) = Fvapi.Store.field filters "keys" ∧
        Fvapi.Store.entryValue (fromEntryId hit) = Fvapi.Store.field filters "hit"
    · have same := congrArg toState selected.1
      have same : state = source := by simpa only [stateSpecRoundTrip] using same
      subst state
      simpa [descriptorSelector, toCollectionSelector, Fvapi.Store.descriptorCollectionSelector,
        selected, List.map_map, Function.comp_def] using known
    · simp [descriptorSelector, toCollectionSelector, Fvapi.Store.descriptorCollectionSelector,
        selected, KnownMembers]
  · intro state owner keys name valid
    by_cases selected : fromState state = fromState source ∧ owner = caller ∧
        collection = "key_matches" ∧
        Fvapi.Store.keysValue (fromKeys keys) = Fvapi.Store.field filters "keys" ∧
        name = Fvapi.Store.textAt filters "key_name"
    · have same := congrArg toState selected.1
      have same : state = source := by simpa only [stateSpecRoundTrip] using same
      subst state
      simpa [descriptorSelector, toCollectionSelector, Fvapi.Store.descriptorCollectionSelector,
        selected, List.map_map, Function.comp_def] using known
    · simp [descriptorSelector, toCollectionSelector, Fvapi.Store.descriptorCollectionSelector,
        selected, KnownMembers]

end FvapiProof.Store.Snapshot
