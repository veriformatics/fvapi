import Fvapi.Store.Graph
import FvapiRef.Store.GraphChecks

namespace Fvapi.Store

open Fvapi.Json

/-- Namespace/digest selects cached bytes; each typed record view decodes with its expected kind. -/
def cacheWorld (cache : ReadCache) : World := {
  bytes := fun ref => (cached cache (objectKey ref)).map CacheEntry.bytes
  records := fun ref => do
    let item ← cached cache (objectKey (.record ref))
    match decodeRecord ref.kind item.bytes with
    | .ok payload => some payload
    | .error _ => none
}

def cacheSource (cache : ReadCache) : ObjectObservations := fun key =>
  match cached cache key with
  | none => .missing
  | some entry => .bytes entry.bytes

def recordCrossValid (hash : Hash) (state : State) (world : World)
    (entry : CacheEntry) : Bool :=
  match entry.key.space with
  | .blob => true
  | .record =>
    match Fvapi.Json.decode entry.bytes with
    | .error _ => false
    | .ok envelope =>
      match kindOfName (textAt envelope "kind") with
      | none => false
      | some kind =>
        match decodeRecord kind entry.bytes with
        | .error _ => false
        | .ok payload => crossRecord hash state world kind payload

def logicalMeaning (state : State) (address : AddressMap) (world : World)
    (logical : LogicalRef) : Bool :=
  let ref := address logical
  match world.records ref with
  | none => false
  | some payload => meaning state address world logical ref payload

/-- Reuse the canonical traversal; only its reachable subset participates in graph facts. -/
def ConstructionValid (hash : Hash) (input : CheckedInput) (proposal : State)
    (cache : ReadCache) : Prop :=
  match (visitList hash (cacheSource cache) [] (candidateRoots input proposal)).1 with
  | .error _ => False
  | .ok reachable =>
    let world := cacheWorld cache
    (commandValues input.command).all (fun value =>
      decide (PayloadAdmissible value.1 value.2) &&
        crossRecord hash proposal world value.1 value.2) = true ∧
    ((proposal.authority.drop input.before.authority.length).flatMap Event.roots).all
      (logicalMeaning proposal input.address world) = true ∧
    deliveryEventsExact proposal input.address = true ∧
    reachable.all (recordCrossValid hash proposal world) = true ∧
    ProvisionPayloadExact input.before input.command world ∧
    reachable.all (structuralCallerMatches world input.before.founder) = true

instance constructionValidDecidable (hash : Hash) (input : CheckedInput) (proposal : State)
    (cache : ReadCache) : Decidable (ConstructionValid hash input proposal cache) := by
  unfold ConstructionValid
  cases (visitList hash (cacheSource cache) [] (candidateRoots input proposal)).1 with
  | error _ => exact inferInstanceAs (Decidable False)
  | ok _ => infer_instance

def constructionValid : ConstructionChecker := fun hash input proposal cache =>
  decide (ConstructionValid hash input proposal cache)

theorem constructionValid_iff (hash : Hash) (input : CheckedInput) (proposal : State)
    (cache : ReadCache) : constructionValid hash input proposal cache = true ↔
      ConstructionValid hash input proposal cache := by
  simp only [constructionValid, decide_eq_true_eq]

end Fvapi.Store
