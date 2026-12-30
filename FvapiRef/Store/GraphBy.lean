import Fvapi.Store.GraphBy
import FvapiRef.Store.CacheIndex
import FvapiRef.Store.GenIndex

namespace Fvapi.Store

open Fvapi.Json

def meaningBy (gen : GenOracle) (state : State) (address : AddressMap) (world : World)
    (logical : LogicalRef) (ref : AnyRecordRef) (payload : Value) : Bool :=
  match logical with
  | .row caller id revision =>
    if ¬ (ref = address logical ∧ world.records ref = some payload) then false
    else decide (ref.kind = .rowRevision) && state.revisions.any (fun row =>
      decide (row.caller = caller ∧ row.id = id ∧ row.revision = revision ∧
        payload = rowValue address (field payload "attempts") row) &&
      (match historyItemsBy gen world (field payload "attempts") (.attempts caller id) with
       | none => false
       | some items =>
          let expected := row.attempts.map (attemptValue caller id)
          relatedLists (fun item event => recordCheck world item fun stored =>
            decide (stored = event)) items expected))
  | _ => meaning state address world logical ref payload

def recordCrossValidBy (gen : GenOracle) (hash : Hash) (state : State) (world : World)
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
        | .ok payload => crossRecordBy gen hash state world kind payload

def logicalMeaningBy (gen : GenOracle) (state : State) (address : AddressMap) (world : World)
    (logical : LogicalRef) : Bool :=
  let ref := address logical
  match world.records ref with
  | none => false
  | some payload => meaningBy gen state address world logical ref payload

/-- `constructionValid` with the generation oracle: the same visit, conjuncts and order. -/
def constructionValidBy (gen : GenOracle) (hash : Hash) (input : CheckedInput)
    (proposal : State) (cache : ReadCache) : Bool :=
  match (visitList hash (cacheSource cache) [] (candidateRoots input proposal)).1 with
  | .error _ => false
  | .ok reachable =>
    let world := cacheWorld cache
    (commandValues input.command).all (fun value =>
        decide (PayloadAdmissible value.1 value.2) &&
          crossRecordBy gen hash proposal world value.1 value.2) &&
      ((proposal.authority.drop input.before.authority.length).flatMap Event.roots).all
        (logicalMeaningBy gen proposal input.address world) &&
      deliveryEventsExact proposal input.address &&
      reachable.all (recordCrossValidBy gen hash proposal world) &&
      decide (ProvisionPayloadExact input.before input.command world) &&
      reachable.all (structuralCallerMatches world input.before.founder)

/-- Store walks SW-K4a: `constructionValidBy` over the first walk's cache keyed once per decision
(the second visit's source + every record check read the index); `@[csimp]` below. -/
def constructionValidByK (gen : GenOracle) (hash : Hash) (input : CheckedInput)
    (proposal : State) (cache : ReadCache) : Bool :=
  let index := cacheIndexOf cache
  match (visitList hash (cacheSourceIdx index) [] (candidateRoots input proposal)).1 with
  | .error _ => false
  | .ok reachable =>
    let world := cacheWorldIdx index
    (commandValues input.command).all (fun value =>
        decide (PayloadAdmissible value.1 value.2) &&
          crossRecordBy gen hash proposal world value.1 value.2) &&
      ((proposal.authority.drop input.before.authority.length).flatMap Event.roots).all
        (logicalMeaningBy gen proposal input.address world) &&
      deliveryEventsExact proposal input.address &&
      reachable.all (recordCrossValidBy gen hash proposal world) &&
      decide (ProvisionPayloadExact input.before input.command world) &&
      reachable.all (structuralCallerMatches world input.before.founder)

/-- Unconditional: the keyed views = `cacheSource` / `cacheWorld` on every cache. -/
@[csimp] theorem constructionValidBy_eq_keyed : @constructionValidBy = @constructionValidByK := by
  funext gen hash input proposal cache
  simp only [constructionValidBy, constructionValidByK, cacheSourceIdx_eq, cacheWorldIdx_eq]

/-- The driver's construction checker: the indexed generation oracle over the batch base. -/
def constructionValidIdx (gens : GenIndex) (rows : RowIndex) (base : State) :
    ConstructionChecker := fun hash input proposal cache =>
  constructionValidBy (expectedStreamGenerationIdx gens rows base proposal) hash input proposal
    cache

/-- Store walks SW-K7: `constructionValidByK` with the delivery conjunct over the serial step's NEW
suffixes (`deliveryEventsStep`); every other conjunct, the keyed cache and the visit order kept. -/
def constructionValidStepK (gen : GenOracle) (hash : Hash) (input : CheckedInput)
    (proposal : State) (cache : ReadCache) : Bool :=
  let index := cacheIndexOf cache
  match (visitList hash (cacheSourceIdx index) [] (candidateRoots input proposal)).1 with
  | .error _ => false
  | .ok reachable =>
    let world := cacheWorldIdx index
    (commandValues input.command).all (fun value =>
        decide (PayloadAdmissible value.1 value.2) &&
          crossRecordBy gen hash proposal world value.1 value.2) &&
      ((proposal.authority.drop input.before.authority.length).flatMap Event.roots).all
        (logicalMeaningBy gen proposal input.address world) &&
      deliveryEventsStep input.before proposal input.address &&
      reachable.all (recordCrossValidBy gen hash proposal world) &&
      decide (ProvisionPayloadExact input.before input.command world) &&
      reachable.all (structuralCallerMatches world input.before.founder)

/-- Store walks SW-K7: the driver's construction checker = `constructionValidIdx` with the NEW-step
delivery conjunct (equal on the driver's serial chain: `FvapiProof.Store.K7Chain`). -/
def constructionValidStep (gens : GenIndex) (rows : RowIndex) (base : State) :
    ConstructionChecker := fun hash input proposal cache =>
  constructionValidStepK (expectedStreamGenerationIdx gens rows base proposal) hash input proposal
    cache

/-- Store walks SW-A6: `constructionValidStepK` with the NEW-root meaning conjunct over the serial
step's delta (`logicalMeaningStep`); every other conjunct, the visit, the keyed cache and the order
kept (the K7 delivery step included). -/
def constructionValidA6K (gen : GenOracle) (count : Row → Nat) (hash : Hash)
    (input : CheckedInput) (proposal : State) (cache : ReadCache) : Bool :=
  let index := cacheIndexOf cache
  match (visitList hash (cacheSourceIdx index) [] (candidateRoots input proposal)).1 with
  | .error _ => false
  | .ok reachable =>
    let world := cacheWorldIdx index
    (commandValues input.command).all (fun value =>
        decide (PayloadAdmissible value.1 value.2) &&
          crossRecordBy gen hash proposal world value.1 value.2) &&
      ((proposal.authority.drop input.before.authority.length).flatMap Event.roots).all
        (logicalMeaningStep gen input.before proposal input.address world count) &&
      deliveryEventsStep input.before proposal input.address &&
      reachable.all (recordCrossValidBy gen hash proposal world) &&
      decide (ProvisionPayloadExact input.before input.command world) &&
      reachable.all (structuralCallerMatches world input.before.founder)

end Fvapi.Store
