import Fvapi.Store.Objects
import Fvapi.Store.GraphValues
import Fvapi.Store.GraphChecks
import Fvapi.Store.Traversal
import Fvapi.Store.TraversalFast

namespace Fvapi.Store

open Fvapi.Json

structure CheckedInput where
  before : State
  command : Command
  facts : Facts
  address : AddressMap
  objects : ObjectObservations

/-- The public decision supplies this complete raw-candidate construction check. -/
abbrev ConstructionChecker := Hash → CheckedInput → State → ReadCache → Bool

def commandValues : Command → List (Kind × Value)
  | .request context _ _ => [(.requestContent, context.content)]
  | .lookup request => [(.requestContent, request.context.content)] ++
      request.issuance.toList.map (fun value => (.deliveryReceipt, value))
  | .check request => [(.requestContent, request.context.content), (.deliveryReceipt,
    request.issuance)]
  | .update request => [(.requestContent, request.context.content)] ++
      request.attempt.toList.map (fun attempt =>
        (.rowAttempt, attemptValue request.context.actor.caller request.id attempt))
  | .admit request => [(.requestContent, request.context.content),
      (.entryRevision, request.entry.payload), (.admissionReceipt, request.receipt)] ++
      (request.row.toList.flatMap fun row => request.attempt.toList.map fun attempt =>
        (.rowAttempt, attemptValue request.context.actor.caller row.1 attempt))
  | .issue _ receipt => [(.deliveryReceipt, receipt)]
  | .semanticFailure request => [(.requestContent, request.context.content)]
  | .provision _ _ | .noop _ => []

def commandContext : Command → Option Context
  | .request context _ _ => some context | .lookup request => some request.context
  | .check request => some request.context | .update request => some request.context
  | .admit request => some request.context | .semanticFailure request => some request.context
  | _ => none

def explicitReferences : Command → List ObjectRef
  | .provision _ ref => [.record ref]
  | .check request => [.blob request.input, .blob request.output] ++
      (match request.verification with | .certificate ref => [.blob ref] | _ => [])
  | _ => []

def candidateRoots (input : CheckedInput) (proposal : State) : List ObjectRef :=
  ((commandContext input.command).toList.flatMap fun context =>
    [.blob context.actor.scope, .blob context.actor.policy]) ++
  (commandValues input.command).flatMap (fun value => references value.2) ++
  explicitReferences input.command ++
  ((proposal.authority.drop input.before.authority.length).flatMap Event.roots).map
    (fun logical => .record (input.address logical))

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
    match Fvapi.Json.decode entry.bytes.toByteArray with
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

def ProvisionPayloadExact (state : State) (command : Command) (world : World) : Prop :=
  match command with
  | .provision _ reference =>
    ∃ payload, world.records reference = some payload ∧
      textAt payload "caller_id" = state.founder
  | _ => True

instance provisionPayloadExactDecidable (state : State) (command : Command) (world : World) :
    Decidable (ProvisionPayloadExact state command world) := by
  cases command with
  | provision caller reference =>
    unfold ProvisionPayloadExact
    cases observed : world.records reference with
    | none => exact isFalse (by rintro ⟨_, impossible, _⟩; simp [observed] at impossible)
    | some payload =>
      exact decidable_of_iff (textAt payload "caller_id" = state.founder) (by simp [observed])
  | request _ _ _ => exact isTrue trivial
  | lookup _ => exact isTrue trivial
  | check _ => exact isTrue trivial
  | update _ => exact isTrue trivial
  | admit _ => exact isTrue trivial
  | issue _ _ => exact isTrue trivial
  | semanticFailure _ => exact isTrue trivial
  | noop _ => exact isTrue trivial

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
