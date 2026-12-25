import FvapiSpec.Store.Startup

/-! Q13: the public pure decision validates raw candidate observations + constructor/reference
agreement before exposing an effect. Typed Apply/Batch are private proposal mechanisms. -/
namespace FvapiSpec.Store

open Fvapi.Json

structure CheckedInput where
  before : State
  command : Command
  facts : Facts
  address : AddressMap
  objects : ObjectObservations

inductive DecisionError where
  | semantic (error : Error)
  | object (error : ReadError)
  deriving Repr, DecidableEq

structure Effect where
  state : State
  result : Result

/-- These are untrusted values; validation does not trust a pre-decoded Value or a reference. -/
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

def ProvisionPayloadExact (state : State) (command : Command) (world : World) : Prop :=
  match command with
  | .provision _ reference =>
    ∃ payload, world.records reference = some payload ∧
      textAt payload "caller_id" = state.founder
  | _ => True

/-- Whole referenced graphs, every supplied payload, and the generated compound effect agree.
The base is an already validated private handle; new raw references are never membership grants. -/
def ConstructionValid (hash : Hash) (input : CheckedInput) (proposal : State)
    (cache : ReadCache) : Prop :=
  ∃ world, CacheWorld cache world ∧
    ClosureValid hash world (candidateRoots input proposal) ∧
    (∀ value ∈ commandValues input.command,
      PayloadAdmissible value.1 value.2 ∧ CrossRecord hash proposal world value.1 value.2) ∧
    (∀ logical ∈ (proposal.authority.drop input.before.authority.length).flatMap Event.roots,
      ∃ payload, Meaning proposal input.address world logical (input.address logical) payload) ∧
    DeliveryEventExact proposal input.address ∧
    (∀ ref, Reachable world (candidateRoots input proposal) (.record ref) →
      ∀ payload, world.records ref = some payload → CrossRecord hash proposal world ref.kind
        payload) ∧
    ProvisionPayloadExact input.before input.command world ∧
    StructuralCallerExact input.before.founder world (candidateRoots input proposal)

inductive PublicDecision (policy : OwnerPolicy) (hash : Hash) (input : CheckedInput) :
    Except DecisionError Effect → List ObjectKey → Prop
  | semanticError {error : Error} : Apply policy input.before input.command input.facts
      input.before (.error error) →
      PublicDecision policy hash input (.error (.semantic error)) []
  | objectError {proposal : State} {result : Result} {error : ReadError} {reads : List ObjectKey} :
      Apply policy input.before input.command input.facts proposal (.ok result) →
      VisitList hash input.objects [] (candidateRoots input proposal) (.error error) reads →
      PublicDecision policy hash input (.error (.object error)) reads
  | constructionError {proposal : State} {result : Result} {cache : ReadCache}
      {reads : List ObjectKey} :
      Apply policy input.before input.command input.facts proposal (.ok result) →
      VisitList hash input.objects [] (candidateRoots input proposal) (.ok cache) reads →
      ¬ ConstructionValid hash input proposal cache →
      PublicDecision policy hash input (.error (.semantic .callerReference)) reads
  | effect {proposal : State} {result : Result} {cache : ReadCache} {reads : List ObjectKey} :
      Apply policy input.before input.command input.facts proposal (.ok result) →
      VisitList hash input.objects [] (candidateRoots input proposal) (.ok cache) reads →
      ConstructionValid hash input proposal cache →
      PublicDecision policy hash input (.ok ⟨proposal, result⟩) reads

/-- A failed candidate never changes semantic state; unrelated later commands continue. -/
inductive PublicSerial (policy : OwnerPolicy) (hash : Hash) :
    State → List CheckedInput → State → List (Except DecisionError Result) → Prop
  | nil {state : State} : PublicSerial policy hash state [] state []
  | rejected {state final : State} {input : CheckedInput} {rest : List CheckedInput}
      {error : DecisionError} {reads : List ObjectKey} {results : List (Except DecisionError
        Result)} :
      PublicDecision policy hash { input with before := state } (.error error) reads →
      PublicSerial policy hash state rest final results →
      PublicSerial policy hash state (input :: rest) final (.error error :: results)
  | accepted {state final : State} {input : CheckedInput} {rest : List CheckedInput}
      {effect : Effect} {reads : List ObjectKey} {results : List (Except DecisionError Result)} :
      PublicDecision policy hash { input with before := state } (.ok effect) reads →
      PublicSerial policy hash effect.state rest final results →
      PublicSerial policy hash state (input :: rest) final (.ok effect.result :: results)

def abortPublicSuccesses (results : List (Except DecisionError Result)) :
    List (Except DecisionError Result) :=
  results.map fun result => match result with
    | .ok _ => .error (.semantic (.overflow "generation"))
    | .error error => .error error

inductive PublicBatch (policy : OwnerPolicy) (hash : Hash) (state : State)
    (inputs : List CheckedInput) : State → List (Except DecisionError Result) → Prop
  | noEffects {next : State} {results : List (Except DecisionError Result)} :
      PublicSerial policy hash state inputs next results →
      next.counters.operation = state.counters.operation → PublicBatch policy hash state inputs
        state results
  | committed {next : State} {results : List (Except DecisionError Result)} :
      PublicSerial policy hash state inputs next results → state.counters.operation <
        next.counters.operation →
      state.generation < maxNumber →
      PublicBatch policy hash state inputs { next with generation := state.generation + 1 } results
  | exhausted {next : State} {results : List (Except DecisionError Result)} :
      PublicSerial policy hash state inputs next results → state.counters.operation <
        next.counters.operation →
      state.generation = maxNumber → PublicBatch policy hash state inputs state
        (abortPublicSuccesses results)

end FvapiSpec.Store
