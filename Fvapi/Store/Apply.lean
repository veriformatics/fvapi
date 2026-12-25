import Fvapi.Store.Allocation
import Fvapi.Store.EntropyDemand
import Fvapi.Store.Checked
import Fvapi.Store.Candidates
import Fvapi.Store.Graph
import Fvapi.Store.Traversal
import Fvapi.Store.TraversalFast

namespace Fvapi.Store

open Fvapi.Json

private def missing (s : State) : Command → Option Error
  | .lookup request =>
      if request.selected.any (fun e => (entryAt s e).isNone) then some .missingEntry else none
  | .check request => if (entryAt s request.entry).isNone then some .missingEntry else none
  | .update request =>
      if (latestRow s request.context.actor.caller request.id).isNone then some .missingRow
      else none
  | .admit request =>
      if request.row.any (fun row =>
          (latestRow s request.context.actor.caller row.1).isNone) then some .missingRow else none
  | _ => none

private def conflicts (s : State) : Command → Option Error
  | .update request =>
      if (latestRow s request.context.actor.caller request.id).any
          (fun old => old.revision != request.expected) then some .revisionConflict else none
  | .admit request =>
      if latestEntryRevision s request.entry.identity.id ≠ request.expected ∨
          request.row.any (fun row =>
            (latestRow s request.context.actor.caller row.1).any
              (fun old => old.revision != row.2)) then
        some .revisionConflict
      else if request.expected < maxNumber ∧ (entryAt s request.entry.identity).isSome then
        some .duplicate
      else if request.expected < maxNumber ∧
          request.entry.identity.revision ≠ request.expected + 1 then some .revisionConflict
      else none
  | .issue _ receipt =>
      if s.deliveries.any (fun pair => decide (pair.2 = receipt)) then some .duplicate else none
  | _ => none

private def mismatchedIntent (s : State) : Command → Bool
  | .request context intent key =>
      (requestReplay s context key).any fun origin => origin.intent != some intent
  | _ => false

private def propose (s : State) (c : Command) (facts : Facts) (ids : Selection) :
    Except Error (State × Result) := do
  match c with
  | .request context intent key =>
    match requestReplay s context key with
    | some origin =>
      let row ← require (latestRow s context.actor.caller origin.id)
      return (extend s "request-replay" context.actor.caller
        [auditFor s context "request" 202 "replay"] [] [] [] [] [] [] [], .replay row)
    | none =>
      let id ← require ids.row
      let origin := newOrigin s context id .request (intentKeys intent) (some intent) key
      let row := firstRow s origin facts.now
      return (extend s "request-created" context.actor.caller
        [auditFor s context "request" 202 "queued"] [origin] [row] [] [] [] [] [], .created row)
  | .lookup request =>
    let id ← require ids.answer
    let answer := Answer.mk request.context.actor.caller id (s.counters.request + 1)
      facts.now request.basis (.lookup request.keys request.selected)
    match request.selected with
    | some _ =>
      let receipt ← require request.issuance
      return (extend s "lookup-hit" request.context.actor.caller
        [auditFor s request.context "lookup" 200 "hit"] [] [] [] [answer] [] [receipt] [],
        .answer answer none)
    | none =>
      match coalescingRow s request.context.actor.caller request.keys with
      | some old =>
        let row := incrementMiss s old facts.now
        return (extend s "lookup-miss-coalesce" request.context.actor.caller
          [auditFor s request.context "lookup" 404 "miss"] [] [row] [] [answer] [] [] [],
          .answer answer (some row))
      | none =>
        let rowId ← require ids.row
        let origin := newOrigin s request.context rowId .miss request.keys none none
        let row := firstRow s origin facts.now
        return (extend s "lookup-miss-new" request.context.actor.caller
          [auditFor s request.context "lookup" 404 "miss"] [origin] [row] [] [answer] [] [] [],
          .answer answer (some row))
  | .check request =>
    let id ← require ids.answer
    let answer := Answer.mk request.context.actor.caller id (s.counters.request + 1)
      facts.now request.basis (.check request.entry request.spec request.input request.output
        request.accept request.full request.verification)
    let outcome := if request.verification = .failed then "verification_failed"
      else if request.accept then "accept" else "reject"
    return (extend s "check-answer" request.context.actor.caller
      [auditFor s request.context "check" 200 outcome] [] [] [] [answer] [] [request.issuance] [],
      .answer answer none)
  | .update request =>
    let old ← require (latestRow s request.context.actor.caller request.id)
    let row := updateRow s old request facts.now
    return (extend s "row-update" request.context.actor.caller
      [auditFor s request.context request.action 200 "row_updated"] [] [row] [] [] [] [] [],
      .updated row)
  | .admit request =>
    let rows ← match request.row with
      | none => pure []
      | some (id, _) => do
        let old ← require (latestRow s request.context.actor.caller id)
        pure [{ old with
          revision := old.revision + 1
          state := .added
          entry := some request.entry.identity
          reason := none
          attempts := old.attempts ++ request.attempt.toList
          seq := s.counters.change + 1
          updated := facts.now }]
    return (extend s "admit" request.context.actor.caller
      [auditFor s request.context "admit" 200 "admitted"] [] rows [request.entry] []
      [(request.entry.identity, request.receipt)] [] [],
      .admitted request.entry.identity rows.head?)
  | .issue caller receipt =>
    return (extend s "issue-reference" caller [] [] [] [] [] [] [receipt] [], .issued)
  | .semanticFailure request =>
    return (extend s "semantic-failure" request.context.actor.caller
      [auditFor s request.context request.route request.status request.outcome]
      [] [] [] [] [] [] [],
      .recordedFailure request.status request.outcome)
  | .provision caller ref =>
    return (if ref ∈ s.descriptors then s
      else extend s "provision" caller [] [] [] [] [] [] [] [ref], .provisioned ref)
  | .noop _ => return (s, .noop)

private def overflowing (next : State) (command : Command) : Option String :=
  let checks := (counterPairs next).map (fun pair => (pair.1, decide (maxNumber < pair.2))) ++
    [("entry_revision", match command with
      | .admit request => request.expected == maxNumber | _ => false),
     ("row_revision", next.revisions.any (fun row => maxNumber < row.revision)),
     ("miss_count", next.revisions.any (fun row => maxNumber < row.count)),
     ("attempt_event", next.revisions.any (fun row => maxNumber < row.attempts.length)),
     ("attempt_number", next.revisions.any (fun row => maxNumber < attemptCount row.attempts)),
     ("attempt_version", next.revisions.any (fun row =>
       row.attempts.any (fun attempt => maxNumber < attempt.version)))]
  (checks.find? Prod.snd).map Prod.fst

/-- `overflowing`'s checks, in its order, as a closed list (built once at initialization):
`overflowing` builds its check list per call — 528 B (`counterPairs`' 5 pairs + the 6 literal
pairs, each with its cons; Tier B M4 T2). -/
private def overflowChecks : List (String × (State → Command → Bool)) :=
  [("operation", fun next _ => decide (maxNumber < next.counters.operation)),
   ("request", fun next _ => decide (maxNumber < next.counters.request)),
   ("answer", fun next _ => decide (maxNumber < next.counters.answer)),
   ("change", fun next _ => decide (maxNumber < next.counters.change)),
   ("catalog", fun next _ => decide (maxNumber < next.counters.catalog)),
   ("entry_revision", fun _ command => match command with
      | .admit request => request.expected == maxNumber | _ => false),
   ("row_revision", fun next _ => next.revisions.any (fun row => maxNumber < row.revision)),
   ("miss_count", fun next _ => next.revisions.any (fun row => maxNumber < row.count)),
   ("attempt_event", fun next _ => next.revisions.any (fun row => maxNumber < row.attempts.length)),
   ("attempt_number", fun next _ =>
      next.revisions.any (fun row => maxNumber < attemptCount row.attempts)),
   ("attempt_version", fun next _ => next.revisions.any (fun row =>
      row.attempts.any (fun attempt => maxNumber < attempt.version)))]

private def overflowingFast (next : State) (command : Command) : Option String :=
  (overflowChecks.find? fun check => check.2 next command).map Prod.fst

@[csimp] private theorem overflowing_eq_fast : @overflowing = @overflowingFast := by
  funext next command
  show ((overflowChecks.map fun check => (check.1, check.2 next command)).find? Prod.snd).map
    Prod.fst = _
  rw [List.find?_map, Option.map_map]
  rfl

/-- Inert typed proposal. All public paths also validate its exact physical construction. -/
private def typedProposal (policy : OwnerPolicy) (state : State)
    (command : Command) (facts : Facts) :
    State × Except Error Result × List Entropy := Id.run do
  let reject (error : Error) (remaining := facts.entropy) := (state, .error error, remaining)
  if ¬ facts.Valid ∨ ¬ commandWellFormed facts command ∨ ¬ commandStructure state facts command then
    return reject .invalid
  if ¬ callerBindings state command then return reject .callerReference
  if basisInvalid state command then return reject .staleBasis
  if let some error := missing state command then return reject error
  if let some error := conflicts state command then return reject error
  if mismatchedIntent state command then return reject .idempotencyMismatch
  if ¬ ownerAllowed policy state command then return reject .ownerRejected
  let (allocation, remaining) := allocateCommand state command facts
  match allocation with
  | .error error => return reject (allocationError error) remaining
  | .ok ids =>
    match propose state command facts ids with
    | .error error => return reject error remaining
    | .ok (next, result) =>
      if let some field := overflowing next command then return reject (.overflow field) remaining
      return (next, .ok result, remaining)

/-- Startup replay's typed step: reviewed `ReplayFrom` steps typed `Batch structuralPolicy`, so
`Startup.reconstruct` re-derives committed authority through the frozen typed transition and
checks closure/meaning/cross-record/history/view agreement once over the final state. Fixed to
the structural policy and yielding only an accepted state, it is no mutation path: live
mutations go through `decide`/`decideBatch` (tables:108). -/
def replayTyped (before : State) (command : Command) (facts : Facts) : Option State :=
  match typedProposal structuralPolicy before command facts with
  | (next, .ok _, _) => some next
  | _ => none

private def checkedWith (construction : ConstructionChecker) (policy : OwnerPolicy)
    (hash : Hash) (input : CheckedInput) : CheckedDecision :=
  let (proposal, result, remaining) := typedProposal policy input.before input.command input.facts
  match result with
  | .error error => ⟨.error (.semantic error), [], remaining⟩
  | .ok result =>
    let (loaded, reads) := visitList hash input.objects [] (candidateRoots input proposal)
    match loaded with
    | .error error => ⟨.error (.object error), reads, remaining⟩
    | .ok cache =>
      if construction hash input proposal cache then ⟨.ok ⟨proposal, result⟩, reads, remaining⟩
      else ⟨.error (.semantic .callerReference), reads, remaining⟩

private def finalizeBatch (base state : State) (outcomes : List (Except DecisionError Effect)) :
    State × List (Except DecisionError Effect) :=
  if state.counters.operation = base.counters.operation then (base, outcomes)
  else if base.generation < maxNumber then
    ({ state with generation := base.generation + 1 }, outcomes)
  else (base, outcomes.map fun outcome => match outcome with
    | .ok _ => .error (.semantic (.overflow "generation"))
    | .error error => .error error)

/-- `finalizeBatch` for any per-command record (`finalizeBatch_eq_outcomes`). -/
private def finalizeOutcomes {α : Type} (base state : State)
    (outcomes : List (Except DecisionError α)) : State × List (Except DecisionError α) :=
  if state.counters.operation = base.counters.operation then (base, outcomes)
  else if base.generation < maxNumber then
    ({ state with generation := base.generation + 1 }, outcomes)
  else (base, outcomes.map fun outcome => match outcome with
    | .ok _ => .error (.semantic (.overflow "generation"))
    | .error error => .error error)

private theorem finalizeBatch_eq_outcomes (base state : State)
    (outcomes : List (Except DecisionError Effect)) :
    finalizeBatch base state outcomes = finalizeOutcomes base state outcomes := by
  unfold finalizeBatch finalizeOutcomes
  split
  · rfl
  · split
    · rfl
    · congr 2
      funext outcome
      cases outcome <;> rfl

private def checkedBatch (run : CheckedInput → CheckedDecision)
    (base : State) (inputs : List CheckedInput) : CheckedBatch := Id.run do
  let mut state := base
  let mut outcomes : List (Except DecisionError Effect) := []
  let mut reads : List (List ObjectKey) := []
  let mut remaining : List (List Entropy) := []
  for input in inputs do
    let decision := run { input with before := state }
    reads := decision.reads :: reads
    remaining := decision.remaining :: remaining
    outcomes := decision.outcome :: outcomes
    if let .ok effect := decision.outcome then state := effect.state
  let (final, finalized) := finalizeBatch base state outcomes.reverse
  return ⟨final, finalized.map (fun outcome => outcome.map Effect.result),
    reads.reverse, remaining.reverse⟩

/-- The only mutation decision: inert typed proposal → canonical closure → complete joins. -/
def decide (policy : OwnerPolicy) (hash : Hash) (input : CheckedInput) : CheckedDecision :=
  checkedWith constructionValid policy hash input

/-- A byte factory sees an inert proposal; no candidate data escapes a failed public decision. -/
def decidePrepared (policy : OwnerPolicy) (hash : Hash) (before : State) (command : Command)
    (facts : Facts) (base : CandidateData)
    (build : CandidateData → State → Result → Except ReadError CandidateData) :
    CheckedDecision × CandidateData :=
  let (proposal, result, remaining) := typedProposal policy before command facts
  match result with
  | .error _ =>
    (decide policy hash ⟨before, command, facts, base.address, base.observe⟩, base)
  | .ok result =>
    match build base proposal result with
    | .error error => (⟨.error (.object error), [], remaining⟩, base)
    | .ok data =>
      let decision := decide policy hash ⟨before, command, facts, data.address, data.observe⟩
      (decision, if decision.outcome.isOk then data else base)

/-- decidePrepared's `decide` re-derives the typed proposal from the same before/command/facts,
so every command paid typedProposal (Facts.Valid + extend's whole-list appends) twice. -/
def decidePreparedFast (policy : OwnerPolicy) (hash : Hash) (before : State) (command : Command)
    (facts : Facts) (base : CandidateData)
    (build : CandidateData → State → Result → Except ReadError CandidateData) :
    CheckedDecision × CandidateData :=
  let (proposal, result, remaining) := typedProposal policy before command facts
  match result with
  | .error error => (⟨.error (.semantic error), [], remaining⟩, base)
  | .ok result =>
    match build base proposal result with
    | .error error => (⟨.error (.object error), [], remaining⟩, base)
    | .ok data =>
      let input : CheckedInput := ⟨before, command, facts, data.address, data.observe⟩
      let (loaded, reads) := visitList hash input.objects [] (candidateRoots input proposal)
      let decision : CheckedDecision := match loaded with
        | .error error => ⟨.error (.object error), reads, remaining⟩
        | .ok cache =>
          if constructionValid hash input proposal cache then
            ⟨.ok ⟨proposal, result⟩, reads, remaining⟩
          else ⟨.error (.semantic .callerReference), reads, remaining⟩
      (decision, if decision.outcome.isOk then data else base)

@[csimp] theorem decidePrepared_eq_fast : @decidePrepared = @decidePreparedFast := by
  funext policy hash before command facts base build
  simp only [decidePrepared, decidePreparedFast, decide, checkedWith]
  rcases typedProposal policy before command facts with ⟨proposal, result, remaining⟩
  cases result with
  | error => rfl
  | ok result =>
    cases build base proposal result with
    | error => rfl
    | ok data => rfl

/-- Every serial position delegates to decide's same complete validation pipeline. -/
def decideBatch (policy : OwnerPolicy) (hash : Hash) (base : State)
    (inputs : List CheckedInput) : CheckedBatch :=
  checkedBatch (decide policy hash) base inputs

/-- `decideBatchPrepared`'s serial loop, step for step the shape of `preparedDemandLoop`. -/
private def preparedLoop {ρ ε : Type} (policy : OwnerPolicy) (hash : Hash) (before : State)
    (now : Nat) (base : CandidateData)
    (parse : State → CandidateData → ρ → Except ε (Except DecisionError Command))
    (build : State → CandidateData → State → Result → Except ReadError CandidateData) :
    List ρ → State → CandidateData → List Entropy → List (Except DecisionError Settled) →
      List (List ObjectKey) → Except ε PreparedBatch
  | [], state, data, remaining, outcomes, reads =>
    let (final, finalized) := finalizeOutcomes before state outcomes.reverse
    let retained := if final.counters.operation = state.counters.operation then data else base
    .ok ⟨final, retained, finalized, reads.reverse, remaining⟩
  | input :: rest, state, data, remaining, outcomes, reads =>
    match parse state data input with
    | .error error => .error error
    | .ok (.error error) => preparedLoop policy hash before now base parse build rest state data
        remaining (.error error :: outcomes) ([] :: reads)
    | .ok (.ok command) =>
      let (decision, nextData) := decidePrepared policy hash state command ⟨now, remaining⟩ data
        (build state)
      let next := match decision.outcome with | .ok effect => effect.state | .error _ => state
      preparedLoop policy hash before now base parse build rest next nextData decision.remaining
        (decision.outcome.map Effect.settle :: outcomes) (decision.reads :: reads)

/-- Transport decoding may fail; decided command errors retain their position and successors run. -/
def decideBatchPrepared {ρ ε : Type} (policy : OwnerPolicy) (hash : Hash) (before : State)
    (now : Nat) (entropy : List Entropy) (base : CandidateData) (inputs : List ρ)
    (parse : State → CandidateData → ρ → Except ε (Except DecisionError Command))
    (build : State → CandidateData → State → Result → Except ReadError CandidateData) :
    Except ε PreparedBatch :=
  preparedLoop policy hash before now base parse build inputs before base entropy [] []

structure DemandDecision where
  outcome : Except DecisionError Effect
  reads : List ObjectKey
  consumed : List Entropy

structure DemandBatch where
  state : State
  data : CandidateData
  outcomes : List (Except DecisionError Settled)
  reads : List (List ObjectKey)
  consumed : List Entropy

/-- The pure decision remains the refinement target. This evaluator suspends only after
its same guards and before each real candidate acquisition; it never predicts the result. -/
private def proposalDemand (policy : OwnerPolicy) (state : State)
    (command : Command) (facts : Facts) :
    EntropyDemand (State × Except Error Result × List Entropy) := do
  let reject (error : Error) (consumed : List Entropy := []) := (state, .error error, consumed)
  if ¬ facts.Valid ∨ ¬ commandWellFormed facts command ∨ ¬ commandStructure state facts command then
    return reject .invalid
  if ¬ callerBindings state command then return reject .callerReference
  if basisInvalid state command then return reject .staleBasis
  if let some error := missing state command then return reject error
  if let some error := conflicts state command then return reject error
  if mismatchedIntent state command then return reject .idempotencyMismatch
  if ¬ ownerAllowed policy state command then return reject .ownerRejected
  let (allocation, consumed) ← allocateCommandDemand state command
  match allocation with
  | .error error => return reject (allocationError error) consumed
  | .ok ids =>
    match propose state command facts ids with
    | .error error => return reject error consumed
    | .ok (next, result) =>
      if let some field := overflowing next command then return reject (.overflow field) consumed
      return (next, .ok result, consumed)

/-- Resumable combined decision: the same factories, canonical traversal and construction
checker as decidePrepared; only allocator results arrive through suspended demands. -/
def decidePreparedDemand (policy : OwnerPolicy) (hash : Hash) (before : State)
    (command : Command) (facts : Facts) (base : CandidateData)
    (build : CandidateData → State → Result → Except ReadError CandidateData) :
    EntropyDemand (DemandDecision × CandidateData) := do
  let (proposal, result, consumed) ← proposalDemand policy before command facts
  match result with
  | .error error => return (⟨.error (.semantic error), [], consumed⟩, base)
  | .ok result =>
    match build base proposal result with
    | .error error => return (⟨.error (.object error), [], consumed⟩, base)
    | .ok data =>
      let input : CheckedInput :=
        ⟨before, command, ⟨facts.now, consumed⟩, data.address, data.observe⟩
      let (loaded, reads) := visitList hash input.objects [] (candidateRoots input proposal)
      match loaded with
      | .error error => return (⟨.error (.object error), reads, consumed⟩, base)
      | .ok cache =>
        if constructionValid hash input proposal cache then
          return (⟨.ok ⟨proposal, result⟩, reads, consumed⟩, data)
        else return (⟨.error (.semantic .callerReference), reads, consumed⟩, base)

private def preparedDemandLoop {ρ ε : Type} (policy : OwnerPolicy) (hash : Hash)
    (before : State) (facts : Facts) (base : CandidateData)
    (parse : State → CandidateData → ρ → Except ε (Except DecisionError Command))
    (build : State → CandidateData → State → Result → Except ReadError CandidateData) :
    List ρ → State → CandidateData → List (Except DecisionError Settled) →
      List (List ObjectKey) → List Entropy → EntropyDemand (Except ε DemandBatch)
  | [], state, data, outcomes, reads, consumed =>
    let (final, finalized) := finalizeOutcomes before state outcomes.reverse
    let retained := if final.counters.operation = state.counters.operation then data else base
    .done (.ok ⟨final, retained, finalized, reads.reverse, consumed.reverse⟩)
  | input :: rest, state, data, outcomes, reads, consumed =>
    match parse state data input with
    | .error error => .done (.error error)
    | .ok (.error error) => preparedDemandLoop policy hash before facts base parse build rest
        state data (.error error :: outcomes) ([] :: reads) consumed
    | .ok (.ok command) =>
      -- `outcomes` holds one entry per earlier input ⇒ its length = this command's index.
      ((decidePreparedDemand policy hash state command facts data (build state)).serving
          outcomes.length).bind fun (decision, nextData) =>
          let next := match decision.outcome with | .ok effect => effect.state | .error _ => state
          preparedDemandLoop policy hash before facts base parse build rest next nextData
            (decision.outcome.map Effect.settle :: outcomes) (decision.reads :: reads)
            (decision.consumed.reverse ++ consumed)

def decideBatchPreparedDemand {ρ ε : Type} (policy : OwnerPolicy) (hash : Hash)
    (before : State) (facts : Facts) (base : CandidateData) (inputs : List ρ)
    (parse : State → CandidateData → ρ → Except ε (Except DecisionError Command))
    (build : State → CandidateData → State → Result → Except ReadError CandidateData) :
    EntropyDemand (Except ε DemandBatch) :=
  preparedDemandLoop policy hash before facts base parse build inputs before base [] [] []

/-! Store walks SW-N6a: the prepared decision paths with the construction checker as a parameter
(`decidePreparedFast` + `decidePreparedDemand` hard-code `constructionValid`). `checker :=
constructionValid` gives each frozen function; the driver passes the indexed checker. -/

def decidePreparedFastWith (checker : ConstructionChecker) (policy : OwnerPolicy) (hash : Hash)
    (before : State) (command : Command) (facts : Facts) (base : CandidateData)
    (build : CandidateData → State → Result → Except ReadError CandidateData) :
    CheckedDecision × CandidateData :=
  let (proposal, result, remaining) := typedProposal policy before command facts
  match result with
  | .error error => (⟨.error (.semantic error), [], remaining⟩, base)
  | .ok result =>
    match build base proposal result with
    | .error error => (⟨.error (.object error), [], remaining⟩, base)
    | .ok data =>
      let input : CheckedInput := ⟨before, command, facts, data.address, data.observe⟩
      let (loaded, reads) := visitList hash input.objects [] (candidateRoots input proposal)
      let decision : CheckedDecision := match loaded with
        | .error error => ⟨.error (.object error), reads, remaining⟩
        | .ok cache =>
          if checker hash input proposal cache then
            ⟨.ok ⟨proposal, result⟩, reads, remaining⟩
          else ⟨.error (.semantic .callerReference), reads, remaining⟩
      (decision, if decision.outcome.isOk then data else base)

private def preparedLoopWith {ρ ε : Type} (checker : ConstructionChecker) (policy : OwnerPolicy)
    (hash : Hash) (before : State) (now : Nat) (base : CandidateData)
    (parse : State → CandidateData → ρ → Except ε (Except DecisionError Command))
    (build : State → CandidateData → State → Result → Except ReadError CandidateData) :
    List ρ → State → CandidateData → List Entropy → List (Except DecisionError Settled) →
      List (List ObjectKey) → Except ε PreparedBatch
  | [], state, data, remaining, outcomes, reads =>
    let (final, finalized) := finalizeOutcomes before state outcomes.reverse
    let retained := if final.counters.operation = state.counters.operation then data else base
    .ok ⟨final, retained, finalized, reads.reverse, remaining⟩
  | input :: rest, state, data, remaining, outcomes, reads =>
    match parse state data input with
    | .error error => .error error
    | .ok (.error error) => preparedLoopWith checker policy hash before now base parse build rest
        state data remaining (.error error :: outcomes) ([] :: reads)
    | .ok (.ok command) =>
      let (decision, nextData) := decidePreparedFastWith checker policy hash state command
        ⟨now, remaining⟩ data (build state)
      let next := match decision.outcome with | .ok effect => effect.state | .error _ => state
      preparedLoopWith checker policy hash before now base parse build rest next nextData
        decision.remaining (decision.outcome.map Effect.settle :: outcomes)
        (decision.reads :: reads)

def decideBatchPreparedWith {ρ ε : Type} (checker : ConstructionChecker) (policy : OwnerPolicy)
    (hash : Hash) (before : State) (now : Nat) (entropy : List Entropy) (base : CandidateData)
    (inputs : List ρ) (parse : State → CandidateData → ρ → Except ε (Except DecisionError Command))
    (build : State → CandidateData → State → Result → Except ReadError CandidateData) :
    Except ε PreparedBatch :=
  preparedLoopWith checker policy hash before now base parse build inputs before base entropy [] []

def decidePreparedDemandWith (checker : ConstructionChecker) (policy : OwnerPolicy) (hash : Hash)
    (before : State) (command : Command) (facts : Facts) (base : CandidateData)
    (build : CandidateData → State → Result → Except ReadError CandidateData) :
    EntropyDemand (DemandDecision × CandidateData) := do
  let (proposal, result, consumed) ← proposalDemand policy before command facts
  match result with
  | .error error => return (⟨.error (.semantic error), [], consumed⟩, base)
  | .ok result =>
    match build base proposal result with
    | .error error => return (⟨.error (.object error), [], consumed⟩, base)
    | .ok data =>
      let input : CheckedInput :=
        ⟨before, command, ⟨facts.now, consumed⟩, data.address, data.observe⟩
      let (loaded, reads) := visitList hash input.objects [] (candidateRoots input proposal)
      match loaded with
      | .error error => return (⟨.error (.object error), reads, consumed⟩, base)
      | .ok cache =>
        if checker hash input proposal cache then
          return (⟨.ok ⟨proposal, result⟩, reads, consumed⟩, data)
        else return (⟨.error (.semantic .callerReference), reads, consumed⟩, base)

private def preparedDemandLoopWith {ρ ε : Type} (checker : ConstructionChecker)
    (policy : OwnerPolicy) (hash : Hash) (before : State) (facts : Facts) (base : CandidateData)
    (parse : State → CandidateData → ρ → Except ε (Except DecisionError Command))
    (build : State → CandidateData → State → Result → Except ReadError CandidateData) :
    List ρ → State → CandidateData → List (Except DecisionError Settled) →
      List (List ObjectKey) → List Entropy → EntropyDemand (Except ε DemandBatch)
  | [], state, data, outcomes, reads, consumed =>
    let (final, finalized) := finalizeOutcomes before state outcomes.reverse
    let retained := if final.counters.operation = state.counters.operation then data else base
    .done (.ok ⟨final, retained, finalized, reads.reverse, consumed.reverse⟩)
  | input :: rest, state, data, outcomes, reads, consumed =>
    match parse state data input with
    | .error error => .done (.error error)
    | .ok (.error error) => preparedDemandLoopWith checker policy hash before facts base parse
        build rest state data (.error error :: outcomes) ([] :: reads) consumed
    | .ok (.ok command) =>
      ((decidePreparedDemandWith checker policy hash state command facts data (build state)).serving
          outcomes.length).bind fun (decision, nextData) =>
          let next := match decision.outcome with | .ok effect => effect.state | .error _ => state
          preparedDemandLoopWith checker policy hash before facts base parse build rest next
            nextData (decision.outcome.map Effect.settle :: outcomes) (decision.reads :: reads)
            (decision.consumed.reverse ++ consumed)

def decideBatchPreparedDemandWith {ρ ε : Type} (checker : ConstructionChecker)
    (policy : OwnerPolicy) (hash : Hash) (before : State) (facts : Facts) (base : CandidateData)
    (inputs : List ρ) (parse : State → CandidateData → ρ → Except ε (Except DecisionError Command))
    (build : State → CandidateData → State → Result → Except ReadError CandidateData) :
    EntropyDemand (Except ε DemandBatch) :=
  preparedDemandLoopWith checker policy hash before facts base parse build inputs before base [] []
    []

/-! Public handles for the section A seam (`ProposalBy.lean`): the private `overflowing` and
`finalizeOutcomes`, unchanged. -/

def overflowingOf (next : State) (command : Command) : Option String := overflowing next command

def finalizeOutcomesOf {α : Type} (base state : State) (outcomes : List (Except DecisionError α)) :
    State × List (Except DecisionError α) :=
  finalizeOutcomes base state outcomes

end Fvapi.Store
