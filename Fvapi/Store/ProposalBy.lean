import Fvapi.Store.Apply

/-! Store walks section A seam (`docs/contracts/U4A-storewalk.md` SW-A1–A8 + § Section A shared
acceptance): every state-history expression the typed proposal chain evaluates = one `StateOracle`
field at its call site's type, and the chain's twins read the fields (`…By`). The twins are the
frozen chain (`typedProposal`, `proposalDemand`, the prepared decisions + serial loops) with each
such expression replaced by its field, stage by stage. `StateOracle.frozen s` = the frozen
expressions on `s`; `FvapiProof.Store.A0Seam` proves: frozen instance ⇒ the frozen chain; fields
agreeing on their query domains ⇒ the frozen chain. The driver supplies indexed fields row by row
and keeps these twins. The prepare (`build`) + construction (`checker`) sites take the loop's
overlay value: the serial prestate's (`build`), the inline tentative one (`checker`). -/
namespace Fvapi.Store

open Fvapi.Json

/-- The admit arm's successor of `old` (`commandStructure` + `propose`, field for field). -/
def admitRow (s : State) (old : Row) (a : Admission) (now : Nat) : Row :=
  { old with
    revision := old.revision + 1
    state := .added
    entry := some a.entry.identity
    reason := none
    attempts := old.attempts ++ a.attempt.toList
    seq := s.counters.change + 1
    updated := now }

structure StateOracle where
  latestRow : String → String → Option Row
  coalescingRow : String → Keys → Option Row
  /-- `Decidable.decide (OpenBindingPreserved s old u)`. -/
  openBinding : Row → Update → Bool
  idempotentOrigin : String → String → Option Origin
  allocatedHas : String → Bool
  entryAt : EntryId → Option Entry
  latestEntryRevision : String → Nat
  /-- `s.deliveries.any fun pair => Decidable.decide (pair.2 = receipt)`. -/
  deliveryDuplicate : Value → Bool
  committedChallenge : Value → Bool
  issueEntryRetained : Value → Bool
  basisInvalid : Command → Bool
  descriptorHas : AnyRecordRef → Bool
  /-- `overflowing next command` on the command's proposal `next`. -/
  overflowing : State → Command → Option String
  attemptAppend : Row → Attempt → Bool
  /-- `Decidable.decide (updateRow s old u now).Shape`. -/
  updateShape : Row → Update → Nat → Bool
  /-- `Decidable.decide (admitRow s old a now).Shape`. -/
  admitShape : Row → Admission → Nat → Bool

def StateOracle.frozen (s : State) : StateOracle where
  latestRow := Fvapi.Store.latestRow s
  coalescingRow := Fvapi.Store.coalescingRow s
  openBinding old u := Decidable.decide (OpenBindingPreserved s old u)
  idempotentOrigin := Fvapi.Store.idempotentOrigin s
  allocatedHas := Fvapi.Store.allocatedHas s
  entryAt := Fvapi.Store.entryAt s
  latestEntryRevision := Fvapi.Store.latestEntryRevision s
  deliveryDuplicate receipt := s.deliveries.any fun pair => Decidable.decide (pair.2 = receipt)
  committedChallenge receipt := Decidable.decide (CommittedChallenge s receipt)
  issueEntryRetained receipt := Decidable.decide (IssueEntryRetained s receipt)
  basisInvalid c := Decidable.decide (Fvapi.Store.basisInvalid s c)
  descriptorHas ref := Decidable.decide (ref ∈ s.descriptors)
  overflowing := overflowingOf
  attemptAppend old a := Decidable.decide (AttemptAppend old a)
  updateShape old u now := Decidable.decide (updateRow s old u now).Shape
  admitShape old a now := Decidable.decide (admitRow s old a now).Shape

/-! ### Guards (Commands.lean twins) -/

def requestReplayBy (o : StateOracle) (ctx : Context) (key : Option String) : Option Origin :=
  key.bind fun k => o.idempotentOrigin ctx.actor.caller k

def needsRowBy (o : StateOracle) : Command → Bool
  | .request ctx _ key => (requestReplayBy o ctx key).isNone
  | .lookup r => r.selected.isNone && (o.coalescingRow r.context.actor.caller r.keys).isNone
  | _ => false

def UpdateStructureBy (o : StateOracle) (s : State) (facts : Facts) (old : Row) (u : Update) :
    Prop :=
  o.openBinding old u = true ∧
  (old.resolved.isSome = true → u.resolved = old.resolved) ∧
  (old.origin.kind = .request → u.resolved = none) ∧
  (∀ a ∈ u.attempt, o.attemptAppend old a = true) ∧
  (∀ r ∈ u.resolved, old.resolved = none → r.request = s.counters.request + 1) ∧
  (old.state ≠ u.state ∨ old.resolved ≠ u.resolved ∨ old.entry ≠ u.entry ∨
    old.reason ≠ u.reason ∨ u.attempt.isSome = true) ∧
  o.updateShape old u facts.now = true ∧
  (u.action = "resolve" → old.resolved = none)

def commandStructureBy (o : StateOracle) (s : State) (facts : Facts) : Command → Prop
  | .request ctx _ key => (requestReplayBy o ctx key).isNone → ctx.received ≤ facts.now
  | .lookup r => r.context.received ≤ facts.now ∧
      (∀ old ∈ o.coalescingRow r.context.actor.caller r.keys,
        old.origin.created ≤ facts.now)
  | .check r => r.context.received ≤ facts.now
  | .update u => u.context.received ≤ facts.now ∧
      ∀ old ∈ o.latestRow u.context.actor.caller u.id, UpdateStructureBy o s facts old u
  | .admit a => a.context.received ≤ facts.now ∧
      numberAt a.entry.payload "admitted_ms" = facts.now ∧
      numberAt a.receipt "at_ms" = facts.now ∧
      field a.receipt "entry" = .obj [("id", .str a.entry.identity.id),
        ("revision", .int a.entry.identity.revision)] ∧
      (∀ row ∈ a.row, ∀ old ∈ o.latestRow a.context.actor.caller row.1,
        (∀ attempt ∈ a.attempt, o.attemptAppend old attempt = true) ∧
        o.admitShape old a facts.now = true)
  | _ => True

def CheckOffersBy (o : StateOracle) (r : Check) : Prop :=
  ∀ entry ∈ o.entryAt r.entry,
    match r.verification with
    | .certificate certificate => ∃ value,
        arrayAt r.issuance "offered" = [field entry.payload "archive", value] ∧
        BlobMatches value certificate ∧ present r.issuance "answer"
    | _ => arrayAt r.issuance "offered" = [field entry.payload "archive"]

def callerBindingsBy (o : StateOracle) (s : State) : Command → Prop
  | .request ctx _ _ => ctx.CallerBound
  | .lookup r => r.context.CallerBound ∧ (∀ v ∈ r.issuance, ActorMatches r.context.actor v ∧
        field v "entry" = (match r.selected with
          | some entry => .obj [("id", .str entry.id), ("revision", .int entry.revision)]
          | none => .null) ∧
        ∀ identity ∈ r.selected, ∀ e ∈ o.entryAt identity,
          arrayAt v "offered" = [field e.payload "archive"] ∧
          textAt v "terms" = textAt e.payload "terms") ∧
      (∀ identity ∈ r.selected, ∀ e ∈ o.entryAt identity, keyMatches r.keys e)
  | .check r => r.context.CallerBound ∧ ActorMatches r.context.actor r.issuance ∧
      CheckOffersBy o r ∧
      field r.issuance "entry" = .obj [("id", .str r.entry.id),
        ("revision", .int r.entry.revision)] ∧
      textAt (field r.context.content "body") "sha256" = r.input.digest.hex ∧
      numberAt (field r.context.content "body") "bytes" = r.input.bytes ∧
      (∀ e ∈ o.entryAt r.entry, present e.payload "checker" ∧
        textAt (field e.payload "checker") "spec_id" = r.spec)
  | .update u => u.context.CallerBound
  | .admit a => a.context.CallerBound ∧ o.committedChallenge a.receipt = true ∧
      textAt a.entry.payload "caller_id" = a.context.actor.caller ∧
      textAt a.receipt "caller_id" = a.context.actor.caller ∧
      field a.entry.payload "subject" = field (field a.receipt "binding") "subject" ∧
      field a.entry.payload "targets" = field (field a.receipt "binding") "targets" ∧
      field a.entry.payload "archive" = field (field a.receipt "binding") "archive" ∧
      numberAt a.entry.payload "unpacked_bytes" =
        numberAt (field a.receipt "binding") "unpacked_bytes"
  | .semanticFailure r => r.context.CallerBound
  | .issue _ receipt => o.issueEntryRetained receipt = true
  | .provision caller _ => caller = s.founder
  | _ => True

def ownerAllowedBy (o : StateOracle) (policy : OwnerPolicy) (s : State) : Command → Prop
  | .lookup r => policy.lookup s r = true
  | .check r => policy.check s r = true
  | .update u =>
    ∀ old ∈ o.latestRow u.context.actor.caller u.id, policy.workflow s old u = true
  | .admit a => policy.admission s a = true
  | .issue caller receipt => policy.issuance s caller receipt = true
  | .semanticFailure r => policy.semanticFailure s r = true
  | .provision _ ref => policy.provision s ref = true
  | _ => True

instance updateStructureByDecidable (o : StateOracle) (s : State) (f : Facts) (old : Row)
    (u : Update) : Decidable (UpdateStructureBy o s f old u) := by
  unfold UpdateStructureBy
  infer_instance
instance commandStructureByDecidable (o : StateOracle) (s : State) (f : Facts) (c : Command) :
    Decidable (commandStructureBy o s f c) := by
  cases c <;> simp only [commandStructureBy] <;> infer_instance
instance checkOffersByDecidable (o : StateOracle) (r : Check) : Decidable (CheckOffersBy o r) := by
  unfold CheckOffersBy
  letI (e : Entry) : Decidable (match r.verification with
    | .certificate certificate => ∃ value,
        arrayAt r.issuance "offered" = [field e.payload "archive", value] ∧
          BlobMatches value certificate ∧ present r.issuance "answer"
    | _ => arrayAt r.issuance "offered" = [field e.payload "archive"]) := by
    cases r.verification <;> simp only
    · exact decidable_of_iff
        (arrayAt r.issuance "offered" = [field e.payload "archive",
          (arrayAt r.issuance "offered")[1]?.getD .null] ∧
          BlobMatches ((arrayAt r.issuance "offered")[1]?.getD .null) _ ∧
          present r.issuance "answer") (by
            constructor
            · intro h
              exact ⟨_, h⟩
            · rintro ⟨value, equal, binding, present⟩
              simpa only [equal, List.getElem?_cons_succ, List.getElem?_cons_zero,
                Option.getD_some] using And.intro equal (And.intro binding present))
    · infer_instance
    · infer_instance
  infer_instance
instance callerBindingsByDecidable (o : StateOracle) (s : State) (c : Command) :
    Decidable (callerBindingsBy o s c) := by
  cases c <;> simp only [callerBindingsBy] <;> infer_instance
instance ownerAllowedByDecidable (o : StateOracle) (p : OwnerPolicy) (s : State) (c : Command) :
    Decidable (ownerAllowedBy o p s c) := by
  cases c <;> simp only [ownerAllowedBy] <;> infer_instance

/-! ### Apply.lean twins -/

def missingBy (o : StateOracle) : Command → Option Error
  | .lookup request =>
      if request.selected.any (fun e => (o.entryAt e).isNone) then some .missingEntry else none
  | .check request => if (o.entryAt request.entry).isNone then some .missingEntry else none
  | .update request =>
      if (o.latestRow request.context.actor.caller request.id).isNone then some .missingRow
      else none
  | .admit request =>
      if request.row.any (fun row =>
          (o.latestRow request.context.actor.caller row.1).isNone) then some .missingRow else none
  | _ => none

def conflictsBy (o : StateOracle) : Command → Option Error
  | .update request =>
      if (o.latestRow request.context.actor.caller request.id).any
          (fun old => old.revision != request.expected) then some .revisionConflict else none
  | .admit request =>
      if o.latestEntryRevision request.entry.identity.id ≠ request.expected ∨
          request.row.any (fun row =>
            (o.latestRow request.context.actor.caller row.1).any
              (fun old => old.revision != row.2)) then
        some .revisionConflict
      else if request.expected < maxNumber ∧ (o.entryAt request.entry.identity).isSome then
        some .duplicate
      else if request.expected < maxNumber ∧
          request.entry.identity.revision ≠ request.expected + 1 then some .revisionConflict
      else none
  | .issue _ receipt => if o.deliveryDuplicate receipt then some .duplicate else none
  | _ => none

def mismatchedIntentBy (o : StateOracle) : Command → Bool
  | .request context intent key =>
      (requestReplayBy o context key).any fun origin => origin.intent != some intent
  | _ => false

/-- typedProposal's guards in its order: the first rejection, else `none`. -/
def guardBy (o : StateOracle) (policy : OwnerPolicy) (state : State) (command : Command)
    (facts : Facts) : Option Error :=
  if ¬ facts.Valid ∨ ¬ commandWellFormed facts command ∨
      ¬ commandStructureBy o state facts command then some .invalid
  else if ¬ callerBindingsBy o state command then some .callerReference
  else if o.basisInvalid command then some .staleBasis
  else match missingBy o command with
    | some error => some error
    | none => match conflictsBy o command with
      | some error => some error
      | none =>
        if mismatchedIntentBy o command then some .idempotencyMismatch
        else if ¬ ownerAllowedBy o policy state command then some .ownerRejected
        else none

def allocateCommandBy (o : StateOracle) (c : Command) (facts : Facts) :
    Except AllocationError Selection × List Entropy :=
  let used := o.allocatedHas
  if needsRowBy o c then
    let (row, rest) := allocateWith used 8 facts.entropy
    match row with
    | .error error => (.error error, rest)
    | .ok row =>
      if needsAnswer c then
        let (answer, remaining) := allocateWith (fun id => id == row || used id) 8 rest
        match answer with
        | .error error => (.error error, remaining)
        | .ok answer => (.ok ⟨some row, some answer, remaining⟩, remaining)
      else (.ok ⟨some row, none, rest⟩, rest)
  else if needsAnswer c then
    let (answer, remaining) := allocateWith used 8 facts.entropy
    match answer with
    | .error error => (.error error, remaining)
    | .ok answer => (.ok ⟨none, some answer, remaining⟩, remaining)
  else (.ok ⟨none, none, facts.entropy⟩, facts.entropy)

def allocateCommandDemandBy (o : StateOracle) (command : Command) :
    EntropyDemand (Except AllocationError Selection × List Entropy) := do
  let used := o.allocatedHas
  if needsRowBy o command then
    let (row, rowFacts) ← allocateDemandWith used 8
    match row with
    | .error error => return (.error error, rowFacts)
    | .ok row =>
      if needsAnswer command then
        let (answer, answerFacts) ← allocateDemandWith (fun id => id == row || used id) 8
        match answer with
        | .error error => return (.error error, rowFacts ++ answerFacts)
        | .ok answer => return (.ok ⟨some row, some answer, []⟩, rowFacts ++ answerFacts)
      else return (.ok ⟨some row, none, []⟩, rowFacts)
  else if needsAnswer command then
    let (answer, consumed) ← allocateDemandWith used 8
    match answer with
    | .error error => return (.error error, consumed)
    | .ok answer => return (.ok ⟨none, some answer, []⟩, consumed)
  else return (.ok ⟨none, none, []⟩, [])

def proposeBy (o : StateOracle) (s : State) (c : Command) (facts : Facts) (ids : Selection) :
    Except Error (State × Result) := do
  match c with
  | .request context intent key =>
    match requestReplayBy o context key with
    | some origin =>
      let row ← require (o.latestRow context.actor.caller origin.id)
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
      match o.coalescingRow request.context.actor.caller request.keys with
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
    let old ← require (o.latestRow request.context.actor.caller request.id)
    let row := updateRow s old request facts.now
    return (extend s "row-update" request.context.actor.caller
      [auditFor s request.context request.action 200 "row_updated"] [] [row] [] [] [] [] [],
      .updated row)
  | .admit request =>
    let rows ← match request.row with
      | none => pure []
      | some (id, _) => do
        let old ← require (o.latestRow request.context.actor.caller id)
        pure [admitRow s old request facts.now]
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
    return (if o.descriptorHas ref then s
      else extend s "provision" caller [] [] [] [] [] [] [] [ref], .provisioned ref)
  | .noop _ => return (s, .noop)

/-- typedProposal's stage after its guards: allocation → proposal → overflow. -/
def proposalStageBy (o : StateOracle) (state : State) (command : Command) (facts : Facts) :
    State × Except Error Result × List Entropy :=
  match allocateCommandBy o command facts with
  | (.error error, remaining) => (state, .error (allocationError error), remaining)
  | (.ok ids, remaining) =>
    match proposeBy o state command facts ids with
    | .error error => (state, .error error, remaining)
    | .ok (next, result) =>
      match o.overflowing next command with
      | some field => (state, .error (.overflow field), remaining)
      | none => (next, .ok result, remaining)

def typedProposalBy (o : StateOracle) (policy : OwnerPolicy) (state : State) (command : Command)
    (facts : Facts) : State × Except Error Result × List Entropy :=
  match guardBy o policy state command facts with
  | some error => (state, .error error, facts.entropy)
  | none => proposalStageBy o state command facts

/-- proposalDemand's stage after its guards (the same guards = `guardBy`). -/
def proposalDemandStageBy (o : StateOracle) (state : State) (command : Command)
    (facts : Facts) : EntropyDemand (State × Except Error Result × List Entropy) :=
  (allocateCommandDemandBy o command).bind fun
    | (.error error, consumed) => .done (state, .error (allocationError error), consumed)
    | (.ok ids, consumed) =>
      match proposeBy o state command facts ids with
      | .error error => .done (state, .error error, consumed)
      | .ok (next, result) =>
        match o.overflowing next command with
        | some field => .done (state, .error (.overflow field), consumed)
        | none => .done (next, .ok result, consumed)

def proposalDemandBy (o : StateOracle) (policy : OwnerPolicy) (state : State) (command : Command)
    (facts : Facts) : EntropyDemand (State × Except Error Result × List Entropy) :=
  match guardBy o policy state command facts with
  | some error => .done (state, .error error, [])
  | none => proposalDemandStageBy o state command facts

/-! ### Prepared decisions + serial loops over an overlay source -/

/-- A per-evaluation overlay `Ω` over the batch base: `oracle pre ov` = the command's oracle at
its serial prestate; `observe pre next ov` = the overlay after `next` (accepted, or the inline
tentative proposal of the construction check, never kept). -/
structure OracleSource (Ω : Type) where
  oracle : State → Ω → StateOracle
  observe : State → State → Ω → Ω

def decidePreparedFastBy {Ω : Type} (src : OracleSource Ω) (checker : Ω → ConstructionChecker)
    (policy : OwnerPolicy) (hash : Hash) (before : State) (ov : Ω) (command : Command)
    (facts : Facts) (base : CandidateData)
    (build : CandidateData → State → Result → Except ReadError CandidateData) :
    CheckedDecision × CandidateData :=
  let (proposal, result, remaining) :=
    typedProposalBy (src.oracle before ov) policy before command facts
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
          if checker (src.observe before proposal ov) hash input proposal cache then
            ⟨.ok ⟨proposal, result⟩, reads, remaining⟩
          else ⟨.error (.semantic .callerReference), reads, remaining⟩
      (decision, if decision.outcome.isOk then data else base)

def preparedLoopBy {ρ ε Ω : Type} (src : OracleSource Ω) (checker : Ω → ConstructionChecker)
    (policy : OwnerPolicy) (hash : Hash) (before : State) (now : Nat) (base : CandidateData)
    (parse : State → Ω → CandidateData → ρ → Except ε (Except DecisionError Command))
    (build : State → Ω → CandidateData → State → Result → Except ReadError CandidateData) :
    List ρ → State → Ω → CandidateData → List Entropy → List (Except DecisionError Settled) →
      List (List ObjectKey) → Except ε PreparedBatch
  | [], state, _, data, remaining, outcomes, reads =>
    let (final, finalized) := finalizeOutcomesOf before state outcomes.reverse
    let retained := if final.counters.operation = state.counters.operation then data else base
    .ok ⟨final, retained, finalized, reads.reverse, remaining⟩
  | input :: rest, state, ov, data, remaining, outcomes, reads =>
    match parse state ov data input with
    | .error error => .error error
    | .ok (.error error) => preparedLoopBy src checker policy hash before now base parse build
        rest state ov data remaining (.error error :: outcomes) ([] :: reads)
    | .ok (.ok command) =>
      let (decision, nextData) := decidePreparedFastBy src checker policy hash state ov command
        ⟨now, remaining⟩ data (build state ov)
      let next := match decision.outcome with | .ok effect => effect.state | .error _ => state
      let nextOv := match decision.outcome with
        | .ok effect => src.observe state effect.state ov
        | .error _ => ov
      preparedLoopBy src checker policy hash before now base parse build rest next nextOv nextData
        decision.remaining (decision.outcome.map Effect.settle :: outcomes)
        (decision.reads :: reads)

def decideBatchPreparedBy {ρ ε Ω : Type} (src : OracleSource Ω) (checker : Ω → ConstructionChecker)
    (policy : OwnerPolicy) (hash : Hash) (before : State) (ov : Ω) (now : Nat)
    (entropy : List Entropy) (base : CandidateData) (inputs : List ρ)
    (parse : State → Ω → CandidateData → ρ → Except ε (Except DecisionError Command))
    (build : State → Ω → CandidateData → State → Result → Except ReadError CandidateData) :
    Except ε PreparedBatch :=
  preparedLoopBy src checker policy hash before now base parse build inputs before ov base entropy
    [] []

def decidePreparedDemandBy {Ω : Type} (src : OracleSource Ω) (checker : Ω → ConstructionChecker)
    (policy : OwnerPolicy) (hash : Hash) (before : State) (ov : Ω) (command : Command)
    (facts : Facts) (base : CandidateData)
    (build : CandidateData → State → Result → Except ReadError CandidateData) :
    EntropyDemand (DemandDecision × CandidateData) := do
  let (proposal, result, consumed) ←
    proposalDemandBy (src.oracle before ov) policy before command facts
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
        if checker (src.observe before proposal ov) hash input proposal cache then
          return (⟨.ok ⟨proposal, result⟩, reads, consumed⟩, data)
        else return (⟨.error (.semantic .callerReference), reads, consumed⟩, base)

def preparedDemandLoopBy {ρ ε Ω : Type} (src : OracleSource Ω)
    (checker : Ω → ConstructionChecker) (policy : OwnerPolicy) (hash : Hash) (before : State)
    (facts : Facts) (base : CandidateData)
    (parse : State → Ω → CandidateData → ρ → Except ε (Except DecisionError Command))
    (build : State → Ω → CandidateData → State → Result → Except ReadError CandidateData) :
    List ρ → State → Ω → CandidateData → List (Except DecisionError Settled) →
      List (List ObjectKey) → List Entropy → EntropyDemand (Except ε DemandBatch)
  | [], state, _, data, outcomes, reads, consumed =>
    let (final, finalized) := finalizeOutcomesOf before state outcomes.reverse
    let retained := if final.counters.operation = state.counters.operation then data else base
    .done (.ok ⟨final, retained, finalized, reads.reverse, consumed.reverse⟩)
  | input :: rest, state, ov, data, outcomes, reads, consumed =>
    match parse state ov data input with
    | .error error => .done (.error error)
    | .ok (.error error) => preparedDemandLoopBy src checker policy hash before facts base parse
        build rest state ov data (.error error :: outcomes) ([] :: reads) consumed
    | .ok (.ok command) =>
      ((decidePreparedDemandBy src checker policy hash state ov command facts data
          (build state ov)).serving outcomes.length).bind fun (decision, nextData) =>
        let next := match decision.outcome with | .ok effect => effect.state | .error _ => state
        let nextOv := match decision.outcome with
          | .ok effect => src.observe state effect.state ov
          | .error _ => ov
        preparedDemandLoopBy src checker policy hash before facts base parse build rest next
          nextOv nextData (decision.outcome.map Effect.settle :: outcomes)
          (decision.reads :: reads) (decision.consumed.reverse ++ consumed)

def decideBatchPreparedDemandBy {ρ ε Ω : Type} (src : OracleSource Ω)
    (checker : Ω → ConstructionChecker) (policy : OwnerPolicy) (hash : Hash) (before : State)
    (ov : Ω) (facts : Facts) (base : CandidateData) (inputs : List ρ)
    (parse : State → Ω → CandidateData → ρ → Except ε (Except DecisionError Command))
    (build : State → Ω → CandidateData → State → Result → Except ReadError CandidateData) :
    EntropyDemand (Except ε DemandBatch) :=
  preparedDemandLoopBy src checker policy hash before facts base parse build inputs before ov base
    [] [] []

end Fvapi.Store
