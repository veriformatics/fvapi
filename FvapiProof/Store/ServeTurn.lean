import FvapiProof.Store.ServeAdds
import FvapiProof.Store.SurfaceApplyRejections
import FvapiProof.Store.WriterLoop

/-! One command's turn (contract `docs/contracts/U4B-native.md` § 4, O7 + O9): what the prepared
decision makes of it = a turn of the reviewed text, the candidates that it takes included. -/

open private Fvapi.Store.typedProposal Fvapi.Store.missing Fvapi.Store.conflicts
  Fvapi.Store.mismatchedIntent Fvapi.Store.overflowing Fvapi.Store.propose
  from FvapiRef.Store.Apply
open private FvapiProof.Store.Model.allocationRun from FvapiProof.Store.Model.CommandAllocation
open private Fvapi.Store.DevRuntime.commandParser from FvapiRef.Store.DevRuntime

namespace FvapiProof.Store.ServeTurn

open Fvapi.Json (Value)
open FvapiSpec.StoreServe FvapiSpec.StoreModel FvapiSpec.Store.Formats
open FvapiSpec.Store (errorRank)
open FvapiProof.Store.Model

/-! ## The candidates that a command takes -/

/-- Every check that comes before the ids lets the command pass. -/
structure Passed (policy : Fvapi.Store.OwnerPolicy) (state : Fvapi.Store.State)
    (command : Fvapi.Store.Command) (facts : Fvapi.Store.Facts) : Prop where
  initial : ¬ (¬ facts.Valid ∨ ¬ Fvapi.Store.commandWellFormed facts command ∨
    ¬ Fvapi.Store.commandStructure state facts command)
  binding : Fvapi.Store.callerBindings state command
  basis : ¬ Fvapi.Store.basisInvalid state command
  missing : Fvapi.Store.missing state command = none
  conflicts : Fvapi.Store.conflicts state command = none
  intent : Fvapi.Store.mismatchedIntent state command = false
  owner : Fvapi.Store.ownerAllowed policy state command

theorem missing_early {state : Fvapi.Store.State} {command : Fvapi.Store.Command}
    {error : Fvapi.Store.Error} (found : Fvapi.Store.missing state command = some error) :
    errorRank (toError error) < 7 := by
  unfold Fvapi.Store.missing at found
  split at found <;> first
    | (split at found <;> cases found <;> decide)
    | cases found

theorem conflicts_early {state : Fvapi.Store.State} {command : Fvapi.Store.Command}
    {error : Fvapi.Store.Error} (found : Fvapi.Store.conflicts state command = some error) :
    errorRank (toError error) < 7 := by
  unfold Fvapi.Store.conflicts at found
  split at found
  · split at found <;> cases found
    decide
  · split at found
    · cases found
      decide
    · split at found
      · cases found
        decide
      · split at found <;> cases found
        decide
  · split at found <;> cases found
    decide
  · cases found

/-- A command that is refused before it needs an id leaves the candidates alone; else it takes what
its allocation takes. -/
theorem proposal_rest {policy : Fvapi.Store.OwnerPolicy} {state next : Fvapi.Store.State}
    {command : Fvapi.Store.Command} {facts : Fvapi.Store.Facts}
    {result : Except Fvapi.Store.Error Fvapi.Store.Result} {rest : List Fvapi.Store.Entropy}
    (ran : Fvapi.Store.typedProposal policy state command facts = (next, result, rest)) :
    (rest = facts.entropy ∧ ∃ error, result = .error error ∧ errorRank (toError error) < 7) ∨
      (rest = (Fvapi.Store.allocateCommand state command facts).2 ∧
        Passed policy state command facts) := by
  unfold Fvapi.Store.typedProposal at ran
  by_cases initial : ¬ facts.Valid ∨ ¬ Fvapi.Store.commandWellFormed facts command ∨
      ¬ Fvapi.Store.commandStructure state facts command
  · rw [ite_eq_left initial] at ran
    cases ran
    exact .inl ⟨rfl, _, rfl, by decide⟩
  rw [ite_eq_right initial] at ran
  by_cases binding : ¬ Fvapi.Store.callerBindings state command
  · rw [ite_eq_left binding] at ran
    cases ran
    exact .inl ⟨rfl, _, rfl, by decide⟩
  rw [ite_eq_right binding] at ran
  by_cases basis : Fvapi.Store.basisInvalid state command
  · rw [ite_eq_left basis] at ran
    cases ran
    exact .inl ⟨rfl, _, rfl, by decide⟩
  rw [ite_eq_right basis] at ran
  cases missing : Fvapi.Store.missing state command with
  | some error =>
    rw [missing] at ran
    cases ran
    exact .inl ⟨rfl, _, rfl, missing_early missing⟩
  | none =>
  rw [missing] at ran
  cases conflicts : Fvapi.Store.conflicts state command with
  | some error =>
    rw [conflicts] at ran
    cases ran
    exact .inl ⟨rfl, _, rfl, conflicts_early conflicts⟩
  | none =>
  rw [conflicts] at ran
  cases intent : Fvapi.Store.mismatchedIntent state command with
  | true =>
    rw [intent] at ran
    cases ran
    exact .inl ⟨rfl, _, rfl, by decide⟩
  | false =>
  rw [intent] at ran
  dsimp only at ran
  rw [ite_eq_right Bool.false_ne_true] at ran
  by_cases owner : ¬ Fvapi.Store.ownerAllowed policy state command
  · rw [ite_eq_left owner] at ran
    cases ran
    exact .inl ⟨rfl, _, rfl, by decide⟩
  rw [ite_eq_right owner] at ran
  refine .inr ⟨?_, initial, Classical.not_not.mp binding, basis, missing, conflicts, intent,
    Classical.not_not.mp owner⟩
  cases allocated : Fvapi.Store.allocateCommand state command facts with
  | mk allocation remaining =>
  rw [allocated] at ran
  cases allocation with
  | error error =>
    cases ran
    rfl
  | ok ids =>
  dsimp only at ran
  split at ran
  · cases ran
    rfl
  · split at ran <;> (cases ran; rfl)

theorem allocation_takes (state : Fvapi.Store.State) (command : Fvapi.Store.Command)
    (facts : Fvapi.Store.Facts) (valid : (toFacts facts).Valid) :
    Takes (toState state) (toCommand command) (facts.entropy.map toEntropy)
      ((Fvapi.Store.allocateCommand state command facts).2.map toEntropy) := by
  have entropyValid : FvapiSpec.Store.EntropyValid (facts.entropy.map toEntropy) :=
    ⟨by simp [FvapiSpec.Store.maxNumber], valid.2⟩
  have rowNeed := (needsRowExact state command).symm
  have answerNeed := (needsAnswerExact command).symm
  have first := FvapiProof.Store.Model.allocationRun (Fvapi.Store.allocatedIds state)
    facts.entropy entropyValid
  dsimp only at first
  cases produced : Fvapi.Store.allocate (Fvapi.Store.allocatedIds state) 8 facts.entropy with
  | mk result remaining =>
  rw [produced, allocatedIdsExact] at first
  simp only [allocatedIdsExact] at produced
  cases row : Fvapi.Store.needsRow state command <;>
    cases answer : Fvapi.Store.needsAnswer command
  · simpa [Fvapi.Store.allocateCommand, row, answer] using
      Takes.none (rowNeed.trans row) (answerNeed.trans answer)
  · have differ : FvapiSpec.Store.needsRow (toState state) (toCommand command) ≠
        FvapiSpec.Store.needsAnswer (toCommand command) := by
      rw [rowNeed.trans row, answerNeed.trans answer]
      decide
    have taken := Takes.one differ first
    cases result <;> simpa [Fvapi.Store.allocateCommand, row, answer, produced] using taken
  · have differ : FvapiSpec.Store.needsRow (toState state) (toCommand command) ≠
        FvapiSpec.Store.needsAnswer (toCommand command) := by
      rw [rowNeed.trans row, answerNeed.trans answer]
      decide
    have taken := Takes.one differ first
    cases result <;> simpa [Fvapi.Store.allocateCommand, row, answer, produced] using taken
  · cases result with
    | error error =>
      simpa [Fvapi.Store.allocateCommand, row, answer, produced] using
        Takes.first (rowNeed.trans row) (answerNeed.trans answer) first
    | ok id =>
      have second := FvapiProof.Store.Model.allocationRun
        (id :: Fvapi.Store.allocatedIds state) remaining (allocationRestValid entropyValid first)
      dsimp only at second
      cases completed : Fvapi.Store.allocate (id :: Fvapi.Store.allocatedIds state) 8 remaining with
      | mk chosen left =>
      rw [completed, allocatedIdsExact] at second
      simp only [allocatedIdsExact] at completed
      have taken := Takes.both (rowNeed.trans row) (answerNeed.trans answer) first second
      cases chosen <;>
        simpa [Fvapi.Store.allocateCommand, row, answer, produced, completed] using taken

/-- The checks that a command has passed exclude every error that comes before its ids. -/
theorem passed_late {implementation : Fvapi.Store.OwnerPolicy}
    {policy : FvapiSpec.Store.OwnerPolicy} (bridge : OwnerBridge implementation policy)
    {state : Fvapi.Store.State}
    {command : Fvapi.Store.Command} {facts : Fvapi.Store.Facts}
    (passed : Passed implementation state command facts) {error : FvapiSpec.Store.Error}
    (failed : FvapiSpec.Store.Fails policy (toState state) (toCommand command) (toFacts facts)
      error) : errorRank .entropyUnavailable ≤ errorRank error := by
  have structured := commandStructureFrom (toState state) (toFacts facts) (toCommand command)
  have binding := callerBindingsFrom (toState state) (toCommand command)
  have basis := basisInvalidFrom (toState state) (toCommand command)
  have missing := missingNoneFrom policy (toState state) (toCommand command) (toFacts facts)
  have conflicts := conflictsNoneFrom policy (toState state) (toCommand command) (toFacts facts)
  have intent := mismatchedIntentFrom policy (toState state) (toCommand command) (toFacts facts)
  have owner := ownerAllowedFrom implementation policy bridge (toState state) (toCommand command)
  simp only [stateRoundTrip, factsRoundTrip, commandRoundTrip] at structured binding basis
  simp only [stateRoundTrip, commandRoundTrip] at missing conflicts intent owner
  cases error with
  | invalid =>
    refine absurd ?_ passed.initial
    cases failed with
    | invalid wrong =>
      rcases wrong with malformed | structural
      · exact .inr (.inl fun good => malformed ((commandWellFormedExact facts command).mp good))
      · exact .inr (.inr fun good => structural (structured.mp good))
  | callerReference =>
    cases failed with
    | binding wrong => exact absurd (binding.mp passed.binding) wrong
  | staleBasis =>
    cases failed with
    | basis wrong => exact absurd (basis.mpr wrong) passed.basis
  | missingEntry => exact absurd failed (missing.mp passed.missing).1
  | missingRow => exact absurd failed (missing.mp passed.missing).2
  | revisionConflict => exact absurd failed (conflicts.mp passed.conflicts).1
  | duplicate => exact absurd failed (conflicts.mp passed.conflicts).2
  | idempotencyMismatch =>
    exact absurd (intent.mpr failed) (by rw [passed.intent]; decide)
  | ownerRejected =>
    cases failed with
    | owner wrong => exact absurd (owner.mp passed.owner) wrong
  | entropyUnavailable => decide
  | collisionExhausted => decide
  | overflow field => exact (by decide : 7 ≤ 8)

/-- One step of the reviewed transition, as the prepared decision takes it. -/
theorem proposal_applies {implementation : Fvapi.Store.OwnerPolicy}
    {policy : FvapiSpec.Store.OwnerPolicy} (bridge : OwnerBridge implementation policy)
    {state next : Fvapi.Store.State} {command : Fvapi.Store.Command} {facts : Fvapi.Store.Facts}
    {result : Except Fvapi.Store.Error Fvapi.Store.Result} {rest : List Fvapi.Store.Entropy}
    (valid : (toState state).Valid) (factsValid : (toFacts facts).Valid)
    (ran : Fvapi.Store.typedProposal implementation state command facts = (next, result, rest)) :
    FvapiSpec.Store.Apply policy (toState state) (toCommand command) (toFacts facts) (toState next)
      ((result.mapError toError).map toResult) := by
  refine (privateApplyExact implementation policy bridge (toState state) (toCommand command)
    (toFacts facts) _ _ valid factsValid).mp ?_
  unfold privateApplyProjection
  simp only [stateRoundTrip, factsRoundTrip, commandRoundTrip, ran]
  cases result <;> rfl

theorem proposal_uses {implementation : Fvapi.Store.OwnerPolicy}
    (bridge : OwnerBridge implementation FvapiSpec.Store.structuralPolicy)
    {state next : Fvapi.Store.State} {command : Fvapi.Store.Command} {now : Nat}
    {tape rest : List Fvapi.Store.Entropy}
    {result : Except Fvapi.Store.Error Fvapi.Store.Result} (valid : (toState state).Valid)
    (factsValid : (toFacts ⟨now, tape⟩).Valid)
    (ran : Fvapi.Store.typedProposal implementation state command ⟨now, tape⟩ =
      (next, result, rest)) :
    Uses now (toState state) (toCommand command) (tape.map toEntropy) (rest.map toEntropy) := by
  rcases proposal_rest ran with ⟨rfl, error, rfl, early⟩ | ⟨rfl, passed⟩
  · have applied := proposal_applies bridge valid factsValid ran
    generalize toState next = later at applied
    cases applied with
    | rejected first => exact .none first.1 early
  · exact .drawn (fun _ failed => passed_late bridge passed failed)
      (allocation_takes state command ⟨now, tape⟩ factsValid)

/-! ## The same command under other addresses -/

section Moves

variable {hash : FvapiSpec.Store.Hash} {load more : FvapiSpec.Store.Kind → Value →
  Except FvapiSpec.Store.DecisionError Value} {A B : FvapiSpec.Store.AddressMap}
  {state : FvapiSpec.Store.State}

/-- A command names the address of one fact alone: the audit that its row's resolution rests on. -/
theorem command_congr (agree : ∀ caller id row held,
      FvapiSpec.Store.latestRow state caller id = some row → row.resolved = some held →
        A (.audit held.request) = B (.audit held.request)) (value : Value) :
    commandAt hash load A state value = commandAt hash load B state value := by
  have same : resolvedAt hash A state = resolvedAt hash B state := by
    funext context command
    unfold resolvedAt
    cases FvapiSpec.Store.member command "resolved" with
    | none => rfl
    | some given =>
      cases found : (FvapiSpec.Store.latestRow state context.actor.caller
          (FvapiSpec.Store.textAt command "row")).bind FvapiSpec.Store.Row.resolved with
      | none => rfl
      | some held =>
        obtain ⟨row, latest, resolved⟩ := Option.bind_eq_some_iff.mp found
        dsimp only
        rw [agree _ _ row held latest resolved]
  unfold commandAt
  rw [same]

end Moves

/-! ## A turn -/

section Turns

open FvapiProof.Store.ServeRead
open FvapiProof.Store.StartupCongruence (Agree EntriesAdmitted resolved_request_root
  meaning_congr_admitted delivery_congr)

/-- The audits that a valid state's rows rest on are among its facts. -/
theorem rests_agree {state : FvapiSpec.Store.State} {A B : FvapiSpec.Store.AddressMap}
    (valid : state.Valid)
    (agree : Agree A B (state.authority.flatMap FvapiSpec.Store.Event.roots)) :
    ∀ caller id row held, FvapiSpec.Store.latestRow state caller id = some row →
      row.resolved = some held → A (.audit held.request) = B (.audit held.request) := by
  intro caller id row held latest resolved
  have inside : row ∈ state.revisions := by
    unfold FvapiSpec.Store.latestRow at latest
    exact List.mem_reverse.mp (List.mem_of_find?_eq_some latest)
  exact agree _ (resolved_request_root valid row.revision inside (Nat.le_refl _) held
    (by rw [resolved]; rfl))

/-- An accepted decision reads the addresses of the facts that it leaves alone. -/
theorem decision_congr {policy : FvapiSpec.Store.OwnerPolicy} {hash : FvapiSpec.Store.Hash}
    {before : FvapiSpec.Store.State} {command : FvapiSpec.Store.Command}
    {facts : FvapiSpec.Store.Facts} {A B : FvapiSpec.Store.AddressMap}
    {objects : FvapiSpec.Store.ObjectObservations} {effect : FvapiSpec.Store.Effect}
    {reads : List FvapiSpec.Store.ObjectKey}
    (decided : FvapiSpec.Store.PublicDecision policy hash ⟨before, command, facts, A, objects⟩
      (.ok effect) reads) (valid : effect.state.Valid) (admitted : EntriesAdmitted effect.state)
    (agree : Agree A B (effect.state.authority.flatMap FvapiSpec.Store.Event.roots)) :
    FvapiSpec.Store.PublicDecision policy hash ⟨before, command, facts, B, objects⟩ (.ok effect)
      reads := by
  cases decided with
  | effect applied visited built =>
    rename_i proposal result cache
    have inside : ∀ logical ∈ (proposal.authority.drop before.authority.length).flatMap
        FvapiSpec.Store.Event.roots, logical ∈ proposal.authority.flatMap
          FvapiSpec.Store.Event.roots := by
      intro logical member
      obtain ⟨event, eventIn, rootIn⟩ := List.mem_flatMap.mp member
      exact List.mem_flatMap.mpr ⟨event, List.mem_of_mem_drop eventIn, rootIn⟩
    have roots : FvapiSpec.Store.candidateRoots ⟨before, command, facts, A, objects⟩ proposal =
        FvapiSpec.Store.candidateRoots ⟨before, command, facts, B, objects⟩ proposal := by
      unfold FvapiSpec.Store.candidateRoots
      dsimp only
      congr 1
      exact List.map_congr_left fun logical member => by rw [agree logical (inside logical member)]
    refine .effect applied (roots ▸ visited) ?_
    obtain ⟨world, held, closed, values, meanings, delivered, crossed, provided, callers⟩ := built
    refine ⟨world, held, roots ▸ closed, values, fun logical member => ?_, delivery_congr agree
      delivered, roots ▸ crossed, provided, roots ▸ callers⟩
    obtain ⟨payload, means⟩ := meanings logical member
    refine ⟨payload, ?_⟩
    dsimp only at means ⊢
    rw [← agree logical (inside logical member)]
    exact meaning_congr_admitted valid admitted agree (inside logical member) means

variable {implementation : Fvapi.Store.OwnerPolicy} {hash : Fvapi.Store.Hash}
  {state : Fvapi.Store.State} {command : Fvapi.Store.Command} {data : Fvapi.Store.CandidateData}
  {build : Fvapi.Store.CandidateData → Fvapi.Store.State → Fvapi.Store.Result →
    Except Fvapi.Store.ReadError Fvapi.Store.CandidateData}

/-- The candidates that a prepared decision leaves are those of its typed proposal. -/
theorem prepared_rest (facts : Fvapi.Store.Facts) : ∃ next result,
    Fvapi.Store.typedProposal implementation state command facts = (next, result,
      (Fvapi.Store.decidePrepared implementation hash state command facts data
        build).1.remaining) := by
  rw [Fvapi.Store.decidePrepared_eq_fast]
  unfold Fvapi.Store.decidePreparedFast
  cases computed : Fvapi.Store.typedProposal implementation state command facts with
  | mk next tail =>
  obtain ⟨result, rest⟩ := tail
  refine ⟨next, result, ?_⟩
  cases result with
  | error error => rfl
  | ok result =>
  dsimp only
  cases build data next result with
  | error error => rfl
  | ok built =>
  dsimp only
  split
  · rfl
  · split <;> rfl

/-- What a turn asks of the builder of its records: it adds these to the data; where it cannot,
something was to be added. -/
structure Builds (hash : Fvapi.Store.Hash) (build : Fvapi.Store.CandidateData →
    Fvapi.Store.State → Fvapi.Store.Result →
    Except Fvapi.Store.ReadError Fvapi.Store.CandidateData) (state : Fvapi.Store.State)
    (data : Fvapi.Store.CandidateData) : Prop where
  adds : ∀ {next result more}, build data next result = .ok more →
    ServeAdds.Step hash state next data more
  fails : ∀ {next result read}, build data next result = .error read → next ≠ state ∧
    ∃ stage ∈ ([.reference, .genericEnvelope, .payload, .graph] :
        List FvapiSpec.Store.CorruptStage), Convert.error read = .corrupt stage

/-- What an accepted command has put on record. -/
theorem prepared_adds {facts : Fvapi.Store.Facts} {effect : Fvapi.Store.Effect}
    (builds : Builds hash build state data)
    (ok : (Fvapi.Store.decidePrepared implementation hash state command facts data
      build).1.outcome = .ok effect) :
    ServeAdds.Step hash state effect.state data
      (Fvapi.Store.decidePrepared implementation hash state command facts data build).2 := by
  rw [Fvapi.Store.decidePrepared_eq_fast] at ok ⊢
  unfold Fvapi.Store.decidePreparedFast at ok ⊢
  cases computed : Fvapi.Store.typedProposal implementation state command facts with
  | mk next tail =>
  obtain ⟨result, rest⟩ := tail
  rw [computed] at ok
  cases result with
  | error error => cases ok
  | ok result =>
  dsimp only at ok ⊢
  cases built : build data next result with
  | error error =>
    rw [built] at ok
    cases ok
  | ok trial =>
  rw [built] at ok
  dsimp only at ok ⊢
  generalize Fvapi.Store.visitList hash trial.observe [] _ = walked at ok ⊢
  obtain ⟨loaded, reads⟩ := walked
  cases loaded with
  | error error => cases ok
  | ok cache =>
  dsimp only at ok ⊢
  split at ok
  · next good =>
    cases ok
    simp only [good, ↓reduceIte, Except.isOk, Except.toBool]
    exact builds.adds built
  · cases ok

/-- A refusal is that of the reviewed decision, over the data that it was tried with, or no record
can be made of something that the command adds. -/
theorem prepared_refused {policy : FvapiSpec.Store.OwnerPolicy}
    (bridge : OwnerBridge implementation policy) {facts : Fvapi.Store.Facts}
    {error : Fvapi.Store.DecisionError} (valid : (toState state).Valid)
    (factsValid : (toFacts facts).Valid) (builds : Builds hash build state data)
    (refused : (Fvapi.Store.decidePrepared implementation hash state command facts data
      build).1.outcome = .error error) :
    (∃ next trial reads, (toState next = toState state ∨ ∃ result, FvapiSpec.Store.Apply policy
        (toState state) (toCommand command) (toFacts facts) (toState next) (.ok result)) ∧
      ServeAdds.Step hash state next data trial ∧ FvapiSpec.Store.PublicDecision policy
        (Convert.hash hash) ⟨toState state, toCommand command,
        toFacts facts, toAddress trial.address, observed trial.observe⟩
          (.error (decisionError error)) reads) ∨
    ∃ next result, ∃ stage ∈ ([.reference, .genericEnvelope, .payload, .graph] :
        List FvapiSpec.Store.CorruptStage),
      FvapiSpec.Store.Apply policy (toState state) (toCommand command) (toFacts facts) next
        (.ok result) ∧ next ≠ toState state ∧ decisionError error = .object (.corrupt stage) := by
  unfold Fvapi.Store.decidePrepared at refused
  cases computed : Fvapi.Store.typedProposal implementation state command facts with
  | mk next tail =>
  obtain ⟨result, rest⟩ := tail
  have applied := proposal_applies bridge valid factsValid computed
  have decided : ∀ trial : Fvapi.Store.CandidateData, (Fvapi.Store.decide implementation hash
      ⟨state, command, facts, trial.address, trial.observe⟩).outcome = .error error →
      ∃ reads, FvapiSpec.Store.PublicDecision policy (Convert.hash hash) ⟨toState state,
        toCommand command, toFacts facts, toAddress trial.address, observed trial.observe⟩
          (.error (decisionError error)) reads := by
    intro trial is
    have sound := decideSoundOfProposal implementation policy hash
      ⟨state, command, facts, trial.address, trial.observe⟩ next result rest computed applied
    rw [is] at sound
    exact ⟨_, sound⟩
  rw [computed] at refused
  cases result with
  | error wrong =>
    obtain ⟨reads, is⟩ := decided data refused
    exact .inl ⟨state, data, reads, .inl rfl, .refl _, is⟩
  | ok result =>
  dsimp only at refused
  cases built : build data next result with
  | error read =>
    rw [built] at refused
    cases refused
    obtain ⟨other, stage, known, is⟩ := builds.fails built
    refine .inr ⟨_, _, stage, known, applied, fun same => other ?_, congrArg _ is⟩
    have back := congrArg fromState same
    rwa [stateRoundTrip, stateRoundTrip] at back
  | ok trial =>
    rw [built] at refused
    obtain ⟨reads, is⟩ := decided trial refused
    exact .inl ⟨next, trial, reads, .inr ⟨_, applied⟩, builds.adds built, is⟩

variable {A : FvapiSpec.Store.AddressMap} {value : Value} {now : Nat}
  {tape : List Fvapi.Store.Entropy}

theorem turn_unread {error : Fvapi.Store.DecisionError} (valid : (toState state).Valid)
    (agree : Agree (toAddress data.address) A
      ((toState state).authority.flatMap FvapiSpec.Store.Event.roots))
    (parsed : Fvapi.Store.DevRuntime.commandParser hash state data value = .ok (.error error)) :
    Turn (Convert.hash hash) now A (toState state) (observed data.observe) value
      (tape.map toEntropy) (tape.map toEntropy) (observed data.observe)
        (.error (decisionError error)) := by
  refine .unread ?_
  obtain ⟨schema, form, ⟨wrong, is⟩ | ⟨good, read⟩⟩ := parser_cases parsed
  · cases is
    exact .unlike form wrong
  · rw [command_congr (rests_agree valid agree)] at read
    have reads := Reads.read (address := A) (state := toState state) form good
      (loaded_loads (Convert.hash hash) (observed data.observe))
    rw [read] at reads
    exact reads

/-- The command that the engine has read = the one that the value stands for. -/
theorem parsed_reads (valid : (toState state).Valid)
    (agree : Agree (toAddress data.address) A
      ((toState state).authority.flatMap FvapiSpec.Store.Event.roots))
    (parsed : Fvapi.Store.DevRuntime.commandParser hash state data value = .ok (.ok command)) :
    Reads (Convert.hash hash) (observed data.observe) A (toState state) value
      (.ok (toCommand command)) := by
  obtain ⟨schema, form, ⟨_, is⟩ | ⟨good, read⟩⟩ := parser_cases parsed
  · cases is
  rw [command_congr (rests_agree valid agree)] at read
  have reads := Reads.read (address := A) (state := toState state) form good
    (loaded_loads (Convert.hash hash) (observed data.observe))
  rwa [read] at reads

theorem turn_refused (bridge : OwnerBridge implementation FvapiSpec.Store.structuralPolicy)
    {error : Fvapi.Store.DecisionError} (valid : (toState state).Valid)
    (factsValid : (toFacts ⟨now, tape⟩).Valid) (builds : Builds hash build state data)
    (bound : FvapiProof.Store.G4Step.RootsBound state data)
    (agree : Agree (toAddress data.address) A
      ((toState state).authority.flatMap FvapiSpec.Store.Event.roots))
    (parsed : Fvapi.Store.DevRuntime.commandParser hash state data value = .ok (.ok command))
    (refused : (Fvapi.Store.decidePrepared implementation hash state command ⟨now, tape⟩ data
      build).1.outcome = .error error) :
    Turn (Convert.hash hash) now A (toState state) (observed data.observe) value
      (tape.map toEntropy) ((Fvapi.Store.decidePrepared implementation hash state command
        ⟨now, tape⟩ data build).1.remaining.map toEntropy) (observed data.observe)
          (.error (decisionError error)) := by
  have reads := parsed_reads valid agree parsed
  obtain ⟨next, result, ran⟩ := prepared_rest (implementation := implementation) (hash := hash)
    (state := state) (command := command) (data := data) (build := build) ⟨now, tape⟩
  have uses := proposal_uses bridge valid factsValid ran
  rcases prepared_refused bridge valid factsValid builds refused with
    ⟨next, trial, keys, aimed, step, decided⟩ |
      ⟨later, whole, stage, known, applied, other, is⟩
  · refine .refused reads aimed (ServeAdds.step_adds step fun _ _ => rfl)
      (fun logical inside => ?_) decided uses
    have root := FvapiProof.Store.StartupCongruence.logical_root valid inside
    exact (FvapiProof.Store.WriterLoop.roots_agree bound step.grows.2 logical root).symm.trans
      (agree logical root)
  · rw [is]
    exact .unmade reads applied other known uses

theorem turn_done (bridge : OwnerBridge implementation FvapiSpec.Store.structuralPolicy)
    {effect : Fvapi.Store.Effect} (valid : (toState state).Valid)
    (admitted : EntriesAdmitted (toState state)) (factsValid : (toFacts ⟨now, tape⟩).Valid)
    (more : ServeAdds.Step hash state effect.state data (Fvapi.Store.decidePrepared implementation
      hash state command ⟨now, tape⟩ data build).2)
    (agree : Agree (toAddress data.address) A
      ((toState state).authority.flatMap FvapiSpec.Store.Event.roots))
    (after : Agree (toAddress (Fvapi.Store.decidePrepared implementation hash state command
        ⟨now, tape⟩ data build).2.address) A
      ((toState effect.state).authority.flatMap FvapiSpec.Store.Event.roots))
    (parsed : Fvapi.Store.DevRuntime.commandParser hash state data value = .ok (.ok command))
    (ok : (Fvapi.Store.decidePrepared implementation hash state command ⟨now, tape⟩ data
      build).1.outcome = .ok effect) :
    Turn (Convert.hash hash) now A (toState state) (observed data.observe) value
      (tape.map toEntropy) ((Fvapi.Store.decidePrepared implementation hash state command
        ⟨now, tape⟩ data build).1.remaining.map toEntropy)
          (observed (Fvapi.Store.decidePrepared implementation hash state command ⟨now, tape⟩ data
            build).2.observe) (.ok (decisionEffect effect)) := by
  obtain ⟨next, result, ran⟩ := prepared_rest (implementation := implementation) (hash := hash)
    (state := state) (command := command) (data := data) (build := build) ⟨now, tape⟩
  obtain ⟨-, decided⟩ := FvapiProof.Store.G4Step.decidePrepared_ok ok
  obtain ⟨keys, accepted⟩ := FvapiProof.Store.WriterLoop.decide_public implementation _ bridge
    decided valid
  have later := FvapiProof.Store.G4Step.decide_valid' implementation _ bridge decided valid
  have entries : EntriesAdmitted (toState effect.state) := by
    cases accepted with
    | effect applied _ _ => exact FvapiProof.Store.StartupCongruence.apply_entries applied admitted
  exact .done (parsed_reads valid agree parsed)
    (ServeAdds.step_adds more fun logical inside =>
      after logical (FvapiProof.Store.StartupCongruence.logical_root later inside))
    (decision_congr accepted later entries after) (proposal_uses bridge valid factsValid ran)

end Turns

end FvapiProof.Store.ServeTurn
