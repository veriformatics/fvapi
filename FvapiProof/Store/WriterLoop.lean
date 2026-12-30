import FvapiProof.Store.G4Step
import FvapiProof.Store.StartupSound
import FvapiProof.Store.WriterLogical
import FvapiProof.Store.WriterReplay
import FvapiProof.Store.WriterStreams

open private Fvapi.Store.preparedLoop from FvapiRef.Store.Apply

/-! What a batch keeps: the drain loop carries every reading of the working state + its data that
data growth and one accepted decision keep. Two such readings: the accepted commands so far are
one serial run of the reviewed step, and the committed logical roots mean what they say. -/
namespace FvapiProof.Store.WriterLoop

open Fvapi.Store FvapiProof.Store.G4Step FvapiProof.Store.K2Clean FvapiProof.Store.LiveSeal
open FvapiSpec.StoreModel FvapiSpec.Store.Formats
open FvapiProof.Store.StartupSound (modelAddress model_mapping)
open FvapiProof.Store.WriterLogical

/-- A reading of the working state + data a batch may rely on. -/
structure LoopInv (implementation : OwnerPolicy) (hash : Hash)
    (Inv : State → CandidateData → Prop) : Prop where
  grow : ∀ {state : State} {data grown : CandidateData}, (toState state).Valid →
    RootsBound state data → DataGrows data grown → Inv state data → Inv state grown
  step : ∀ {state : State} {data : CandidateData} {command : Command} {facts : Facts}
    {effect : Effect}, (toState state).Valid → RootsBound state data → Inv state data →
    (Fvapi.Store.decide implementation hash
      ⟨state, command, facts, data.address, data.observe⟩).outcome = .ok effect →
    Inv effect.state data

/-- The frozen batch ends at its base, or publishes one generation over a state the loop reached. -/
theorem preparedLoop_carries (implementation : OwnerPolicy)
    (policy : FvapiSpec.Store.OwnerPolicy) (bridge : OwnerBridge implementation policy)
    {ρ ε : Type} {hash : Hash} {before : State} {now : Nat} {base : CandidateData}
    {parse : State → CandidateData → ρ → Except ε (Except DecisionError Command)}
    {build : State → CandidateData → State → Result → Except ReadError CandidateData}
    (buildGrows : ∀ st d next res d', build st d next res = .ok d' → DataGrows d d')
    {Inv : State → CandidateData → Prop} (inv : LoopInv implementation hash Inv)
    (beforeValid : (toState before).Valid) (beforeBound : RootsBound before base)
    (start : Inv before base) :
    ∀ (inputs : List ρ) (state : State) (data : CandidateData) (remaining : List Entropy)
      (outcomes : List (Except DecisionError Settled)) (reads : List (List ObjectKey))
      (batch : PreparedBatch),
      (toState state).Valid → RootsBound state data → DataGrows base data → Inv state data →
      Fvapi.Store.preparedLoop implementation hash before now base parse build inputs state data
        remaining outcomes reads = .ok batch →
      (batch.state = before ∧ Inv before batch.data) ∨
      ∃ last, Inv last batch.data ∧ (toState last).Valid ∧ RootsBound last batch.data ∧
        last.counters.operation ≠ before.counters.operation ∧ before.generation < maxNumber ∧
        batch.state = { last with generation := before.generation + 1 }
  | [], state, data, remaining, outcomes, reads, batch, valid, bound, grows, holds, ran => by
    simp only [Fvapi.Store.preparedLoop, Except.ok.injEq] at ran
    subst ran
    unfold Fvapi.Store.finalizeOutcomes
    dsimp only
    by_cases noOps : state.counters.operation = before.counters.operation
    · simp only [noOps, ↓reduceIte]
      exact .inl ⟨trivial, inv.grow beforeValid beforeBound grows start⟩
    · simp only [noOps, ↓reduceIte]
      by_cases room : before.generation < maxNumber
      · simp only [room, ↓reduceIte]
        exact .inr ⟨state, holds, valid, bound, noOps, trivial, rfl⟩
      · simp only [room, ↓reduceIte]
        have ne : ¬ before.counters.operation = state.counters.operation := fun h => noOps h.symm
        simp only [ne, ↓reduceIte]
        exact .inl ⟨trivial, start⟩
  | input :: rest, state, data, remaining, outcomes, reads, batch, valid, bound, grows, holds,
      ran => by
    simp only [Fvapi.Store.preparedLoop] at ran
    split at ran
    · cases ran
    · exact preparedLoop_carries implementation policy bridge buildGrows inv beforeValid
        beforeBound start rest _ _ _ _ _ batch valid bound grows holds ran
    · rename_i command _
      by_cases accepted : ∃ effect, (decidePrepared implementation hash state command
          ⟨now, remaining⟩ data (build state)).1.outcome = .ok effect
      · obtain ⟨effect, ok⟩ := accepted
        obtain ⟨dataIs, decided⟩ := decidePrepared_ok ok
        have dataGrows : DataGrows data (decidePrepared implementation hash state command
            ⟨now, remaining⟩ data (build state)).2 := by
          rcases dataIs with same | ⟨p, r, built⟩
          · rw [same]
            exact dataGrows_refl data
          · exact buildGrows state data p r _ built
        rw [ok] at ran
        have grownBound := rootsBound_keeps bound dataGrows
        have nextValid := decide_valid' implementation policy bridge decided valid
        exact preparedLoop_carries implementation policy bridge buildGrows inv beforeValid
          beforeBound start rest _ _ _ _ _ batch nextValid
          (decide_rootsBound decided nextValid grownBound) (dataGrows_trans grows dataGrows)
          (inv.step valid grownBound (inv.grow valid bound dataGrows holds) decided) ran
      · have refused : ∀ effect, (decidePrepared implementation hash state command
            ⟨now, remaining⟩ data (build state)).1.outcome ≠ .ok effect :=
          fun effect same => accepted ⟨effect, same⟩
        have kept := decidePrepared_refused refused
        cases outcome : (decidePrepared implementation hash state command ⟨now, remaining⟩ data
            (build state)).1.outcome with
        | ok effect => exact absurd outcome (refused effect)
        | error e =>
          rw [outcome] at ran
          rw [kept] at ran
          exact preparedLoop_carries implementation policy bridge buildGrows inv beforeValid
            beforeBound start rest _ _ _ _ _ batch valid bound grows holds ran

/-- An accepted production decision is an accepted reviewed decision. -/
theorem decide_public (implementation : OwnerPolicy) (policy : FvapiSpec.Store.OwnerPolicy)
    (bridge : OwnerBridge implementation policy) {hash : Hash} {input : CheckedInput}
    {effect : Effect}
    (decided : (Fvapi.Store.decide implementation hash input).outcome = .ok effect)
    (valid : (toState input.before).Valid) :
    ∃ reads, FvapiSpec.Store.PublicDecision policy (Convert.hash hash) (Convert.checkedInput input)
      (.ok (Model.decisionEffect effect)) reads := by
  have exact := (Model.decideExactOfPrivateApply implementation policy
    (Model.privateApplyExact implementation policy bridge) hash input valid
    (decide_factsValid decided) (Model.decisionOutcome
      (Fvapi.Store.decide implementation hash input).outcome)
    ((Fvapi.Store.decide implementation hash input).reads.map Convert.key)).mp rfl
  rw [decided] at exact
  exact ⟨_, exact⟩

section Serial

/-- The accepted commands since the batch's base, one serial run under the startup's policy. -/
def SerialFrom (before state : State) : Prop :=
  ∃ kept oks, FvapiSpec.Store.Serial FvapiSpec.Store.structuralPolicy (toState before) kept
    (toState state) oks ∧ (∀ r ∈ oks, r.isOk = true) ∧ ∀ command ∈ kept, command.2.Valid

theorem serial_loop (implementation : OwnerPolicy) (policy : FvapiSpec.Store.OwnerPolicy)
    (bridge : OwnerBridge implementation policy) (hash : Hash) (before : State) :
    LoopInv implementation hash fun state _ => SerialFrom before state := by
  refine ⟨fun _ _ _ holds => holds, ?_⟩
  intro state data command facts effect valid _ holds decided
  obtain ⟨_, accepted⟩ := decide_public implementation policy bridge decided valid
  obtain ⟨kept, oks, run, good, inside⟩ := holds
  cases accepted with
  | effect applied _ _ =>
    refine ⟨kept ++ [_], oks ++ [_],
      WriterReplay.serial_snoc run (WriterReplay.apply_structural applied), ?_, ?_⟩
    · intro r member
      rcases List.mem_append.mp member with old | new
      · exact good r old
      · rw [List.mem_singleton.mp new]
        rfl
    · intro command member
      rcases List.mem_append.mp member with old | new
      · exact inside command old
      · rw [List.mem_singleton.mp new]
        exact decide_factsValid decided

end Serial

section Logical

/-- The logical half of the representation over the writer's own data. -/
def LogicalAt (hash : Hash) (state : State) (data : CandidateData) : Prop :=
  LogicalRep (Convert.hash hash) (toState state) (modelAddress data.address)
      (Convert.world data.world) ∧
    StartupCongruence.EntriesAdmitted (toState state)

/-- Bindings that only grow keep the address of every authority root. -/
theorem roots_agree {state : State} {data grown : CandidateData} (bound : RootsBound state data)
    (keeps : LogicalKeeps data grown) :
    StartupCongruence.Agree (modelAddress data.address) (modelAddress grown.address)
      ((toState state).authority.flatMap FvapiSpec.Store.Event.roots) := by
  intro logical member
  simp only [toState, chron_eq, List.mem_flatMap, List.mem_map] at member
  obtain ⟨_, ⟨event, eventIn, rfl⟩, rootIn⟩ := member
  simp only [toEvent, List.mem_map] at rootIn
  obtain ⟨production, productionIn, rfl⟩ := rootIn
  rw [model_mapping, model_mapping, F2Authority.address_keeps keeps (bound production (by
    rw [Hist.flatMap_eq]
    exact List.mem_flatMap.mpr ⟨event, eventIn, productionIn⟩))]

theorem logical_loop (implementation : OwnerPolicy) (policy : FvapiSpec.Store.OwnerPolicy)
    (bridge : OwnerBridge implementation policy) (hash : Hash) :
    LoopInv implementation hash (LogicalAt hash) := by
  constructor
  · intro state data grown valid bound grows holds
    exact ⟨holds.1.carry valid holds.2 (StartupStep.Grows.refl _) rfl (roots_agree bound grows.2)
      (agree_of_grows holds.1.closure (world_grows grows.1)) rfl, holds.2⟩
  · intro state data command facts effect valid _ holds decided
    obtain ⟨_, accepted⟩ := decide_public implementation policy bridge decided valid
    exact decision_carries accepted (data_source_world data) holds.1 valid holds.2
      (fun _ _ => rfl) SnapshotLocal.agree_refl

end Logical

section Batch

open FvapiSpec.Store (CommittedState ReplayAuthority)

/-- What the state + the data of an installed root say together, beside its stored history. -/
structure Replayable (hash : Hash) (state : State) (data : CandidateData) : Prop where
  committed : CommittedState (toState state)
  replayed : ReplayAuthority (toState state)
  logical : LogicalAt hash state data

theorem Replayable.grow {hash : Hash} {state : State} {data grown : CandidateData}
    (holds : Replayable hash state data) (bound : RootsBound state data)
    (grows : DataGrows data grown) : Replayable hash state grown :=
  ⟨holds.committed, holds.replayed, holds.logical.1.carry holds.committed.1 holds.logical.2
    (StartupStep.Grows.refl _) rfl (roots_agree bound grows.2)
    (agree_of_grows holds.logical.1.closure (world_grows grows.1)) rfl, holds.logical.2⟩

/-- The frozen batch over a replayable root ends at one, grown by events of one new generation. -/
theorem frozenBatch_replayable (implementation : OwnerPolicy)
    (policy : FvapiSpec.Store.OwnerPolicy) (bridge : OwnerBridge implementation policy)
    {ρ ε : Type} {before : State} {staged : CandidateData} {hash : Hash}
    {now : Nat} {entropy : List Entropy} {inputs : List ρ}
    {parse : State → CandidateData → ρ → Except ε (Except DecisionError Command)}
    {readHead : HeadReader} {founder : String} {batch : PreparedBatch}
    (holds : Replayable hash before staged) (bound : RootsBound before staged)
    (ran : decideBatchPrepared implementation hash before now entropy staged inputs parse
      (prepareRecords readHead founder hash) = .ok batch) :
    Replayable hash batch.state batch.data ∧ WriterStreams.Published before batch.state := by
  unfold decideBatchPrepared at ran
  have serial := serial_loop implementation policy bridge hash before
  have logical := logical_loop implementation policy bridge hash
  have inv : LoopInv implementation hash fun state data =>
      SerialFrom before state ∧ LogicalAt hash state data :=
    ⟨fun valid here grows both => ⟨serial.grow valid here grows both.1,
        logical.grow valid here grows both.2⟩,
      fun valid here both decided => ⟨serial.step valid here both.1 decided,
        logical.step valid here both.2 decided⟩⟩
  have start : SerialFrom before before := ⟨[], [], .nil, by simp, by simp⟩
  rcases preparedLoop_carries implementation policy bridge
    (fun _ _ _ _ _ built => prepareRecords_grows built) inv holds.committed.1 bound
    ⟨start, holds.logical⟩ inputs before staged entropy [] [] batch holds.committed.1 bound
    (dataGrows_refl staged) ⟨start, holds.logical⟩ ran with
    ⟨same, _, kept⟩ | ⟨last, ⟨⟨kept, oks, run, good, facts⟩, means⟩, valid, _, moved, room, same⟩
  · rw [same]
    exact ⟨⟨holds.committed, holds.replayed, kept⟩, holds.committed.1, holds.committed.1,
      StartupStep.Grows.refl _, [], by simp, by simp⟩
  · have grew : (toState before).counters.operation < (toState last).counters.operation := by
      have low := Model.serialOperation run
      have apart : (toState last).counters.operation ≠ (toState before).counters.operation := moved
      omega
    obtain ⟨committed, replayed⟩ :=
      WriterReplay.serial_publishes holds.committed holds.replayed facts run good grew room
    obtain ⟨added, authority, stamps, _⟩ := Model.serialAuthority run
    rw [same]
    exact ⟨⟨committed, replayed, means.1.carry valid means.2 (StartupStep.Grows.refl _) rfl
      (fun _ _ => rfl) SnapshotLocal.agree_refl rfl, means.2⟩, holds.committed.1, committed.1,
      (StartupGroups.serial_grows run good).trans (StartupStep.grows_publish _ _), added, authority,
      stamps⟩

open FvapiProof.Store.N6Index

/-- The driver's pure batch over a replayable root with exact sidecars ends at one. -/
theorem driverBatch_replayable (implementation : OwnerPolicy)
    (policy : FvapiSpec.Store.OwnerPolicy) (bridge : OwnerBridge implementation policy)
    {ρ ε : Type} {root : SealedRoot} {staged : CandidateData} {hash : Hash}
    {now : Nat} {entropy : List Entropy} {inputs : List ρ}
    {parse : State → CandidateData → ρ → Except ε (Except DecisionError Command)}
    {founder : String} {batch : PreparedBatch}
    (genExact : GenExact root.gens root.state) (rowExact : RowExact root.rows root.state)
    (holds : Replayable hash root.state root.data) (bound : RootsBound root.state root.data)
    (stagedGrows : DataGrows root.data staged)
    (ran : decideBatchPreparedWith (constructionValidIdx root.gens root.rows root.state)
      implementation hash root.state now entropy staged inputs parse
      (prepareRecordsIdx root.gens root.rows root.state founder hash) = .ok batch) :
    Replayable hash batch.state batch.data ∧ WriterStreams.Published root.state batch.state := by
  rw [N6Loop.decideBatchPreparedWith_eq genExact rowExact] at ran
  exact frozenBatch_replayable implementation policy bridge (holds.grow bound stagedGrows)
    (rootsBound_keeps bound stagedGrows) ran

/-- The model's demand batch over a replayable root, run over a valid tape, ends at one. -/
theorem demandBatch_replayable (implementation : OwnerPolicy)
    (policy : FvapiSpec.Store.OwnerPolicy) (bridge : OwnerBridge implementation policy)
    {ρ ε : Type} {root : SealedRoot} {staged : CandidateData} {hash : Hash}
    {now : Nat} {ids tape rest : List Entropy} {inputs : List ρ}
    {parse : State → CandidateData → ρ → Except ε (Except DecisionError Command)}
    {founder : String} {batch : DemandBatch}
    (genExact : GenExact root.gens root.state) (rowExact : RowExact root.rows root.state)
    (holds : Replayable hash root.state root.data) (bound : RootsBound root.state root.data)
    (stagedGrows : DataGrows root.data staged)
    (hids : Facts.Valid ⟨now, ids⟩) (htape : Facts.Valid ⟨now, tape⟩)
    (ran : (decideBatchPreparedDemandWith (constructionValidIdx root.gens root.rows root.state)
      implementation hash root.state ⟨now, ids⟩ staged inputs parse
      (prepareRecordsIdx root.gens root.rows root.state founder hash)).run tape =
        (.ok batch, rest)) :
    Replayable hash batch.state batch.data ∧ WriterStreams.Published root.state batch.state := by
  rw [N6Loop.decideBatchPreparedDemandWith_eq genExact rowExact] at ran
  have agree := ModelDemand.decideBatchPreparedDemand_run implementation hash root.state now ids
    tape staged inputs parse (prepareRecords historyHead? founder hash) hids htape
  rw [ran] at agree
  cases frozen : decideBatchPrepared implementation hash root.state now tape staged inputs parse
      (prepareRecords historyHead? founder hash) with
  | error e =>
    rw [frozen] at agree
    exact agree.elim
  | ok prepared =>
    rw [frozen] at agree
    obtain ⟨stateIs, dataIs, -, -, -⟩ := agree
    rw [stateIs, dataIs]
    exact frozenBatch_replayable implementation policy bridge (holds.grow bound stagedGrows)
      (rootsBound_keeps bound stagedGrows) frozen

end Batch

end FvapiProof.Store.WriterLoop
