import FvapiProof.Store.CrashRest

open private Fvapi.Store.DevRuntime.batchEvaluation Fvapi.Store.DevRuntime.evaluatedBatch
  Fvapi.Store.DevRuntime.renderOutcome Fvapi.Store.DevRuntime.stoppedOutcomes
  Fvapi.Store.DevRuntime.success from Fvapi.Store.DevRuntime
open private Fvapi.Store.DevRuntime.commandParser from FvapiRef.Store.DevRuntime

/-! U4B, B5: what a drain's evaluation comes to (contract `docs/contracts/U4B-native.md` § 4, O5):
the batch refused, for its root cannot be built, or without a change, or a root to be installed. -/
namespace FvapiProof.Store.CrashEvaluate

open Fvapi.Json Fvapi.Store Fvapi.Store.DevRuntime FvapiSpec.Store.Formats
open FvapiSpec.Store (HistoryPrefix)
open FvapiSpec.StoreModel (toState)
open FvapiProof.Store.StartupProject (member_object)
open FvapiProof.Store.G4Step FvapiProof.Store.G4Driver FvapiProof.Store.G4Model
open FvapiProof.Store.WriterInstalled (Installed demand_installed)
open FvapiProof.Store.SessionResident (Backed batch_backed)

/-! The answers. -/

/-- The error that an outcome tells, where it tells one, is the command's own. -/
def Own (outcome : Value) : Prop := ∀ error, member outcome "error" = some error →
  member error "tag" ≠ some (.str "stopped")

/-- An outcome that tells an error; the store's own says `status`. -/
def Halts (status : String) (outcome : Value) : Prop :=
  ∃ error, member outcome "error" = some error ∧
    (member error "tag" = some (.str "stopped") → member error "status" = some (.str status))

theorem decision_own (error : DecisionError) :
    member (DevRender.runtimeError (RuntimeError.ofDecision error)) "tag" ≠
      some (.str "stopped") := by
  cases error with
  | _ e =>
    cases e <;> simp [RuntimeError.ofDecision, DevRender.runtimeError, DevRender.semanticError,
      DevRender.readError, member_object]

theorem render_own {hash : Hash} {data : CandidateData} {outcome : Except DecisionError Settled}
    {value : Value} (ran : Fvapi.Store.DevRuntime.renderOutcome hash data outcome = .ok value) :
    Own value := by
  unfold Fvapi.Store.DevRuntime.renderOutcome DevRender.outcome at ran
  cases outcome with
  | error e =>
    cases ran
    intro error is
    rw [member_object] at is
    cases is
    exact decision_own e
  | ok settled =>
    dsimp only at ran
    split at ran
    · next result is =>
      cases ran
      obtain ⟨inner, _, rfl⟩ := FvapiProof.Store.TierB.map_eq_ok is
      intro error is
      rw [member_object] at is
      simp at is
    · cases ran

theorem renders_own {hash : Hash} {data : CandidateData} :
    ∀ {outcomes : List (Except DecisionError Settled)} {values : List Value},
      outcomes.mapM (Fvapi.Store.DevRuntime.renderOutcome hash data) = .ok values →
        ∀ value ∈ values, Own value
  | [], values, ran => by cases ran; exact fun _ h => by cases h
  | outcome :: rest, values, ran => by
    rw [List.mapM_cons] at ran
    obtain ⟨value, one, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
    obtain ⟨others, more, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
    cases ran
    intro item inside
    rcases List.mem_cons.mp inside with rfl | inside
    · exact render_own one
    · exact renders_own more item inside

/-- The name that an answer gives a status. -/
def statusName : CommitStatus → String
  | .knownNotCommitted => "known_not_committed" | .indeterminate => "indeterminate"

theorem stopped_halts (status : CommitStatus) : Halts (statusName status)
    (.object [("error", DevRender.runtimeError (.stopped status))]) := by
  refine ⟨_, by rw [member_object]; rfl, fun _ => ?_⟩
  cases status <;> (unfold DevRender.runtimeError; rw [member_object]; rfl)

theorem refused_halts (outcomes : List (Except DecisionError Settled)) :
    ∀ value ∈ Fvapi.Store.DevRuntime.stoppedOutcomes outcomes,
      Halts "known_not_committed" value := by
  intro value inside
  unfold Fvapi.Store.DevRuntime.stoppedOutcomes at inside
  obtain ⟨outcome, _, rfl⟩ := List.mem_map.mp inside
  cases outcome with
  | error e =>
    exact ⟨_, by rw [member_object]; rfl, fun tag => absurd tag (decision_own e)⟩
  | ok => exact stopped_halts .knownNotCommitted

/-! The evaluation. -/

/-- The tickets that a drain took leave the queue with these outcomes; its reply lists them. -/
structure Answers (state : Native.State) (root : SealedRoot) (tickets : List String)
    (outcomes : List Value) (queue : QueueState) (header : Value) : Prop where
  settled : settleTickets state.queue (state.queue.waiting.take tickets.length) outcomes
    (DevReply.terminalCharge root.state) = .ok queue
  header : header = DevRender.ok "drain" (.object [
    ("settled", .arr ((tickets.zip outcomes).map fun (ticket, outcome) => Value.object [
      ("ticket", .str ticket), ("result", outcome)])),
    ("snapshot", DevRender.summary root.state)])

/-- What a drain decides, in the words of the reviewed batch. -/
def decides (hash : Hash) (state : Native.State) (config : DevConfig.Config) (root : SealedRoot)
    (commands : List Value) : EntropyDemand (Except Trap DemandBatch) :=
  decideBatchPreparedDemand config.policy hash root.state ⟨config.clock, config.ids⟩ state.staged
    commands (Fvapi.Store.DevRuntime.commandParser hash)
      (prepareRecords historyHead? root.state.founder hash)

/-- The tails of its indexes stay below these thresholds. -/
def Fits (limits : Limits) (root : SealedRoot) : Prop := ∀ kind,
  (root.layout.views.get kind).tailCount ≤ limits.tailOperations ∧
    (root.layout.views.get kind).tailBytes ≤ limits.tailBytes

/-- What its evaluation comes to that has decided `prepared`. -/
inductive Leaf (hash : Hash) (state : Native.State) (config : DevConfig.Config) (root : SealedRoot)
    (tickets : List String) (prepared : DemandBatch) (ev : Evaluated) : Prop
  /-- No root can be built: nothing is written, the store is closed to more. -/
  | refused {queue : QueueState} : Answers state root tickets
        (Fvapi.Store.DevRuntime.stoppedOutcomes prepared.outcomes) queue ev.header →
      ev.target = saveState { state with poisoned := true, queue } → ev.publication = none →
      Leaf hash state config root tickets prepared ev
  /-- No command changed the store. -/
  | same {outcomes : List Value} {queue : QueueState} {released : List String} :
      prepared.outcomes.mapM (Fvapi.Store.DevRuntime.renderOutcome hash prepared.data) =
        .ok outcomes → Answers state root tickets outcomes queue ev.header →
      DataGrows state.staged prepared.data →
      prepared.state.counters.operation = root.state.counters.operation →
      ev.target = saveState { state with root := some root, staged := prepared.data, queue } →
      ev.publication = some ⟨config.filesystem, root, released, []⟩ →
      Leaf hash state config root tickets prepared ev
  /-- A new root, to be installed. -/
  | sealed {outcomes : List Value} {queue : QueueState} {installed : SealedRoot}
      {released : List String} :
      prepared.outcomes.mapM (Fvapi.Store.DevRuntime.renderOutcome hash prepared.data) =
        .ok outcomes → Answers state installed tickets outcomes queue ev.header →
      DataGrows state.staged installed.data → DataGrows prepared.data installed.data →
      installed.state = prepared.state →
      ev.target = saveState { state with root := some installed, staged := installed.data, queue } →
      ev.publication = some ⟨config.filesystem, root, released, []⟩ →
      Installed hash installed → Backed installed → DataGrows root.data installed.data →
      installed.state.founder = root.state.founder →
      root.state.counters.operation ≠ installed.state.counters.operation →
      installed.fresh = (FvapiProof.Store.LivePin.frozenReads hash installed).filter
        (fun key => !root.live.contains key) →
      HistoryPrefix (toState root.state) (toState installed.state) → Fits config.limits installed →
      Leaf hash state config root tickets prepared ev

/-! A program that leaves whatever comes behind a tape. -/

private theorem run_nothing {α : Type} : ∀ (program : EntropyDemand α), (program.run []).2 = []
  | .done _ => rfl
  | .next _ resume => run_nothing (resume .unavailable)

/-- It has read all of the tape + no more: it comes to the same whatever is behind it. -/
theorem run_whole {α : Type} : ∀ (program : EntropyDemand α) (tape : List Entropy),
    (∀ more, (program.run (tape ++ more)).2 = more) →
      ∃ result, ∀ more, program.run (tape ++ more) = (result, more)
  | .done result, [], _ => ⟨result, fun _ => rfl⟩
  | .done _, _ :: _, left => nomatch left []
  | .next _ resume, [], left => absurd ((run_nothing (resume .unavailable)).symm.trans
      (left [.unavailable])) (List.cons_ne_nil _ _).symm
  | .next _ resume, fact :: tape, left => run_whole (resume fact) tape left

section Leaves

open FvapiSpec.StoreModel FvapiProof.Store.N6Index FvapiProof.Store.K2Clean
  FvapiProof.Store.LiveSeal in
/-- A batch's data hold all that was staged. -/
theorem demandBatch_grows (implementation : OwnerPolicy) (policy : FvapiSpec.Store.OwnerPolicy)
    (bridge : OwnerBridge implementation policy) {ρ ε : Type} {root : SealedRoot}
    {staged : CandidateData} {hash : Hash} {now : Nat} {ids tape rest : List Entropy}
    {inputs : List ρ}
    {parse : Fvapi.Store.State → CandidateData → ρ → Except ε (Except DecisionError Command)}
    {founder : String} {batch : DemandBatch} (genExact : GenExact root.gens root.state)
    (rowExact : RowExact root.rows root.state) (valid : (toState root.state).Valid)
    (bound : RootsBound root.state root.data) (stagedGrows : DataGrows root.data staged)
    (hids : Facts.Valid ⟨now, ids⟩) (htape : Facts.Valid ⟨now, tape⟩)
    (ran : (decideBatchPreparedDemandWith (constructionValidIdx root.gens root.rows root.state)
      implementation hash root.state ⟨now, ids⟩ staged inputs parse
      (prepareRecordsIdx root.gens root.rows root.state founder hash)).run tape =
        (.ok batch, rest)) : DataGrows staged batch.data := by
  rw [FvapiProof.Store.N6Loop.decideBatchPreparedDemandWith_eq genExact rowExact] at ran
  have agree := FvapiProof.Store.ModelDemand.decideBatchPreparedDemand_run implementation hash
    root.state now ids tape staged inputs parse
      (prepareRecords historyHead? founder hash) hids htape
  rw [ran] at agree
  cases frozen : decideBatchPrepared implementation hash root.state now tape staged inputs parse
      (prepareRecords historyHead? founder hash) with
  | error e =>
    rw [frozen] at agree
    exact agree.elim
  | ok prepared =>
    rw [frozen] at agree
    obtain ⟨-, dataIs, -, -, -⟩ := agree
    rw [dataIs]
    exact (frozenBatch_premises implementation policy bridge valid
      (rootsBound_keeps bound stagedGrows) frozen).2.2.1

variable {hash : Hash} {state : Native.State} {config : DevConfig.Config} {root : SealedRoot}

/-- What the driver makes of a decided batch: its answers, its root. -/
theorem drain_leaf {prepared : DemandBatch} {tickets : List String} {ev : Evaluated}
    (rooted : state.root = some root) (clean : state.poisoned = false) (some' : tickets ≠ [])
    (ran : @Fvapi.Store.DevRuntime.evaluatedBatch Held (Held.world hash) state config root prepared
      "drain" tickets = .ok ev) :
    ∃ values, prepared.outcomes.mapM (Fvapi.Store.DevRuntime.renderOutcome hash prepared.data) =
        .ok values ∧
      let result := if prepared.state.counters.operation =
        root.state.counters.operation then .ok root
        else sealBatchRenewed state.founder hash config.limits root prepared.state prepared.data
          config.clock
      match result with
      | .error _ => ∃ queue, Answers state root tickets
          (Fvapi.Store.DevRuntime.stoppedOutcomes prepared.outcomes) queue ev.header ∧
          ev.target = saveState { state with poisoned := true, queue } ∧ ev.publication = none
      | .ok installed => ∃ queue released,
          Answers state installed tickets values queue ev.header ∧
          ev.target = saveState { state with
            root := some installed
            staged := if prepared.state.counters.operation = root.state.counters.operation then
              prepared.data else installed.data
            queue } ∧
          ev.publication = some ⟨config.filesystem, root, released, []⟩ := by
  letI := Held.world hash
  unfold Fvapi.Store.DevRuntime.evaluatedBatch at ran
  obtain ⟨values, rendered, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
  refine ⟨values, rendered, ?_⟩
  have nothing : tickets.isEmpty = false := by
    cases tickets with
    | nil => exact absurd rfl some'
    | cons => rfl
  dsimp only at ran ⊢
  have results : ∀ (xs : List Value) (a b : Value), arrayAt (field (DevRender.ok "batch" (.object
      [("results", .arr xs), ("snapshot", a), ("effects", b)])) "result") "results" = xs := by
    intro xs a b
    simp [DevRender.ok, field, arrayAt, member_object]
  generalize (if prepared.state.counters.operation = root.state.counters.operation then .ok root
    else sealBatchRenewed state.founder (ModelIO.World.hash Held) config.limits root prepared.state
      prepared.data config.clock : Except ReadError SealedRoot) = result at ran ⊢
  cases result with
  | error e =>
    obtain ⟨response, first, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
    cases first
    simp only [Fvapi.Store.DevRuntime.success, ResponseOf.header, rooted, nothing, results,
      ↓reduceIte] at ran
    split at ran
    · cases ran
    · next queue settled =>
      cases ran
      exact ⟨queue, ⟨settled, rfl⟩, by simp only [saveState, rooted], rfl⟩
  | ok installed =>
    obtain ⟨response, first, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
    cases first
    simp only [Fvapi.Store.DevRuntime.success, ResponseOf.header, clean, nothing, results,
      ↓reduceIte] at ran
    split at ran
    · cases ran
    · next queue settled =>
      cases ran
      exact ⟨queue, _, ⟨settled, rfl⟩, by simp only [saveState, clean], rfl⟩

/-- A drain's evaluation, over all that the kernel draws for it. -/
theorem evaluation_leaf (shape : HashShape hash) (rooted : state.root = some root)
    (clean : state.poisoned = false) (installed : Installed hash root) (backed : Backed root)
    (founder : state.founder = root.state.founder) (grows : DataGrows root.data state.staged)
    (hids : Facts.Valid ⟨config.clock, config.ids⟩) {commands : List Value} {tickets : List String}
    (some' : tickets ≠ []) {tape : List Entropy} {ev : Evaluated}
    (htape : Facts.Valid ⟨config.clock, tape⟩)
    (ran : ∀ more, (@Fvapi.Store.DevRuntime.batchEvaluation Held (Held.world hash) state config root
      commands "drain" tickets).run (tape ++ more) = (.ok ev, more)) :
    ∃ prepared, (∀ more, (decides hash state config root commands).run (tape ++ more) =
      (.ok prepared, more)) ∧ Leaf hash state config root tickets prepared ev := by
  letI := Held.world hash
  unfold Fvapi.Store.DevRuntime.batchEvaluation at ran
  simp only [founder, show @ModelIO.World.hash Held (Held.world hash) = hash from rfl] at ran
  rw [FvapiProof.Store.A3Driver.batchDemand_eq installed.toRootInv config.policy
    (allowPolicy config.allow) (configBridge config) hids] at ran
  rw [FvapiProof.Store.K7Demand.demandStep_idx installed.toRootInv grows hids config.policy
    (allowPolicy config.allow) (configBridge config)] at ran
  obtain ⟨result, all⟩ := run_whole _ tape fun more => by
    have here := ran more
    rw [run_map] at here
    exact congrArg Prod.snd here
  have made := ran []
  rw [run_map, all] at made
  obtain ⟨prepared, rfl, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok (congrArg Prod.fst made)
  have preparedRan := all []
  rw [List.append_nil] at preparedRan
  refine ⟨prepared, fun more => ?_, ?_⟩
  · unfold decides
    rw [← FvapiProof.Store.N6Loop.decideBatchPreparedDemandWith_eq installed.gens installed.rows]
    exact all more
  obtain ⟨-, -, keeps, logical, -, -⟩ := demandBatch_premises config.policy
    (allowPolicy config.allow) (configBridge config) installed.gens installed.rows installed.valid
    installed.roots grows hids htape preparedRan
  have more := demandBatch_grows config.policy (allowPolicy config.allow) (configBridge config)
    installed.gens installed.rows installed.valid installed.roots grows hids htape preparedRan
  have follows := FvapiProof.Store.CrashRecord.batch_follows config.policy
    (allowPolicy config.allow) (configBridge config) installed.gens installed.rows installed.valid
    installed.roots grows hids htape preparedRan
  obtain ⟨values, rendered, made⟩ := drain_leaf rooted clean some' ran
  by_cases noOps : prepared.state.counters.operation = root.state.counters.operation
  · simp only [noOps, ↓reduceIte] at made
    obtain ⟨queue, released, answers, target, publication⟩ := made
    exact .same rendered answers more noOps target publication
  · simp only [noOps, ↓reduceIte] at made
    rw [founder, FvapiProof.Store.RenewSeal.seal_shipped shape installed.toRootInv keeps] at made
    cases sealed : sealBatchPoints root.state.founder hash config.limits root prepared.state
        prepared.data config.clock with
    | error e =>
      rw [sealed] at made
      obtain ⟨queue, answers, target, publication⟩ := made
      exact .refused answers (by rw [founder]; exact target) publication
    | ok next =>
      rw [sealed] at made
      obtain ⟨queue, released, answers, target, publication⟩ := made
      obtain ⟨newInv, rootGrows, founderNew, fits, published⟩ := demand_installed config.policy
        (allowPolicy config.allow) (configBridge config) shape installed grows hids htape
        preparedRan sealed
      obtain ⟨inner, innerRan, stateIs, dataIs, -, -, -⟩ :=
        FvapiProof.Store.WriterRepresent.points_inner installed.toRootInv sealed
      have stateNew : next.state = prepared.state :=
        stateIs.trans (sealBatchChunks_root innerRan).1
      have changed : root.state.counters.operation ≠ next.state.counters.operation := by
        rw [stateNew]
        exact fun same => noOps same.symm
      have kept : DataGrows prepared.data next.data := by
        rw [dataIs]
        exact dataGrows_of_grown (sealBatchChunks_root innerRan).2.2
      exact .sealed rendered answers (dataGrows_trans more kept) kept stateNew
        (by rw [founder]; exact target) publication newInv
        (batch_backed shape installed newInv backed rootGrows.1 sealed) rootGrows founderNew changed
        (published.brings changed) (stateNew ▸ follows) fits

end Leaves

end FvapiProof.Store.CrashEvaluate
