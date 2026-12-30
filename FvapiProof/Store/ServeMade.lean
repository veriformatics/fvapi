import FvapiProof.Store.CrashDrains
import FvapiProof.Store.CrashRest
import FvapiProof.Store.ServeLoop
import FvapiSelf.StoreNative

/-! What a run of the engine has made of its commands (contract `docs/contracts/U4B-native.md` § 4,
O7): a drain that has decided, whatever comes of it afterwards, has decided what the reviewed run
does, on the ids that its first calls have brought (`FvapiSpec.StoreServe.Made`). -/
open private Fvapi.Store.DevRuntime.commandParser from FvapiRef.Store.DevRuntime

namespace FvapiProof.Store.ServeMade

open Fvapi.Json (Value)
open Fvapi.Store Fvapi.Store.DevRuntime
open FvapiSpec.StoreModel (toState toAddress toEntropy fromEntropy)
open FvapiSpec.Store.Formats
open FvapiProof.Store.G4Step (DataGrows RootsBound)
open FvapiProof.Store.WriterInstalled (Installed)
open FvapiProof.Store.CrashDrains (Hand Ready Cast)
open FvapiProof.Store.CrashEvaluate (decides)
open FvapiProof.Store.G4Model (TapeValid facts_valid)
open FvapiProof.Store.StartupCongruence (EntriesAdmitted replay_admitted)
open FvapiProof.Store.ServeLoop (told batch_settles records_built)

variable {hash : Hash} {settings : Engine.Settings} {h : Hand} {taken : List PendingTicket}
  {heard : List (FvapiSpec.StoreNative.Call × FvapiSpec.StoreNative.Reply)}
  {prepared : DemandBatch} {session : Session.SessionOf Held}

/-! What a root in hand says of its state. -/

theorem committed {root : SealedRoot} (inv : Installed hash root) :
    FvapiSpec.Store.CommittedState (toState root.state) ∧
      FvapiSpec.Store.ReplayAuthority (toState root.state) := by
  have valid : FvapiSpec.Store.Limits.Valid ⟨1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1⟩ := by
    refine ⟨fun n inside => ?_, Nat.le_refl _, Nat.le_refl _⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at inside
    subst inside
    decide
  obtain ⟨-, committed, replayed, -⟩ := inv.represents_ceilings valid
  exact ⟨committed, replayed⟩

theorem groups_length : ∀ xs : List Nat,
    (FvapiSpec.Store.generationGroups xs).length ≤ xs.length
  | [] => Nat.le_refl _
  | n :: xs => by
    have shorter := groups_length xs
    show (if (FvapiSpec.Store.generationGroups xs).head? = some n then
      FvapiSpec.Store.generationGroups xs else n :: FvapiSpec.Store.generationGroups xs).length ≤ _
    split
    · exact Nat.le_succ_of_le shorter
    · exact Nat.succ_le_succ shorter

/-- A store has no more generations than operations. -/
theorem generation_room {root : SealedRoot} (inv : Installed hash root) :
    root.state.generation ≤ root.state.counters.operation := by
  obtain ⟨⟨valid, groups⟩, -⟩ := committed inv
  have counted : (toState root.state).counters.operation = (toState root.state).authority.length :=
    valid.2.2.1.2.2.2.2.2.1
  have lengths := congrArg List.length groups
  rw [List.length_range'] at lengths
  have fewer := groups_length ((toState root.state).authority.map FvapiSpec.Store.Event.generation)
  rw [List.length_map, lengths, ← counted] at fewer
  exact fewer

/-- The engine's policy is the reviewed one. -/
theorem policy_bridge {config : DevConfig.Config} (allow : config.allow = true) :
    FvapiSpec.StoreModel.OwnerBridge config.policy FvapiSpec.Store.structuralPolicy :=
  ⟨fun _ _ => iff_of_true allow trivial, fun _ _ => iff_of_true allow trivial,
    fun _ _ _ => iff_of_true allow trivial, fun _ _ => iff_of_true allow trivial,
    fun _ _ _ => iff_of_true allow trivial, fun _ _ => iff_of_true allow trivial,
    fun _ _ => iff_of_true allow trivial⟩

theorem back_and_forth (tape : List FvapiSpec.Store.Entropy) :
    (tape.map fromEntropy).map toEntropy = tape := by
  rw [List.map_map]
  exact (List.map_congr_left fun event _ => FvapiSpec.StoreModel.entropySpecRoundTrip event).trans
    (List.map_id _)

theorem entropy_back {tape : List FvapiSpec.Store.Entropy}
    (valid : FvapiSpec.Store.EntropyValid tape) : TapeValid (tape.map fromEntropy) := by
  intro event inside
  obtain ⟨source, among, rfl⟩ := List.mem_map.mp inside
  have own := valid.2 source among
  cases source with
  | candidate id => exact own
  | unavailable => trivial

theorem facts_given {now : Nat} {tape : List Entropy} (clock : now ≤ FvapiSpec.Store.maxNumber)
    (valid : TapeValid tape) : (FvapiSpec.StoreModel.toFacts ⟨now, tape⟩).Valid := by
  refine ⟨clock, fun event inside => ?_⟩
  obtain ⟨source, among, rfl⟩ := List.mem_map.mp inside
  have own := valid source among
  cases source with
  | candidate id => exact own
  | unavailable => trivial

/-- Addresses that a state's records have stay as they are. -/
theorem address_kept {state : Fvapi.Store.State} {data later : CandidateData}
    (valid : (toState state).Valid)
    (bound : RootsBound state data) (grows : DataGrows data later) :
    ∀ logical ∈ FvapiSpec.Store.logicalRefs (toState state),
      toAddress later.address logical = toAddress data.address logical := fun logical inside =>
  (FvapiProof.Store.WriterLoop.roots_agree bound grows.2 logical
    (valid.2.2.1.2.2.1.subset inside)).symm

/-- What a drain has decided = what the engine's batch over its first calls' ids comes to. -/
theorem cast_batch (ready : Ready hash settings h) (cast : Cast hash h taken heard prepared) :
    ∃ tape, FvapiSpec.StoreServe.Drew 0 [] (FvapiSpec.StoreServe.draws heard.reverse) tape ∧
      ∀ more, FvapiSpec.Store.EntropyValid more → ∃ (given : List Entropy) (batch : PreparedBatch),
        given.map toEntropy = tape ++ more ∧
        (FvapiSpec.StoreModel.toFacts ⟨h.config.clock, given⟩).Valid ∧
        decideBatchPrepared h.config.policy hash h.root.state h.config.clock given h.state.staged
          (taken.map PendingTicket.command) (Fvapi.Store.DevRuntime.commandParser hash)
          (prepareRecords historyHead? h.root.state.founder hash) = .ok batch ∧
        batch.state = prepared.state ∧ batch.data = prepared.data ∧
        batch.outcomes = prepared.outcomes ∧ batch.remaining.map toEntropy = more := by
  obtain ⟨tape, valid, drew, runs⟩ := cast.drawn
  refine ⟨tape.map toEntropy, drew, fun more good => ?_⟩
  have whole : TapeValid (tape ++ more.map fromEntropy) := fun event inside =>
    (List.mem_append.mp inside).elim (valid event) (entropy_back good event)
  have facts : Facts.Valid ⟨h.config.clock, tape ++ more.map fromEntropy⟩ :=
    facts_valid ready.clock whole
  have agrees := FvapiProof.Store.ModelDemand.decideBatchPreparedDemand_run h.config.policy hash
    h.root.state h.config.clock h.config.ids (tape ++ more.map fromEntropy) h.state.staged
    (taken.map PendingTicket.command) (Fvapi.Store.DevRuntime.commandParser hash)
    (prepareRecords historyHead? h.root.state.founder hash)
    (facts_valid ready.clock (by rw [ready.own.ids]; exact FvapiProof.Store.G4Model.tapeValid_nil))
    facts
  have ran := runs (more.map fromEntropy)
  unfold decides at ran
  rw [ran] at agrees
  generalize decided : decideBatchPrepared h.config.policy hash h.root.state h.config.clock
    (tape ++ more.map fromEntropy) h.state.staged (taken.map PendingTicket.command)
    (Fvapi.Store.DevRuntime.commandParser hash)
    (prepareRecords historyHead? h.root.state.founder hash) = result at agrees
  cases result with
  | error => exact agrees.elim
  | ok batch =>
    obtain ⟨state, data, outcomes, -, rest⟩ := agrees
    exact ⟨_, batch, by rw [List.map_append, back_and_forth],
      facts_given ready.clock whole, decided, state.symm, data.symm,
      outcomes.symm, by rw [← rest, back_and_forth]⟩

theorem none_more : FvapiSpec.Store.EntropyValid [] :=
  ⟨Nat.zero_le _, fun _ inside => by cases inside⟩

/-- Its records: all that was staged, + every fact of its state has its own. -/
theorem cast_grows (ready : Ready hash settings h) (cast : Cast hash h taken heard prepared) :
    (toState prepared.state).Valid ∧ DataGrows h.state.staged prepared.data ∧
      RootsBound prepared.state prepared.data := by
  obtain ⟨_, -, batches⟩ := cast_batch ready cast
  obtain ⟨given, batch, -, -, ran, state, data, -, -⟩ := batches [] none_more
  obtain ⟨-, valid, grows, -, bound⟩ := FvapiProof.Store.G4Step.frozenBatch_premises _ _
    (policy_bridge ready.allow) (committed ready.installed).1.1
    (FvapiProof.Store.G4Step.rootsBound_keeps ready.installed.roots ready.staged) ran
  exact ⟨state ▸ valid, data ▸ grows, state ▸ data ▸ bound⟩

/-- What a drain has decided, by the reviewed text. -/
theorem cast_settles (ready : Ready hash settings h) (cast : Cast hash h taken heard prepared) :
    ∃ tape, FvapiSpec.StoreServe.Drew 0 [] (FvapiSpec.StoreServe.draws heard.reverse) tape ∧
      ∀ more, FvapiSpec.Store.EntropyValid more →
        FvapiSpec.StoreServe.Settles (Convert.hash hash) h.config.clock
          (toAddress prepared.data.address) more (toState h.root.state)
          (FvapiProof.Store.ServeRead.observed h.state.staged.observe)
          (taken.map PendingTicket.command) (tape ++ more) (toState prepared.state)
          (prepared.outcomes.map told) := by
  obtain ⟨tape, drew, batches⟩ := cast_batch ready cast
  refine ⟨tape, drew, fun more good => ?_⟩
  obtain ⟨given, batch, is, facts, ran, state, data, outcomes, rest⟩ := batches more good
  obtain ⟨⟨valid, -⟩, replayed⟩ := committed ready.installed
  have settles := batch_settles (policy_bridge ready.allow)
    (records_built historyHead? h.root.state.founder hash) valid (replay_admitted replayed)
    (FvapiProof.Store.G4Step.rootsBound_keeps ready.installed.roots ready.staged) facts
    (generation_room ready.installed) ran
  rwa [state, data, outcomes, rest, is] at settles

/-- The same of the session that began it. -/
theorem cast_made (ready : Ready hash settings h) (is : h.state = session.state)
    (cast : Cast hash h taken heard prepared) :
    FvapiSpec.StoreServe.Made hash session heard (taken.map PendingTicket.command)
      (toAddress prepared.data.address) (toState prepared.state) (prepared.outcomes.map told) := by
  obtain ⟨tape, drew, settles⟩ := cast_settles ready cast
  refine ⟨h.root, tape, is ▸ ready.rooted, drew, ?_, ?_⟩
  · exact address_kept (committed ready.installed).1.1 ready.installed.roots
      (FvapiProof.Store.G4Step.dataGrows_trans ready.staged (cast_grows ready cast).2.1)
  · have now : FvapiSpec.StoreServe.timeOf session = h.config.clock := by
      unfold FvapiSpec.StoreServe.timeOf
      rw [← is, ready.configured]
      rfl
    have at' : FvapiSpec.StoreServe.atHand session =
        FvapiProof.Store.ServeRead.observed h.state.staged.observe := by
      unfold FvapiSpec.StoreServe.atHand
      rw [← is]
      rfl
    rw [now, at']
    exact settles

/-- Where the operation counter stands still, so does the state. -/
theorem still (ready : Ready hash settings h) (cast : Cast hash h taken heard prepared)
    (same : prepared.state.counters.operation = h.root.state.counters.operation) :
    toState prepared.state = toState h.root.state := by
  obtain ⟨tape, -, settles⟩ := cast_settles ready cast
  have settled := settles [] none_more
  generalize final : toState prepared.state = state at settled
  cases settled with
  | same => rfl
  | commits _ later =>
    have counted := congrArg (fun state => state.counters.operation) final
    refine absurd later (Nat.not_lt.mpr (Nat.le_of_eq ?_))
    exact counted.symm.trans same

end FvapiProof.Store.ServeMade
