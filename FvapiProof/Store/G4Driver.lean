import FvapiProof.Store.G4Step
import FvapiProof.Store.RenewSeal
import FvapiProof.Store.WriterInstalled
import FvapiProof.Store.K7Chain
import FvapiProof.Store.A3Driver
import Fvapi.Store.DevRuntime

open private Fvapi.Store.DevRuntime.batch Fvapi.Store.DevRuntime.runBatch
  Fvapi.Store.DevRuntime.success Fvapi.Store.DevRuntime.failure Fvapi.Store.DevRuntime.invalid
  Fvapi.Store.DevRuntime.checked Fvapi.Store.DevRuntime.renderOutcome
  Fvapi.Store.DevRuntime.batchSchema Fvapi.Store.DevRuntime.initSchema
  Fvapi.Store.DevRuntime.operationSchema Fvapi.Store.DevRuntime.noBlobs
  Fvapi.Store.DevRuntime.configure Fvapi.Store.DevRuntime.clock Fvapi.Store.DevRuntime.initStore
  Fvapi.Store.DevRuntime.stage Fvapi.Store.DevRuntime.apply Fvapi.Store.DevRuntime.applyWith
  Fvapi.Store.DevRuntime.readOperation Fvapi.Store.DevRuntime.pageOperation
  Fvapi.Store.DevRuntime.observe Fvapi.Store.DevRuntime.observeWith
  Fvapi.Store.DevRuntime.observeInline Fvapi.Store.DevRuntime.importFixture
  Fvapi.Store.DevRuntime.lazyPage Fvapi.Store.DevRuntime.diagnosticRelease
  Fvapi.Store.DevRuntime.enqueue Fvapi.Store.DevRuntime.ticketOperation
  Fvapi.Store.DevRuntime.drain Fvapi.Store.DevRuntime.settleDrain
  Fvapi.Store.DevRuntime.pureDrainPrefix Fvapi.Store.DevRuntime.closeQueue
  Fvapi.Store.DevRuntime.closeStore Fvapi.Store.DevRuntime.dispatchOperation
  from Fvapi.Store.DevRuntime
open private Fvapi.Store.DevRuntime.commandParser from FvapiRef.Store.DevRuntime

/-! Store walks G4 (driver transport), layer 2: every root the driver installs satisfies the
writer invariant (`RootInv`) + represents its state (`Installed`, U4B O1), its founder = the
driver's, and the staged data grows from the root's data (`DriverInv`), so every seal call meets
`sealBatchChunks`' premises. Pure backend: every
`dispatch` step from the empty state keeps `PureInv` (`DriverInv`, no model machine, no paused
model operation); the development driver's owner policy has a bridge. Every claim here is over the
materializing `dispatch` reach relation (`Reached`); the streamed session loop (`DevRuntime.serve` →
`dispatchStreamed`) reaches its states alone (`N26Transfers.session_reached`, under S + E-A28; the
roots: `N26Transfers.session_root`). -/
namespace FvapiProof.Store.G4Driver

open Fvapi.Store FvapiProof.Store.G4Step FvapiProof.Store.K2Clean FvapiProof.Store.LiveSeal
open FvapiProof.Store.WriterInstalled (Installed batch_installed genesis_installed)

/-- The hash of the world this file speaks about. -/
local notation "hash" => ModelIO.World.hash ModelTables.Tables

section Policy

/-- The development driver's constant owner policy, reviewed form. -/
def allowPolicy (allow : Bool) : FvapiSpec.Store.OwnerPolicy where
  lookup _ _ := allow = true
  check _ _ := allow = true
  workflow _ _ _ := allow = true
  admission _ _ := allow = true
  issuance _ _ _ := allow = true
  semanticFailure _ _ := allow = true
  provision _ _ := allow = true

theorem configBridge (config : DevConfig.Config) :
    FvapiSpec.StoreModel.OwnerBridge config.policy (allowPolicy config.allow) :=
  ⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ _ => Iff.rfl, fun _ _ => Iff.rfl,
    fun _ _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩

end Policy

section Inv

/-- The driver invariant over an installed root: `Installed`, its founder = the driver's, the
staged data growing from its data. -/
def DriverInv (st : DevRuntime.State) : Prop :=
  ∀ root, st.root = some root →
    Installed hash root ∧ st.founder = root.state.founder ∧ DataGrows root.data st.staged

theorem driverInv_congr {st st' : DevRuntime.State} (inv : DriverInv st) (root : st'.root = st.root)
    (founder : st'.founder = st.founder) (staged : st'.staged = st.staged) : DriverInv st' := by
  intro r found
  rw [root] at found
  obtain ⟨rootInv, founderIs, grows⟩ := inv r found
  exact ⟨rootInv, founder.trans founderIs, staged ▸ grows⟩

theorem driverInv_grow {st st' : DevRuntime.State} {staged : CandidateData} (inv : DriverInv st)
    (grows : DataGrows st.staged staged) (root : st'.root = st.root)
    (founder : st'.founder = st.founder) (stagedIs : st'.staged = staged) : DriverInv st' := by
  intro r found
  rw [root] at found
  obtain ⟨rootInv, founderIs, rootGrows⟩ := inv r found
  rw [stagedIs]
  exact ⟨rootInv, founder.trans founderIs, dataGrows_trans rootGrows grows⟩

/-- The pure backend's invariant: `DriverInv`, no model machine, no paused model operation. -/
structure PureInv (st : DevRuntime.State) : Prop where
  driver : DriverInv st
  model : st.model = none
  pending : st.pending = none

theorem pureInv_congr {st st' : DevRuntime.State} (inv : PureInv st) (root : st'.root = st.root)
    (founder : st'.founder = st.founder) (staged : st'.staged = st.staged)
    (model : st'.model = st.model) (pending : st'.pending = st.pending) : PureInv st' :=
  ⟨driverInv_congr inv.driver root founder staged, model.trans inv.model,
    pending.trans inv.pending⟩

theorem empty_inv : PureInv ({} : DevRuntime.State) :=
  ⟨(by intro _ found; cases found), rfl, rfl⟩

end Inv

theorem bind_ok_iff {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  constructor
  · intro ran
    exact FvapiProof.Store.TierB.bind_eq_ok ran
  · rintro ⟨a, rfl, k⟩
    exact k

set_option hygiene false in
/-- Splits `ran : <driver do-block> = .ok r` into its exits: `pure v >>= f` → `f v`, `if` +
`match` cases, binds destructured (their equations kept, inaccessible). The bind step is a
`rw` (instance transparency): elaborating `bind_eq_ok ran` unifies `?x >>= ?f` with a call whose
body is a bind, so a callee (`closeStore`, `stage`, …) would be unfolded instead of left to its
own lemma. -/
scoped macro "exits" : tactic => `(tactic| (
  try dsimp only at ran
  repeat' (first
    | (simp only [pure_bind] at ran; try dsimp only at ran)
    | (split at ran <;> try dsimp only at ran)
    | (rw [FvapiProof.Store.G4Driver.bind_ok_iff] at ran
       obtain ⟨_, _, ran⟩ := ran
       try dsimp only at ran))))

set_option hygiene false in
/-- Closes one exit: a throw, or a reply whose state keeps the root, founder + staged data of
`base`'s state, its model none and nothing paused. No `cases ran`: on a callee leaf
(`dispatchOperation … = .ok r`) it whnf-unfolds the callee past the heartbeat limit. -/
local macro "leaf_close " base:term : tactic => `(tactic| (
  first
    | (simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at ran; done)
    | (simp only [pure, Except.pure, Except.ok.injEq] at ran
       subst ran
       first
         | exact $base
         | exact ⟨driverInv_congr ($base).driver rfl rfl rfl,
             by first | rfl | exact ($base).model | (rw [($base).model]; rfl),
             by first | rfl | exact ($base).pending⟩)))

section Batch

/-- G4: the pure writer of `batch` + every pure drain keeps the pure invariant. A sealed batch
installs a root satisfying `RootInv` (`batch_seal_inv`) with its own data staged; a batch with no
operation keeps the root and stages its prepared data (growing from the root's); a seal failure
poisons the driver and keeps root + staged. -/
theorem runBatch_inv (shape : FvapiSpec.Store.Formats.HashShape hash) {st : DevRuntime.State}
    {config : DevConfig.Config} {root : SealedRoot} {header : Fvapi.Json.Value}
    {commands : List Fvapi.Json.Value} {r : DevRuntime.Response} (inv : PureInv st)
    (rootIs : st.root = some root)
    (ran : Fvapi.Store.DevRuntime.runBatch st config root header commands = .ok (some r)) :
    PureInv r.state := by
  obtain ⟨rootInv, founderIs, grows⟩ := inv.driver root rootIs
  unfold Fvapi.Store.DevRuntime.runBatch at ran
  obtain ⟨prepared, preparedRan, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
  try dsimp only at ran
  split at ran
  · simp only [pure, Except.pure, Except.ok.injEq, reduceCtorEq] at ran
  · obtain ⟨outcomes, -, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
    try dsimp only at ran
    rw [founderIs] at preparedRan
    rw [FvapiProof.Store.A3Driver.batch_eq rootInv.toRootInv config.policy
      (allowPolicy config.allow) (configBridge config)] at preparedRan
    rw [FvapiProof.Store.K7Chain.decideBatchPreparedWith_step rootInv.gens rootInv.rows
      config.policy (allowPolicy config.allow) (configBridge config) _ _ _ _ _ _ _
      rootInv.valid (rootsBound_keeps rootInv.roots grows)
      (by rw [delivery_keeps rootInv.valid rootInv.roots grows.2]; exact rootInv.delivery)]
      at preparedRan
    obtain ⟨-, -, keeps, logical, -, -⟩ := driverBatch_premises config.policy
      (allowPolicy config.allow) (configBridge config) rootInv.gens rootInv.rows
      rootInv.valid rootInv.roots grows preparedRan
    by_cases noOps : prepared.state.counters.operation = root.state.counters.operation
    · simp only [noOps, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at ran
      subst ran
      refine ⟨?_, inv.model, inv.pending⟩
      intro r' found
      have e := Option.some.inj found
      subst e
      exact ⟨rootInv, founderIs, ⟨keeps, logical⟩⟩
    · simp only [noOps, ↓reduceIte] at ran
      rw [founderIs, RenewSeal.seal_shipped shape rootInv.toRootInv keeps, ← founderIs] at ran
      cases sealed : sealBatchPoints st.founder hash config.limits root prepared.state
          prepared.data config.clock with
      | error e =>
        simp only [sealed, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at ran
        subst ran
        exact pureInv_congr inv rfl rfl rfl rfl rfl
      | ok installed =>
        simp only [sealed, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at ran
        subst ran
        refine ⟨?_, inv.model, inv.pending⟩
        intro r' found
        have e := Option.some.inj found
        subst e
        rw [founderIs] at sealed
        obtain ⟨newInv, -, founderNew, -⟩ := batch_installed config.policy
          (allowPolicy config.allow) (configBridge config) shape rootInv grows
          preparedRan sealed
        refine ⟨newInv, founderIs.trans founderNew.symm, ?_⟩
        first
          | exact dataGrows_refl _
          | (simp only [noOps, ↓reduceIte]; exact dataGrows_refl _)

/-- G4 pure `batch`: every refusal keeps the state, the rest = `runBatch_inv`. -/
theorem batch_inv (shape : FvapiSpec.Store.Formats.HashShape hash) {st : DevRuntime.State}
    {config : DevConfig.Config} {root : SealedRoot} {header : Fvapi.Json.Value}
    {r : DevRuntime.Response} (inv : PureInv st) (rootIs : st.root = some root)
    (ran : Fvapi.Store.DevRuntime.batch st config root header = .ok r) : PureInv r.state := by
  unfold Fvapi.Store.DevRuntime.batch at ran
  exits
  all_goals first
    | leaf_close inv
    | (simp only [pure, Except.pure, Except.ok.injEq] at ran
       subst ran
       exact runBatch_inv shape inv rootIs ‹_›)

end Batch

section Frame

/-- Operations that keep root, founder, staged data, model + pause (queue, pins, cursors,
config, transfers alone). -/
theorem configure_inv {backend : DevRuntime.Backend} {st : DevRuntime.State}
    {header : Fvapi.Json.Value} {r : DevRuntime.Response} (inv : PureInv st)
    (ran : Fvapi.Store.DevRuntime.configure backend st header = .ok r) : PureInv r.state := by
  unfold Fvapi.Store.DevRuntime.configure at ran
  exits
  all_goals leaf_close inv

theorem clock_inv {st : DevRuntime.State} {config : DevConfig.Config} {header : Fvapi.Json.Value}
    {r : DevRuntime.Response} (inv : PureInv st)
    (ran : Fvapi.Store.DevRuntime.clock st config header = .ok r) : PureInv r.state := by
  unfold Fvapi.Store.DevRuntime.clock at ran
  exits
  all_goals leaf_close inv

theorem apply_inv {st : DevRuntime.State} {config : DevConfig.Config} {root : SealedRoot}
    {header : Fvapi.Json.Value} {r : DevRuntime.Response} (inv : PureInv st)
    (ran : Fvapi.Store.DevRuntime.apply st config root header = .ok r) : PureInv r.state := by
  unfold Fvapi.Store.DevRuntime.apply Fvapi.Store.DevRuntime.applyWith at ran
  exits
  all_goals leaf_close inv

/-- SW-K7 (reviewer-33 G9): the frozen decision the pure `apply` wrapper's call reduces to
(`A3Driver.apply_eq_a3`: `DevRuntime.apply`'s `decidePreparedFastBy` over an exact root = this
`decidePreparedFastWith`) with the shipped checker = with the indexed checker on every driver
state holding `PureInv` with an installed root. -/
theorem apply_decision_idx {st : DevRuntime.State} {config : DevConfig.Config} {root : SealedRoot}
    (inv : PureInv st) (rootIs : st.root = some root) (command : Command) :
    decidePreparedFastWith (constructionValidStep root.gens root.rows root.state) config.policy
        hash root.state command ⟨config.clock, config.ids⟩ st.staged
        (prepareRecordsIdx root.gens root.rows root.state st.founder hash root.state) =
      decidePreparedFastWith (constructionValidIdx root.gens root.rows root.state) config.policy
        hash root.state command ⟨config.clock, config.ids⟩ st.staged
        (prepareRecordsIdx root.gens root.rows root.state st.founder hash root.state) := by
  obtain ⟨rootInv, -, grows⟩ := inv.driver root rootIs
  exact FvapiProof.Store.K7Chain.applyStep_idx rootInv.toRootInv grows config.policy
    (allowPolicy config.allow) (configBridge config)

/-- SW-K7 (reviewer-33 G9 r2): the actual pure `apply` = the same wrapper over the indexed checker,
on every driver state holding `PureInv` with an installed root. -/
theorem apply_idx {st : DevRuntime.State} {config : DevConfig.Config} {root : SealedRoot}
    {header : Fvapi.Json.Value} (inv : PureInv st) (rootIs : st.root = some root) :
    Fvapi.Store.DevRuntime.apply st config root header =
      Fvapi.Store.DevRuntime.applyWith (fun _ => constructionValidIdx root.gens root.rows
        root.state) st config root header := by
  obtain ⟨rootInv, -, -⟩ := inv.driver root rootIs
  unfold Fvapi.Store.DevRuntime.apply Fvapi.Store.DevRuntime.applyWith
  simp only [FvapiProof.Store.A3Driver.apply_eq_a3 rootInv.toRootInv config.policy
      (allowPolicy config.allow) (configBridge config),
    FvapiProof.Store.A3Driver.apply_eq_const rootInv.toRootInv, apply_decision_idx inv rootIs]

theorem enqueue_inv {st : DevRuntime.State} {config : DevConfig.Config} {root : SealedRoot}
    {header : Fvapi.Json.Value} {r : DevRuntime.Response} (inv : PureInv st)
    (ran : Fvapi.Store.DevRuntime.enqueue st config root header = .ok r) : PureInv r.state := by
  unfold Fvapi.Store.DevRuntime.enqueue at ran
  exits
  all_goals leaf_close inv

theorem ticketOperation_inv {st : DevRuntime.State} {operation : String}
    {header : Fvapi.Json.Value} {r : DevRuntime.Response} (inv : PureInv st)
    (ran : Fvapi.Store.DevRuntime.ticketOperation st operation header = .ok r) :
    PureInv r.state := by
  unfold Fvapi.Store.DevRuntime.ticketOperation at ran
  exits
  all_goals leaf_close inv

/-- SW-N26b w1: a lazy page changes the held transfer alone. -/
theorem lazyPage_inv {st : DevRuntime.State} {transfer : DevTransfer.Transfer}
    {source : DevTransfer.ObsSource} {index : Nat} {sect : DevTransfer.Section} {position : Nat}
    {r : DevRuntime.Response} (inv : PureInv st)
    (ran : Fvapi.Store.DevRuntime.lazyPage st transfer source index sect position = .ok r) :
    PureInv r.state := by
  unfold Fvapi.Store.DevRuntime.lazyPage at ran
  exits
  all_goals leaf_close inv

theorem diagnosticPage_inv {st : DevRuntime.State} {transfer : DevTransfer.Transfer}
    {header : Fvapi.Json.Value} {r : DevRuntime.Response} (inv : PureInv st)
    (ran : Fvapi.Store.DevRuntime.diagnosticPage st transfer header = .ok r) :
    PureInv r.state := by
  unfold Fvapi.Store.DevRuntime.diagnosticPage at ran
  exits
  all_goals first
    | leaf_close inv
    | exact lazyPage_inv inv ran
    | (simp only [pure, Except.pure, Except.ok.injEq] at ran
       subst ran
       exact lazyPage_inv inv ‹_›)

theorem diagnosticRelease_inv {st : DevRuntime.State} {transfer : DevTransfer.Transfer}
    {header : Fvapi.Json.Value} {r : DevRuntime.Response} (inv : PureInv st)
    (ran : Fvapi.Store.DevRuntime.diagnosticRelease st transfer header = .ok r) :
    PureInv r.state := by
  unfold Fvapi.Store.DevRuntime.diagnosticRelease at ran
  exits
  all_goals leaf_close inv

theorem importFixture_inv {st : DevRuntime.State} {config : DevConfig.Config}
    {frame : DevProtocol.Frame} {r : DevRuntime.Response} (inv : PureInv st)
    (ran : Fvapi.Store.DevRuntime.importFixture .pure st config frame = .ok r) :
    PureInv r.state := by
  unfold Fvapi.Store.DevRuntime.importFixture at ran
  exits
  all_goals leaf_close inv

/-- A page on the pure backend (no model machine ⇒ its program runs over the tape). -/
theorem pageOperation_inv {st : DevRuntime.State} {config : DevConfig.Config} {operation : String}
    {header : Fvapi.Json.Value} {continuing : Bool} {limit budget : Nat}
    {r : DevRuntime.Response} (inv : PureInv st)
    (ran : Fvapi.Store.DevRuntime.pageOperation st config operation header continuing limit budget =
      .ok r) : PureInv r.state := by
  unfold Fvapi.Store.DevRuntime.pageOperation at ran
  simp only [inv.model, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at ran
  exits
  all_goals leaf_close inv

set_option backward.split false in
/-- Reads on the pure backend. The old `split` semantics re-simplify every `if` of this large
hypothesis; the new ones touch the split `if` alone. -/
theorem readOperation_inv {st : DevRuntime.State} {config : DevConfig.Config} {root : SealedRoot}
    {operation : String} {header : Fvapi.Json.Value} {r : DevRuntime.Response} (inv : PureInv st)
    (ran : Fvapi.Store.DevRuntime.readOperation st config root operation header = .ok r) :
    PureInv r.state := by
  unfold Fvapi.Store.DevRuntime.readOperation at ran
  exits
  all_goals first
    | leaf_close inv
    | exact pageOperation_inv inv ran

theorem startObservation_inv {st : DevRuntime.State} {request : Fvapi.Json.Value}
    {machine : Option ModelIO.Machine} {acknowledgments : Hist Acknowledgment}
    {accepted : List String} {byteLimit : Nat} {stopId : Option Nat}
    {wrap : Fvapi.Json.Value → Fvapi.Json.Value} {s' : DevRuntime.State}
    {start : Fvapi.Json.Value} (inv : PureInv st)
    (ran : DevRuntime.startObservation st request machine acknowledgments accepted byteLimit
      stopId wrap = .ok (s', start)) : PureInv s' := by
  unfold DevRuntime.startObservation at ran
  exits
  all_goals first
    | (simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at ran; done)
    | (simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ran
       obtain ⟨rfl, -⟩ := ran
       exact pureInv_congr inv rfl rfl rfl rfl rfl)

/-- The shipped observe succeeds only through its seam (N26-H's held check adds refusals alone). -/
theorem observe_seam {backend : DevRuntime.Backend} {st : DevRuntime.State}
    {config : DevConfig.Config} {header : Fvapi.Json.Value} {r : DevRuntime.Response}
    (ran : Fvapi.Store.DevRuntime.observe backend st config header = .ok r) :
    Fvapi.Store.DevRuntime.observeWith Fvapi.Store.DevRuntime.observeInline backend st config
      header = .ok r := by
  unfold Fvapi.Store.DevRuntime.observe at ran
  obtain ⟨b, -, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
  dsimp only at ran
  split at ran
  · split at ran
    · split at ran
      · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ran
      · exact ran
    · exact ran
  · exact ran

theorem observe_inv {st : DevRuntime.State} {config : DevConfig.Config}
    {header : Fvapi.Json.Value} {r : DevRuntime.Response} (inv : PureInv st)
    (ran : Fvapi.Store.DevRuntime.observe .pure st config header = .ok r) : PureInv r.state := by
  have ran := observe_seam ran
  unfold Fvapi.Store.DevRuntime.observeWith at ran
  obtain ⟨ok, -, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
  try dsimp only at ran
  split at ran
  · leaf_close inv
  · split at ran
    · leaf_close inv
    · obtain ⟨⟨s', start⟩, started, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
      try dsimp only at ran
      simp only [pure, Except.pure, Except.ok.injEq] at ran
      subst ran
      exact startObservation_inv inv started

theorem exportResponse_inv {st : DevRuntime.State} {header : Fvapi.Json.Value}
    {nodes : List FixtureNode} {acknowledgments : Hist Acknowledgment}
    {snapshot : Fvapi.Json.Value} {stopId : Option Nat} {r : DevRuntime.Response}
    (inv : PureInv st)
    (ran : DevRuntime.ModelOps.exportResponse st header nodes acknowledgments snapshot stopId =
      .ok r) : PureInv r.state := by
  unfold DevRuntime.ModelOps.exportResponse at ran
  exits
  all_goals leaf_close inv

/-- Export on the pure backend (no model machine ⇒ no modeled acquisition). -/
theorem exportFixture_inv {st : DevRuntime.State} {root : SealedRoot}
    {image : ModelIO.Machine → List FixtureNode → List FixtureNode}
    {header : Fvapi.Json.Value} {r : DevRuntime.Response} (inv : PureInv st)
    (ran : Fvapi.Store.DevRuntime.exportFixture image st root header = .ok r) :
    PureInv r.state := by
  unfold Fvapi.Store.DevRuntime.exportFixture at ran
  simp only [inv.model] at ran
  exits
  all_goals first
    | leaf_close inv
    | exact exportResponse_inv inv ran

end Frame

section Grow

/-- `stage` grows the staged data (`putBlob` | `putRecord`), so it keeps growing from the root's. -/
theorem stage_inv {st : DevRuntime.State} {header : Fvapi.Json.Value}
    {attachments : List DevProtocol.Attachment} {r : DevRuntime.Response} (inv : PureInv st)
    (ran : Fvapi.Store.DevRuntime.stage st header attachments = .ok r) : PureInv r.state := by
  unfold Fvapi.Store.DevRuntime.stage at ran
  exits
  all_goals first
    | leaf_close inv
    | (simp only [pure, Except.pure, Except.ok.injEq] at ran
       subst ran
       first
         | exact ⟨driverInv_grow inv.driver (putBlob_grows ‹_›) rfl rfl rfl, inv.model,
             inv.pending⟩
         | exact ⟨driverInv_grow inv.driver (putRecord_grows ‹_›) rfl rfl rfl, inv.model,
             inv.pending⟩)

theorem required_member {fields : List Field} {v : Fvapi.Json.Value} {name : String}
    {schema : Schema} (shape : Denotes (.record fields) v)
    (included : (name, true, schema) ∈ fields) :
    ∃ c, member v name = some c ∧ Denotes schema c := by
  cases v with
  | null | bool _ | int _ | str _ | arr _ => cases shape
  | obj ms =>
    have listed := shape.2.2
    clear shape
    induction fields with
    | nil => cases included
    | cons head rest ih =>
      simp only [FieldsDenote] at listed
      rcases List.mem_cons.mp included with same | later
      · subst same
        have first := listed.1
        cases found : member (Fvapi.Json.Value.obj ms) name with
        | none => simp only [found, Bool.true_eq_false] at first
        | some c => exact ⟨c, rfl, by simpa only [found] using first⟩
      · exact ih later listed.2

/-- `init`'s accepted header carries a 32-hex store id + a token founder (E-A28 genesis). -/
theorem init_valid {header : Fvapi.Json.Value}
    (okIs : Fvapi.Store.DevRuntime.checked Fvapi.Store.DevRuntime.initSchema header = .ok true) :
    FvapiSpec.Store.Hex 32 (textAt header "store_id") ∧
      FvapiSpec.Store.ScalarDenotes .token (.str (textAt header "founder")) := by
  have shape : Denotes Fvapi.Store.DevRuntime.initSchema header := by
    unfold Fvapi.Store.DevRuntime.checked at okIs
    split at okIs
    · cases okIs
    · split at okIs
      · assumption
      · cases okIs
  obtain ⟨store, storeAt, storeDen⟩ := required_member (name := "store_id")
    (schema := atom .id128) shape (List.Mem.tail _ (List.Mem.head _))
  obtain ⟨founder, founderAt, founderDen⟩ := required_member (name := "founder")
    (schema := atom .token) shape (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  cases store with
  | str s =>
    cases founder with
    | str f =>
      simp only [textAt, storeAt, founderAt]
      exact ⟨(FvapiProof.Store.Formats.scalar_exact .id128 (.str s)).mp storeDen,
        (FvapiProof.Store.Formats.scalar_exact .token (.str f)).mp founderDen⟩
    | _ => cases founderDen
  | _ => cases storeDen

theorem genesis_founder {founder store : String} {now : Nat} {root : SealedRoot}
    (sealed : sealGenesisLive founder hash store now = .ok root) :
    root.state.founder = founder := by
  have stateEq := FvapiProof.Store.N6Seal.finishLive_state sealed
  rw [stateEq]

/-- `init` installs the genesis root (`genesis_installed`) with its own data staged + the header's
founder; every refusal keeps the state. -/
theorem initStore_inv {st : DevRuntime.State} {config : DevConfig.Config}
    {header : Fvapi.Json.Value} {r : DevRuntime.Response} (inv : PureInv st)
    (ran : Fvapi.Store.DevRuntime.initStore .pure st config header = .ok r) :
    PureInv r.state := by
  unfold Fvapi.Store.DevRuntime.initStore at ran
  obtain ⟨ok, okIs, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
  cases ok with
  | false =>
    simp only [Bool.false_eq_true, not_false_eq_true, ↓reduceIte] at ran
    leaf_close inv
  | true =>
    have valid := init_valid okIs
    simp only [not_true_eq_false, ↓reduceIte] at ran
    exits
    all_goals first
      | leaf_close inv
      | (simp only [pure, Except.pure, Except.ok.injEq] at ran
         subst ran
         refine ⟨?_, inv.model, inv.pending⟩
         intro root' found
         have e := Option.some.inj found
         subst e
         exact ⟨genesis_installed ‹_› valid.1 valid.2, (genesis_founder ‹_›).symm,
           dataGrows_refl _⟩)

end Grow

section Close

/-- A drain's settlement = queue bookkeeping over the reply's state. -/
theorem settleDrain_inv {st : DevRuntime.State} {selected : List PendingTicket}
    {response r : DevRuntime.Response} (inv : PureInv response.state)
    (ran : Fvapi.Store.DevRuntime.settleDrain st selected response = .ok r) :
    PureInv r.state := by
  unfold Fvapi.Store.DevRuntime.settleDrain at ran
  exits
  all_goals leaf_close inv

/-- The pure drain loop: a prefix that misses the reply arena leaves no state behind. -/
theorem pureDrainPrefix_inv (shape : FvapiSpec.Store.Formats.HashShape hash)
    {st : DevRuntime.State} {config : DevConfig.Config} {root : SealedRoot} (inv : PureInv st)
    (rootIs : st.root = some root) (fuel : Nat) :
    ∀ {selected : List PendingTicket} {r : DevRuntime.Response},
      Fvapi.Store.DevRuntime.pureDrainPrefix fuel st config root selected = .ok r →
      PureInv r.state := by
  induction fuel with
  | zero =>
    intro selected r ran
    simp only [Fvapi.Store.DevRuntime.pureDrainPrefix, reduceCtorEq] at ran
  | succ fuel ih =>
    intro selected r ran
    simp only [Fvapi.Store.DevRuntime.pureDrainPrefix] at ran
    exits
    all_goals first
      | (simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at ran; done)
      | exact ih ran
      | (simp only [pure, Except.pure, Except.ok.injEq] at ran
         subst ran
         exact settleDrain_inv (runBatch_inv shape inv rootIs ‹_›) ‹_›)

/-- A non-persistent drain = the pure loop over the selected tickets; a poisoned one settles
unavailable answers over the same state. -/
theorem drain_inv (shape : FvapiSpec.Store.Formats.HashShape hash) {st : DevRuntime.State}
    {config : DevConfig.Config} {root : SealedRoot} {header : Fvapi.Json.Value}
    {request : Option Fvapi.Json.Value} {r : DevRuntime.Response} (inv : PureInv st)
    (rootIs : st.root = some root)
    (ran : Fvapi.Store.DevRuntime.drain st config root header false request = .ok r) :
    PureInv r.state := by
  unfold Fvapi.Store.DevRuntime.drain at ran
  simp only [Bool.false_eq_true, ↓reduceIte] at ran
  exits
  all_goals first
    | leaf_close inv
    | exact settleDrain_inv (by exact inv) ran
    | exact pureDrainPrefix_inv shape inv rootIs _ ran

theorem closeQueue_inv (shape : FvapiSpec.Store.Formats.HashShape hash) (n : Nat) :
    ∀ {st st' : DevRuntime.State} {paused : Option ObserveReply.Reply}, PureInv st →
      Fvapi.Store.DevRuntime.closeQueue n st = .ok (st', paused) → PureInv st' := by
  induction n with
  | zero =>
    intro st st' paused inv ran
    simp only [Fvapi.Store.DevRuntime.closeQueue] at ran
    split at ran
    · simp only [Except.ok.injEq, Prod.mk.injEq] at ran
      obtain ⟨rfl, -⟩ := ran
      exact inv
    · cases ran
  | succ n ih =>
    intro st st' paused inv ran
    simp only [Fvapi.Store.DevRuntime.closeQueue] at ran
    simp only [inv.model, Option.isSome_none] at ran
    exits
    all_goals first
      | (simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at ran; done)
      | (simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ran
         obtain ⟨rfl, -⟩ := ran
         first
           | exact inv
           | exact drain_inv shape inv ‹_› ‹_›)
      | exact ih (drain_inv shape inv ‹_› ‹_›) ran

theorem closeStore_inv (shape : FvapiSpec.Store.Formats.HashShape hash) {st : DevRuntime.State}
    {header : Fvapi.Json.Value} {r : DevRuntime.Response} (inv : PureInv st)
    (ran : Fvapi.Store.DevRuntime.closeStore st header = .ok r) : PureInv r.state := by
  unfold Fvapi.Store.DevRuntime.closeStore at ran
  obtain ⟨ok, -, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
  try dsimp only at ran
  split at ran
  · leaf_close inv
  · split at ran
    · leaf_close inv
    · obtain ⟨⟨settled, paused⟩, closed, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
      have settledInv := closeQueue_inv shape _ inv closed
      try dsimp only at ran
      simp only [settledInv.model] at ran
      exits
      all_goals first
        | leaf_close settledInv
        | (simp only [pure, Except.pure, Except.ok.injEq] at ran
           subst ran
           exact pureInv_congr settledInv rfl rfl rfl rfl settledInv.pending.symm)

end Close

section Dispatch

set_option backward.split false in
/-- G4 layer 2, pure backend: one `dispatchOperation` step keeps `PureInv`. -/
theorem dispatchOperation_inv (shape : FvapiSpec.Store.Formats.HashShape hash)
    {st : DevRuntime.State} {frame : DevProtocol.Frame} {r : DevRuntime.Response}
    (inv : PureInv st)
    (ran : Fvapi.Store.DevRuntime.dispatchOperation .pure st frame = .ok r) :
    PureInv r.state := by
  unfold Fvapi.Store.DevRuntime.dispatchOperation at ran
  simp only [inv.pending, inv.model, Option.isSome_none, Bool.false_eq_true, false_and,
    ↓reduceIte] at ran
  exits
  all_goals first
    | leaf_close inv
    | exact configure_inv inv ran
    | exact importFixture_inv inv ran
    | exact observe_inv inv ran
    | exact clock_inv inv ran
    | exact initStore_inv inv ran
    | exact closeStore_inv shape inv ran
    | (simp only [pure, Except.pure, Except.ok.injEq] at ran
       subst ran
       first
         | exact configure_inv inv ‹_›
         | exact importFixture_inv inv ‹_›
         | exact observe_inv inv ‹_›
         | exact clock_inv inv ‹_›
         | exact initStore_inv inv ‹_›
         | exact closeStore_inv shape inv ‹_›)
    | exact readOperation_inv inv ran
    | exact enqueue_inv inv ran
    | exact drain_inv shape inv ‹_› ran
    | exact ticketOperation_inv inv ran
    | exact stage_inv inv ran
    | exact exportFixture_inv inv ran
    | exact apply_inv inv ran
    | exact batch_inv shape inv ‹_› ran

/-- G4 layer 2, pure backend: one `dispatch` step (transfer gate included) keeps `PureInv`. -/
theorem dispatch_inv (shape : FvapiSpec.Store.Formats.HashShape hash) {st : DevRuntime.State}
    {frame : DevProtocol.Frame} {r : DevRuntime.Response} (inv : PureInv st)
    (ran : DevRuntime.dispatch .pure st frame = .ok r) : PureInv r.state := by
  unfold DevRuntime.dispatch at ran
  exits
  -- `with_reducible`: a mismatched `exact` would otherwise unfold `dispatchOperation` (heartbeats).
  all_goals first
    | leaf_close inv
    | (with_reducible exact dispatchOperation_inv shape inv ran)
    | (with_reducible
        exact dispatchOperation_inv shape (st := { st with transfer := none })
          (pureInv_congr inv rfl rfl rfl rfl rfl) ran)
    | (simp only [pure, Except.pure, Except.ok.injEq] at ran
       subst ran
       first
         | (with_reducible_and_instances exact diagnosticPage_inv inv ‹_›)
         | (with_reducible exact diagnosticRelease_inv inv ‹_›)
         | (with_reducible exact dispatchOperation_inv shape inv ‹_›)
         | (with_reducible
             exact dispatchOperation_inv shape (st := { st with transfer := none })
               (pureInv_congr inv rfl rfl rfl rfl rfl) ‹_›))

/-- G4 layer 2, pure backend, one materializing `dispatch` step: a reply's state with any transfer
counter keeps `PureInv` (the streamed session loop: module doc), so every
installed root satisfies `RootInv` and every seal call meets `sealBatchChunks`' premises. -/
theorem session_step (shape : FvapiSpec.Store.Formats.HashShape hash) {st : DevRuntime.State}
    {frame : DevProtocol.Frame} {r : DevRuntime.Response} {next : Nat} (inv : PureInv st)
    (ran : DevRuntime.dispatch .pure st frame = .ok r) :
    PureInv { r.state with transferNext := next } :=
  pureInv_congr (dispatch_inv shape inv ran) rfl rfl rfl rfl rfl

/-- The states the materializing `dispatch` reaches from the empty state, each with any transfer
counter (`serve` keeps the larger of the old + new counters, one of these). The streamed session
loop's states fall in it (module doc). -/
inductive Reached : DevRuntime.State → Prop
  | empty : Reached {}
  | step {st : DevRuntime.State} {frame : DevProtocol.Frame} {r : DevRuntime.Response}
      (next : Nat) : Reached st → DevRuntime.dispatch .pure st frame = .ok r →
      Reached { r.state with transferNext := next }

theorem reached_inv (shape : FvapiSpec.Store.Formats.HashShape hash) {st : DevRuntime.State}
    (reached : Reached st) : PureInv st := by
  induction reached with
  | empty => exact empty_inv
  | step next _ ran ih => exact session_step shape ih ran

/-- G4 end to end, pure backend: every root a `Reached` state holds is `Installed`: it represents
its state + satisfies the writer invariant (`RootInv`: valid state, ChunksExact, CleanRefs,
RootsBound, SpineInv, LiveExact, GenExact, RowExact, view tails), its founder = the driver's, and
the staged data grows from its data (Keeps + LogicalKeeps), so each later seal call meets
`sealBatchChunks`' premises (`batch_seal_inv`). -/
theorem reached_root (shape : FvapiSpec.Store.Formats.HashShape hash) {st : DevRuntime.State}
    {root : SealedRoot} (reached : Reached st) (rootIs : st.root = some root) :
    Installed hash root ∧ st.founder = root.state.founder ∧ DataGrows root.data st.staged :=
  (reached_inv shape reached).driver root rootIs

end Dispatch

#print axioms batch_inv
#print axioms initStore_inv
#print axioms dispatch_inv
#print axioms apply_decision_idx
#print axioms apply_idx
#print axioms session_step
#print axioms reached_root

end FvapiProof.Store.G4Driver
