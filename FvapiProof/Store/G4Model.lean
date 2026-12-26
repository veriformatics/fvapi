import FvapiProof.Store.G4Driver
import FvapiProof.Store.N22Unique
import FvapiProof.Store.K7Demand
import FvapiProof.Store.StartupProject
import FvapiProof.Store.StartupCurrent
import FvapiProof.Store.StartupIdentity

open private Fvapi.Store.DevRuntime.evaluatedBatch Fvapi.Store.DevRuntime.batchEvaluation
  Fvapi.Store.DevRuntime.success Fvapi.Store.DevRuntime.renderOutcome
  Fvapi.Store.DevRuntime.stoppedOutcomes Fvapi.Store.DevRuntime.commandParser
  from Fvapi.Store.DevRuntime
open private Fvapi.Store.ModelWriter.start from Fvapi.Store.ModelWriter
open private Fvapi.Store.DevRuntime.ModelOps.spentConfig from Fvapi.Store.DevModel
open private Fvapi.Store.Startup.graph from Fvapi.Store.Startup
open private Fvapi.Store.ModelIO.action from Fvapi.Store.ModelIO

/-! Store walks G4 (driver transport), layer 2, model backend: the views a seal reads (root,
founder, staged data, opened flag) of live + saved driver states, the invariant every held view
keeps (`ViewInv`), a deferred operation's target against the base view it started from
(`TargetOK`), and the seal site the SW-K2 row names: every `.ok` leaf of the model's batch
evaluation program over a valid entropy tape — the live run, a saved pause resumed, a drain or the
forecast's continued run — seals under `sealBatchChunks`' premises and yields a `TargetOK` target
(`evaluation_leaf`). -/
namespace FvapiProof.Store.G4Model

open Fvapi.Store FvapiProof.Store.G4Step FvapiProof.Store.G4Driver

section View

/-- The part of a driver state (live or saved) a seal reads. -/
structure View where
  root : Option SealedRoot
  founder : String
  staged : CandidateData
  opened : Bool

def stateView (st : DevRuntime.State) : View := ⟨st.root, st.founder, st.staged, st.opened⟩

def savedView (saved : DevRuntime.SavedState) : View :=
  ⟨saved.root, saved.founder, saved.staged, saved.opened⟩

/-- Every held root satisfies the writer invariant; an opened view holds a root, whose founder is
the view's and whose data the staged data grows from (the seal premises). -/
structure ViewInv (v : View) : Prop where
  roots : ∀ r, v.root = some r → RootInv r
  present : v.opened = true → v.root.isSome = true
  ready : v.opened = true → ∀ r, v.root = some r →
    v.founder = r.state.founder ∧ DataGrows r.data v.staged

/-- A deferred operation's target against the base view it started from: the target's own
invariant; while the base is opened, the target holds a root, every target root keeps the base
founder, and the target's staged data grows from the base root's and the target root's data
(`failedReply` pairs either root with the base founder + the target's staged data). -/
structure TargetOK (base target : View) : Prop where
  inv : ViewInv target
  rootPresent : base.opened = true → target.root.isSome = true
  founder : base.opened = true → ∀ r, target.root = some r → base.founder = r.state.founder
  staged : base.opened = true → ∀ r, base.root = some r → DataGrows r.data target.staged
  stagedTarget : base.opened = true → ∀ r, target.root = some r → DataGrows r.data target.staged

theorem targetOK_same {v : View} (inv : ViewInv v) : TargetOK v v where
  inv := inv
  rootPresent := inv.present
  founder := fun opened r found => (inv.ready opened r found).1
  staged := fun opened r found => (inv.ready opened r found).2
  stagedTarget := fun opened r found => (inv.ready opened r found).2

/-- An opened base installing `installed` with `staged` data, founder kept. -/
theorem targetOK_install {st : DevRuntime.State} {root installed : SealedRoot}
    {staged : CandidateData} (rootIs : st.root = some root) (installedInv : RootInv installed)
    (founder : st.founder = installed.state.founder)
    (grows : DataGrows installed.data staged) (fromRoot : DataGrows root.data staged) :
    TargetOK (stateView st) ⟨some installed, st.founder, staged, st.opened⟩ where
  inv := {
    roots := fun r found => by
      cases found
      exact installedInv
    present := fun _ => rfl
    ready := fun _ r found => by
      cases found
      exact ⟨founder, grows⟩ }
  rootPresent := fun _ => rfl
  founder := fun _ r found => by
    cases found
    exact founder
  staged := fun _ r found => by
    have e : r = root := Option.some.inj (found.symm.trans rootIs)
    subst e
    exact fromRoot
  stagedTarget := fun _ r found => by
    cases found
    exact grows

end View

section Leaf

theorem run_map {α β : Type} (p : EntropyDemand α) (f : α → β) (facts : List Entropy) :
    (p.map f).run facts = (f (p.run facts).1, (p.run facts).2) := by
  unfold EntropyDemand.map
  rw [FvapiProof.Store.ModelDemand.run_bind]
  rfl

theorem run_ok {α β ε : Type} {p : EntropyDemand (Except ε α)} {facts : List Entropy}
    {k : α → Except ε β} {b : β} (ran : ((p.run facts).1 >>= k) = .ok b) :
    ∃ a, p.run facts = (.ok a, (p.run facts).2) ∧ k a = .ok b := by
  obtain ⟨a, aIs, kIs⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
  exact ⟨a, by rw [← aIs], kIs⟩

set_option hygiene false in
/-- `evaluatedBatch` after its response is fixed: every exit carries the response's view
(`ready`), the drain bookkeeping changing the queue alone, and publishes the pair `published` names
or nothing (`held` = the root its target holds). -/
local macro "evaluated_tail " ready:term:max published:term:max held:term:max :
    tactic => `(tactic| (
  exits
  all_goals first
    | (simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at ran; done)
    | (simp only [pure, Except.pure, Except.ok.injEq] at ran
       subst ran
       refine ⟨$ready, fun pub after pubIs afterIs => ?_⟩
       cases pubIs <;> exact published_at $published $held afterIs)))

theorem published_at {root installed after : SealedRoot}
    (published : FvapiProof.Store.FrozenRun.Published root installed) {held : Option SealedRoot}
    (heldIs : held = some installed) (afterIs : held = some after) :
    FvapiProof.Store.FrozenRun.Published root after := by
  rw [heldIs] at afterIs
  cases afterIs
  exact published

/-- G4 model seal site (`DevRuntime.evaluatedBatch`): an opened base satisfying
`ViewInv`, valid configured ids + a valid served tape ⇒ every `.ok` leaf of the batch evaluation
program seals under `sealBatchChunks`' premises (`demand_seal_inv`) and its target is
`TargetOK` against the base: a no-op keeps the root and stages the prepared data, a seal installs
its root with that root's data staged, a seal failure poisons the base view unchanged. -/
theorem evaluation_leaf (shape : FvapiSpec.Store.Formats.Sha256Output32)
    {st : DevRuntime.State} {config : DevConfig.Config} {root : SealedRoot}
    {commands : List Fvapi.Json.Value} {operation : String} {tickets : List String}
    {tape rest : List Entropy} {ev : DevRuntime.Evaluated}
    (view : ViewInv (stateView st)) (opened : st.opened = true) (rootIs : st.root = some root)
    (hids : Facts.Valid ⟨config.clock, config.ids⟩) (htape : Facts.Valid ⟨config.clock, tape⟩)
    (ran : (Fvapi.Store.DevRuntime.batchEvaluation st config root commands operation
      tickets).run tape = (.ok ev, rest)) :
    TargetOK (stateView st) (savedView ev.target) ∧
      ∀ pub after, ev.publication = some pub → ev.target.root = some after →
        FvapiProof.Store.FrozenRun.Published pub.before after := by
  have rootInv := view.roots root rootIs
  obtain ⟨founderView, growsView⟩ := view.ready opened root rootIs
  have founderIs : st.founder = root.state.founder := founderView
  have grows : DataGrows root.data st.staged := growsView
  unfold Fvapi.Store.DevRuntime.batchEvaluation at ran
  rw [run_map] at ran
  simp only [Prod.mk.injEq] at ran
  obtain ⟨ran, -⟩ := ran
  obtain ⟨prepared, preparedRan, ran⟩ := run_ok ran
  rw [founderIs] at preparedRan
  rw [FvapiProof.Store.A3Driver.batchDemand_eq rootInv config.policy (allowPolicy config.allow)
    (configBridge config) hids] at preparedRan
  rw [FvapiProof.Store.K7Demand.demandStep_idx rootInv grows hids config.policy
    (allowPolicy config.allow) (configBridge config)] at preparedRan
  obtain ⟨-, -, keeps, logical, -, -⟩ := demandBatch_premises config.policy
    (allowPolicy config.allow) (configBridge config) rootInv.gens rootInv.rows rootInv.valid
    rootInv.roots grows hids htape preparedRan
  unfold Fvapi.Store.DevRuntime.evaluatedBatch at ran
  obtain ⟨outcomes, -, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
  try dsimp only at ran
  by_cases noOps : prepared.state.counters.operation = root.state.counters.operation
  · simp only [noOps, ↓reduceIte] at ran
    have ready : TargetOK (stateView st) ⟨some root, st.founder, prepared.data, st.opened⟩ :=
      targetOK_install rootIs rootInv founderIs ⟨keeps, logical⟩ ⟨keeps, logical⟩
    evaluated_tail ready (FvapiProof.Store.FrozenRun.published_same root) rfl
  · simp only [noOps, ↓reduceIte] at ran
    cases sealed : sealBatchPoints st.founder config.limits root prepared.state prepared.data
        config.clock with
    | error e =>
      simp only [sealed] at ran
      have ready := targetOK_same view
      evaluated_tail ready (FvapiProof.Store.FrozenRun.published_same root) rootIs
    | ok installed =>
      simp only [sealed] at ran
      rw [founderIs] at sealed
      obtain ⟨newInv, rootGrows, founderNew, -, published⟩ := demand_seal_inv_points config.policy
        (allowPolicy config.allow) (configBridge config) shape rootInv grows hids htape
        preparedRan sealed
      have ready : TargetOK (stateView st) ⟨some installed, st.founder, installed.data,
          st.opened⟩ :=
        targetOK_install rootIs newInv (founderIs.trans founderNew.symm)
          (dataGrows_refl _) rootGrows
      evaluated_tail ready published rfl

/-- The batch evaluation's demand (`batchEvaluation` maps its run). -/
abbrev demandRun (st : DevRuntime.State) (config : DevConfig.Config) (root : SealedRoot)
    (commands : List Fvapi.Json.Value) :=
  decideBatchPreparedDemandWith (constructionValidStep root.gens root.rows root.state)
    config.policy sha256 root.state ⟨config.clock, config.ids⟩ st.staged commands
    Fvapi.Store.DevRuntime.commandParser
    (prepareRecordsIdx root.gens root.rows root.state st.founder sha256)

/-- The batch evaluation program = its demand run, then `evaluatedBatch` of the prepared batch, over
an exact root with valid configured ids (SW-A3: the program runs the overlay oracle,
`A3Driver.batchDemand_eq`). -/
theorem batchEvaluation_run (st : DevRuntime.State) (config : DevConfig.Config)
    (root : SealedRoot) (rootInv : RootInv root) (hids : Facts.Valid ⟨config.clock, config.ids⟩)
    (commands : List Fvapi.Json.Value) (operation : String)
    (tickets : List String) (tape : List Entropy) :
    (Fvapi.Store.DevRuntime.batchEvaluation st config root commands operation tickets).run tape =
      (((demandRun st config root commands).run tape).1 >>= fun prepared =>
          Fvapi.Store.DevRuntime.evaluatedBatch st config root prepared operation tickets,
        ((demandRun st config root commands).run tape).2) := by
  unfold Fvapi.Store.DevRuntime.batchEvaluation
  rw [FvapiProof.Store.A3Driver.batchDemand_eq rootInv config.policy (allowPolicy config.allow)
    (configBridge config) hids, run_map]

/-- reviewer-27 r2 R1 (every seal attempt): the batch evaluation maps its demand's prepared batch
(`batchEvaluation_run`), so on a valid served tape the seal its leaf attempts is the shipped seal of
that batch from the base root, whatever the leaf returns after it (a drain's
`terminal_reply_reservation` trap discards the sealed root): that root keeps the writer invariant,
grows from the base root and keeps its founder. -/
theorem evaluation_seal_ok (shape : FvapiSpec.Store.Formats.Sha256Output32)
    {st : DevRuntime.State} {config : DevConfig.Config} {root installed : SealedRoot}
    {commands : List Fvapi.Json.Value} {tape rest : List Entropy} {prepared : DemandBatch}
    (view : ViewInv (stateView st)) (opened : st.opened = true) (rootIs : st.root = some root)
    (hids : Facts.Valid ⟨config.clock, config.ids⟩) (htape : Facts.Valid ⟨config.clock, tape⟩)
    (preparedRan : (demandRun st config root commands).run tape = (.ok prepared, rest))
    (sealed : sealBatchPoints st.founder config.limits root prepared.state prepared.data
      config.clock = .ok installed) :
    RootInv installed ∧ DataGrows root.data installed.data ∧
      installed.state.founder = root.state.founder := by
  have rootInv := view.roots root rootIs
  obtain ⟨founderView, growsView⟩ := view.ready opened root rootIs
  have founderIs : st.founder = root.state.founder := founderView
  have grows : DataGrows root.data st.staged := growsView
  unfold demandRun at preparedRan
  rw [founderIs] at preparedRan sealed
  rw [FvapiProof.Store.K7Demand.demandStep_idx rootInv grows hids config.policy
    (allowPolicy config.allow) (configBridge config)] at preparedRan
  obtain ⟨newInv, rootGrows, founderNew, -⟩ := demand_seal_inv_points config.policy
    (allowPolicy config.allow) (configBridge config) shape rootInv grows hids htape preparedRan
    sealed
  exact ⟨newInv, rootGrows, founderNew⟩

end Leaf

section Machine

/-- An entropy event the model can serve (`Facts.Valid`'s per-event clause). -/
def FactValid (event : Entropy) : Prop :=
  match event with
  | .candidate s => Hex 32 s
  | .unavailable => True

def TapeValid (tape : List Entropy) : Prop := ∀ event ∈ tape, FactValid event

theorem facts_valid {now : Nat} {tape : List Entropy} (clock : now ≤ maxNumber)
    (valid : TapeValid tape) : Facts.Valid ⟨now, tape⟩ :=
  ⟨clock, valid⟩

theorem tapeValid_cons {f : Entropy} {tape : List Entropy} (head : FactValid f)
    (tail : TapeValid tape) : TapeValid (f :: tape) := by
  intro event member
  rcases List.mem_cons.mp member with same | later
  · subst same
    exact head
  · exact tail event later

theorem tapeValid_nil : TapeValid [] := fun _ member => nomatch member

/-- The configuration's clock + entropy sources (the `configure` + `clock` checks). -/
structure ConfigOK (c : DevConfig.Config) : Prop where
  clock : c.clock ≤ maxNumber
  ids : TapeValid c.ids
  cursors : TapeValid c.cursors
  temporaries : TapeValid c.temporaries
  instances : TapeValid c.instances

def ConfigOpt (o : Option DevConfig.Config) : Prop := ∀ c, o = some c → ConfigOK c

/-- A suspended stepwise startup computes `startup` over some CURRENT bytes for every observation
agreeing with the index it acquired (`startupBegin_sound`/`startupResume_sound`); the bytes are a
witness, so a later CURRENT capture leaves it intact. -/
def AcqOK (a : ModelIO.Acquisition) : Prop :=
  ∀ s, a.suspended = some s → ∃ bytes : Bytes, ∀ observed : ObjectObservations,
    Agrees (fun key => a.index[key]?) observed →
      s.target sha256 a.limits observed = startup sha256 a.limits bytes observed

/-- A model machine serves valid entropy alone, every root its startup opened satisfies the writer
invariant, and a suspended startup tracks `startup` (`AcqOK`). -/
structure MachineOK (m : ModelIO.Machine) : Prop where
  ids : TapeValid m.ids
  cursors : TapeValid m.cursors
  temporaries : TapeValid m.temporaries
  instances : TapeValid m.instances
  lastFact : ∀ f, m.lastFact = some f → FactValid f
  entropyActive : ∀ f, m.entropyActive = some f → FactValid f
  openedRoot : ∀ r, m.openedRoot = some r → RootInv r
  acquisition : ∀ a, m.acquisition = some a → AcqOK a
  /-- SW-N22: unique runtime identities + window-id payloads in the keyed image. -/
  persistence : FvapiProof.Store.N22Unique.RuntimeInv m.persistence.core

/-- The machine-step laws the driver layer rests on (discharged through `ModelIO.runSteps`). -/
structure MachineLaws : Prop where
  run_ok : ∀ m m', MachineOK m → ModelIO.run m = .ok m' → MachineOK m'
  run_failed : ∀ m e m', MachineOK m → ModelIO.run m = .error (.operation e m') → MachineOK m'

theorem cleanup_ok {m : ModelIO.Machine} {e : RuntimeError} {all : Bool} (ok : MachineOK m) :
    MachineOK (ModelIO.cleanup m e all) where
  ids := ok.ids
  cursors := ok.cursors
  temporaries := ok.temporaries
  instances := ok.instances
  lastFact := fun _ found => by cases found
  entropyActive := fun _ found => by cases found
  openedRoot := ok.openedRoot
  acquisition := ok.acquisition
  persistence := ok.persistence

theorem start_ok {m : ModelIO.Machine} {program : List ModelIO.Instruction} (ok : MachineOK m) :
    MachineOK (Fvapi.Store.ModelWriter.start m program) where
  ids := ok.ids
  cursors := ok.cursors
  temporaries := ok.temporaries
  instances := ok.instances
  lastFact := fun _ found => by cases found
  entropyActive := fun _ found => by cases found
  openedRoot := fun _ found => by cases found
  acquisition := fun _ found => by cases found
  persistence := ok.persistence

theorem publication_ok {m : ModelIO.Machine} {mode : NamespaceMode} {before after : SealedRoot}
    {tickets : List String} {unkeyed : List Nat} (ok : MachineOK m) :
    MachineOK (ModelWriter.publication m mode before after tickets unkeyed) :=
  start_ok ok

theorem sources_ok {m : ModelIO.Machine} {c : DevConfig.Config} (ok : MachineOK m)
    (config : ConfigOK c) :
    MachineOK { m with ids := c.ids, cursors := c.cursors, instances := c.instances } where
  ids := config.ids
  cursors := config.cursors
  temporaries := ok.temporaries
  instances := config.instances
  lastFact := ok.lastFact
  entropyActive := ok.entropyActive
  openedRoot := ok.openedRoot
  acquisition := ok.acquisition
  persistence := ok.persistence

/-- A reissued acquisition: the machine with a new program and a (valid) last fact. -/
theorem lastFact_ok {m : ModelIO.Machine} {p : List ModelIO.Instruction} {lf : Option Entropy}
    (ok : MachineOK m) (fact : ∀ f, lf = some f → FactValid f) :
    MachineOK { m with program := p, lastFact := lf } :=
  ⟨ok.ids, ok.cursors, ok.temporaries, ok.instances, fact, ok.entropyActive, ok.openedRoot,
    ok.acquisition, ok.persistence⟩

theorem program_ok {m : ModelIO.Machine} {p : List ModelIO.Instruction} (ok : MachineOK m) :
    MachineOK { m with program := p } :=
  ⟨ok.ids, ok.cursors, ok.temporaries, ok.instances, ok.lastFact, ok.entropyActive,
    ok.openedRoot, ok.acquisition, ok.persistence⟩

end Machine

section Deferred

/-- An evaluated leaf: its target's own invariant + config, (batch/drain) `TargetOK` against the
base view the evaluation started from, and its publication, where it has one: for its own pair of
roots, every machine, mode + ticket list, the shipped program = the frozen one over the lists a
run stores (SW-K1). -/
def EvalOK (cur : View) (ev : DevRuntime.Evaluated) : Prop :=
  ViewInv (savedView ev.target) ∧ ConfigOpt ev.target.config ∧
    (textAt ev.header "op" ∈ ["batch", "drain"] → TargetOK cur (savedView ev.target)) ∧
    ∀ pub after, ev.publication = some pub → ev.target.root = some after →
      FvapiProof.Store.FrozenRun.Published pub.before after

/-- Every `.ok` leaf over a valid tape is `EvalOK`. -/
def ProgramOK (cur : View)
    (program : EntropyDemand (Except DevRuntime.Trap DevRuntime.Evaluated)) : Prop :=
  ∀ tape rest ev, TapeValid tape → program.run tape = (.ok ev, rest) → EvalOK cur ev

theorem programOK_resume {cur : View} {c : Option Nat}
    {resume : Entropy → EntropyDemand (Except DevRuntime.Trap DevRuntime.Evaluated)}
    {f : Entropy} (ok : ProgramOK cur (.next c resume)) (valid : FactValid f) :
    ProgramOK cur (resume f) :=
  fun tape rest ev tapeOk ran => ok (f :: tape) rest ev (tapeValid_cons valid tapeOk) ran

theorem programOK_done {cur : View} {result : Except DevRuntime.Trap DevRuntime.Evaluated}
    {ev : DevRuntime.Evaluated} (ok : ProgramOK cur (.done result)) (isOk : result = .ok ev) :
    EvalOK cur ev := by
  subst isOk
  exact ok [] [] ev tapeValid_nil rfl

/-- A deferred operation held against the current view `cur`: its target's invariant + config;
batch/drain = `TargetOK` (`failedReply` pairs either root with `cur`'s founder + the target's
staged data); an init/open/recover request carries no evaluation; an evaluation in flight keeps
the target = `cur` and its program `ProgramOK`. -/
structure PendingOK (cur : View) (p : DevRuntime.Deferred) : Prop where
  target : ViewInv (savedView p.target)
  config : ConfigOpt p.target.config
  mixed : textAt p.header "op" ∈ ["batch", "drain"] → TargetOK cur (savedView p.target)
  quiet : textAt p.request "op" ∈ ["init", "open", "recover"] → p.evaluation = none
  evaluating : ∀ e, p.evaluation = some e → savedView p.target = cur ∧ ProgramOK cur e.program

/-- The model backend's driver invariant. -/
structure ModelInv (st : DevRuntime.State) : Prop where
  view : ViewInv (stateView st)
  config : ConfigOpt st.config
  machine : ∀ m, st.model = some m → MachineOK m
  pending : ∀ p, st.pending = some p → PendingOK (stateView st) p
  /-- A held root comes with a model machine (a model drain never takes the pure batch). -/
  rootModel : st.root.isSome = true → st.model.isSome = true

end Deferred

section Ops

theorem mapError_ok {ε ε' α : Type} {f : ε → ε'} {x : Except ε α} {a : α}
    (ran : x.mapError f = .ok a) : x = .ok a := by
  cases x with
  | error e => cases ran
  | ok b =>
    cases ran
    rfl

theorem ok_op (op : String) (v : Fvapi.Json.Value) : textAt (DevRender.ok op v) "op" = op := by
  simp [DevRender.ok, textAt, FvapiProof.Store.StartupProject.member_object]

theorem kinds_disjoint {x : String} (a : x ∈ ["batch", "drain"])
    (b : x ∈ ["init", "open", "recover"]) : False := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at a b
  rcases a with rfl | rfl <;> simp at b

theorem spentConfig_ok {saved : DevRuntime.SavedState} {m : ModelIO.Machine}
    (config : ConfigOpt saved.config) (ok : MachineOK m) :
    ConfigOpt (Fvapi.Store.DevRuntime.ModelOps.spentConfig saved m) := by
  intro c found
  unfold Fvapi.Store.DevRuntime.ModelOps.spentConfig at found
  cases savedIs : saved.config with
  | none =>
    rw [savedIs] at found
    cases found
  | some c0 =>
    rw [savedIs] at found
    cases found
    exact ⟨(config c0 savedIs).clock, ok.ids, ok.cursors, ok.temporaries, ok.instances⟩

/-- `acquiredTarget`: an init/open/recover request (no evaluation) adopts the startup's opened
root (`RootInv` from the machine), its founder and the merged staged data; any other request
keeps its pending. -/
theorem acquiredTarget_ok {cur : View} {pending pending' : DevRuntime.Deferred}
    {machine : ModelIO.Machine} (pend : PendingOK cur pending) (mach : MachineOK machine)
    (ran : DevRuntime.ModelOps.acquiredTarget pending machine = .ok pending') :
    PendingOK cur pending' := by
  unfold DevRuntime.ModelOps.acquiredTarget at ran
  by_cases op : textAt pending.request "op" ∈ ["init", "open", "recover"]
  · simp only [op, not_true_eq_false, ↓reduceIte] at ran
    have quiet := pend.quiet op
    cases opened : machine.openedRoot with
    | none =>
      simp only [opened] at ran
      simp only [pure, Except.pure, Except.ok.injEq] at ran
      subst ran
      exact ⟨pend.target, pend.config, pend.mixed, pend.quiet, pend.evaluating⟩
    | some root =>
      simp only [opened] at ran
      obtain ⟨staged, stagedIs, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
      simp only [pure, Except.pure, Except.ok.injEq] at ran
      subst ran
      have merged := mergeSources_grows (mapError_ok stagedIs)
      refine ⟨⟨?_, fun _ => rfl, ?_⟩, pend.config, ?_, fun _ => quiet, ?_⟩
      · intro r found
        cases found
        exact mach.openedRoot root opened
      · intro _ r found
        cases found
        exact ⟨rfl, merged⟩
      · intro mixed
        rw [ok_op] at mixed
        exact (kinds_disjoint mixed op).elim
      · intro e found
        have evaluation : pending.evaluation = some e := found
        rw [quiet] at evaluation
        cases evaluation
  · simp only [op, not_false_eq_true, ↓reduceIte] at ran
    simp only [pure, Except.pure, Except.ok.injEq] at ran
    subst ran
    exact pend

/-- The state a real pause leaves: the target view when the machine installed, else the base
view; the pending stays `PendingOK` against it. -/
theorem pausedState_inv {state : DevRuntime.State} {pending : DevRuntime.Deferred}
    {machine : ModelIO.Machine} (view : ViewInv (stateView state))
    (pend : PendingOK (stateView state) pending) (mach : MachineOK machine) :
    ModelInv (DevRuntime.ModelOps.pausedState state pending machine) := by
  unfold DevRuntime.ModelOps.pausedState
  cases inst : machine.installed with
  | false =>
    exact {
      view := view
      config := spentConfig_ok pend.config mach
      machine := fun _ found => (by cases found; exact mach)
      pending := fun _ found => (by
        cases found
        exact ⟨pend.target, pend.config, pend.mixed, pend.quiet, pend.evaluating⟩)
      rootModel := fun _ => rfl }
  | true =>
    exact {
      view := pend.target
      config := spentConfig_ok pend.config mach
      machine := fun _ found => (by cases found; exact mach)
      pending := fun _ found => (by
        cases found
        refine ⟨pend.target, pend.config, fun _ => targetOK_same pend.target, pend.quiet, ?_⟩
        intro e evaluation
        obtain ⟨same, program⟩ := pend.evaluating e evaluation
        have shifted : ProgramOK (savedView pending.target) e.program := by
          rw [same]
          exact program
        exact ⟨rfl, shifted⟩)
      rootModel := fun _ => rfl }

theorem pausedReply_inv {state : DevRuntime.State} {pending : DevRuntime.Deferred}
    {machine : ModelIO.Machine} {r : DevRuntime.Response} (view : ViewInv (stateView state))
    (pend : PendingOK (stateView state) pending) (mach : MachineOK machine)
    (ran : DevRuntime.ModelOps.pausedReply state pending machine = .ok r) : ModelInv r.state := by
  unfold DevRuntime.ModelOps.pausedReply at ran
  obtain ⟨⟨reply, transfer, transferNext⟩, -, ran⟩ :=
    FvapiProof.Store.TierB.bind_eq_ok ran
  simp only [pure, Except.pure, Except.ok.injEq] at ran
  subst ran
  have paused := pausedState_inv view pend mach
  exact ⟨paused.view, paused.config, paused.machine, paused.pending, paused.rootModel⟩

/-- A run ending in a persistence failure: the installed (target) or base root, the base
founder, the target's staged data, opened only for batch/drain — `TargetOK` pairs them. -/
theorem failedReply_inv {state : DevRuntime.State} {pending : DevRuntime.Deferred}
    {machine : ModelIO.Machine} {failure : RuntimeError} {r : DevRuntime.Response}
    (view : ViewInv (stateView state)) (pend : PendingOK (stateView state) pending)
    (mach : MachineOK machine)
    (ran : DevRuntime.ModelOps.failedReply state pending machine failure = .ok r) :
    ModelInv r.state := by
  unfold DevRuntime.ModelOps.failedReply at ran
  obtain ⟨⟨header, queue⟩, -, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
  simp only [pure, Except.pure] at ran
  split at ran
  · -- A failed export moves the machine + the spent entropy alone.
    simp only [Except.ok.injEq] at ran
    subst ran
    exact ⟨view, spentConfig_ok pend.config mach, fun _ found => (by cases found; exact mach),
      fun _ found => (by cases found), fun _ => rfl⟩
  simp only [Except.ok.injEq] at ran
  subst ran
  refine ⟨?_, spentConfig_ok pend.config mach, fun _ found => (by cases found; exact mach),
    fun _ found => (by cases found), fun _ => rfl⟩
  have openedOf : ∀ (o : Bool), (state.opened && ["batch", "drain"].contains
      (textAt pending.header "op")) = o → o = true →
      state.opened = true ∧ textAt pending.header "op" ∈ ["batch", "drain"] := by
    intro o same isTrue
    subst isTrue
    rw [Bool.and_eq_true] at same
    exact ⟨same.1, List.contains_iff_mem.mp same.2⟩
  cases inst : machine.installed with
  | false =>
    refine ⟨view.roots, ?_, ?_⟩
    · intro isOpen
      obtain ⟨baseOpen, _⟩ := openedOf _ rfl isOpen
      exact view.present baseOpen
    · intro isOpen r found
      obtain ⟨baseOpen, kind⟩ := openedOf _ rfl isOpen
      exact ⟨(view.ready baseOpen r found).1, (pend.mixed kind).staged baseOpen r found⟩
  | true =>
    refine ⟨pend.target.roots, ?_, ?_⟩
    · intro isOpen
      obtain ⟨baseOpen, kind⟩ := openedOf _ rfl isOpen
      exact (pend.mixed kind).rootPresent baseOpen
    · intro isOpen r found
      obtain ⟨baseOpen, kind⟩ := openedOf _ rfl isOpen
      exact ⟨(pend.mixed kind).founder baseOpen r found,
        (pend.mixed kind).stagedTarget baseOpen r found⟩

set_option hygiene false in
/-- `advanceEvaluation`'s tail over the step's program (a variable, `ProgramOK` by `ok`): `.next`
reissues the acquisition, `.done` installs the leaf's target + an optional publication. -/
local macro "advance_tail " ok:term:max fact:term:max : tactic => `(tactic| (
  cases program with
  | next command resume' =>
    try dsimp only at ran
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ran
    obtain ⟨rfl, rfl, -⟩ := ran
    refine ⟨⟨pend.target, pend.config, pend.mixed, fun op => absurd op notOpen, ?_⟩,
      lastFact_ok mach $fact⟩
    intro e found
    cases found
    exact ⟨same, $ok⟩
  | done result =>
    try dsimp only at ran
    obtain ⟨evaluated, resultIs, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
    obtain ⟨evalView, evalConfig, evalMixed, -⟩ := programOK_done $ok resultIs
    cases publication : evaluated.publication with
    | none =>
      simp only [publication, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ran
      obtain ⟨rfl, rfl, -⟩ := ran
      exact ⟨⟨evalView, evalConfig, evalMixed, fun _ => rfl, fun _ found => nomatch found⟩,
        mach⟩
    | some published =>
      simp only [publication] at ran
      cases rootIs : evaluated.target.root with
      | none => simp only [rootIs, throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at ran
      | some installed =>
        simp only [rootIs, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ran
        obtain ⟨rfl, rfl, -⟩ := ran
        exact ⟨⟨evalView, evalConfig, evalMixed, fun _ => rfl, fun _ found => nomatch found⟩,
          publication_ok mach⟩))

/-- One evaluation step: a served (valid) fact resumes the program, a `.next` reissues, a
`.done` leaf becomes the pending's target (`EvalOK`) + an optional publication. -/
theorem advanceEvaluation_ok {cur : View} {pending pending' : DevRuntime.Deferred}
    {machine machine' : ModelIO.Machine} {more : Bool} (pend : PendingOK cur pending)
    (mach : MachineOK machine)
    (ran : DevRuntime.ModelOps.advanceEvaluation pending machine = .ok (pending', machine', more)) :
    PendingOK cur pending' ∧ MachineOK machine' := by
  unfold DevRuntime.ModelOps.advanceEvaluation at ran
  cases evalIs : pending.evaluation with
  | none =>
    simp only [evalIs] at ran
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ran
    obtain ⟨rfl, rfl, -⟩ := ran
    exact ⟨pend, mach⟩
  | some evaluation =>
    simp only [evalIs] at ran
    obtain ⟨same, progOk⟩ := pend.evaluating evaluation evalIs
    have notOpen : textAt pending.request "op" ∉ ["init", "open", "recover"] := by
      intro op
      rw [pend.quiet op] at evalIs
      cases evalIs
    cases issued : evaluation.issued with
    | false =>
      simp only [issued, Bool.false_eq_true, ↓reduceIte] at ran
      try simp only [pure_bind] at ran
      generalize evaluation.program = program at ran progOk
      advance_tail progOk mach.lastFact
    | true =>
      simp only [issued, ↓reduceIte] at ran
      cases progIs : evaluation.program with
      | done v =>
        simp only [progIs] at ran
        obtain ⟨_, thrown, -⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
        simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at thrown
      | next c resume =>
        simp only [progIs] at ran
        cases factIs : machine.lastFact with
        | none =>
          simp only [factIs] at ran
          obtain ⟨_, thrown, -⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
          simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at thrown
        | some fact =>
          simp only [factIs] at ran
          try simp only [pure_bind] at ran
          rw [progIs] at progOk
          have stepOk : ProgramOK cur (resume fact) :=
            programOK_resume progOk (mach.lastFact fact factIs)
          generalize resume fact = program at ran stepOk
          have factOk : ∀ f, some fact = some f → FactValid f := fun f same => by
            cases same
            exact mach.lastFact _ factIs
          advance_tail stepOk factOk

set_option hygiene false in
/-- `advanceEvaluation`'s tail, its machine alone (as `advance_tail`). -/
local macro "published_tail " ok:term:max : tactic => `(tactic| (
  cases program with
  | next command resume' =>
    try dsimp only at ran
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ran
    obtain ⟨-, rfl, -⟩ := ran
    exact .inr (.inl ⟨_, rfl⟩)
  | done result =>
    try dsimp only at ran
    obtain ⟨evaluated, resultIs, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
    obtain ⟨-, -, -, published⟩ := programOK_done $ok resultIs
    cases publication : evaluated.publication with
    | none =>
      simp only [publication, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ran
      obtain ⟨-, rfl, -⟩ := ran
      exact .inl rfl
    | some pub =>
      simp only [publication] at ran
      cases rootIs : evaluated.target.root with
      | none => simp only [rootIs, throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at ran
      | some installed =>
        simp only [rootIs, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ran
        obtain ⟨rfl, rfl, -⟩ := ran
        exact .inr (.inr ⟨pub, installed, rootIs, published pub installed publication rootIs
          _ _ _ _⟩)))

/-- SW-K1 at the writer's one call site: an evaluation step leaves the machine, asks for the next
acquisition, or gives it a program of the frozen publication's shape whose new root = the pending
target's. That the two roots are the evaluated leaf's own = `EvalOK`'s last clause, which the call
site instantiates with its very arguments. The live run, the forecast + every resumed or continued
run step through here with their operation `PendingOK` (`segmentCall_ok`, `forecastSegment_ok`). -/
theorem advanceEvaluation_publication {cur : View} {pending pending' : DevRuntime.Deferred}
    {machine machine' : ModelIO.Machine} {more : Bool} (pend : PendingOK cur pending)
    (mach : MachineOK machine)
    (ran : DevRuntime.ModelOps.advanceEvaluation pending machine = .ok (pending', machine', more)) :
    machine' = machine ∨
      (∃ purpose, machine' = { machine with program := [.getRandom purpose] }) ∨
      ∃ (pub : DevRuntime.DeferredPublication) (after : SealedRoot),
        pending'.target.root = some after ∧
        machine' = FvapiProof.Store.LiveWriter.publicationFrozen machine pub.mode pub.before after
          (FvapiProof.Store.LivePin.frozenReads sha256 pub.before)
          (FvapiProof.Store.LivePin.frozenReads sha256 after) pub.tickets pub.unkeyed := by
  unfold DevRuntime.ModelOps.advanceEvaluation at ran
  cases evalIs : pending.evaluation with
  | none =>
    simp only [evalIs] at ran
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ran
    obtain ⟨-, rfl, -⟩ := ran
    exact .inl rfl
  | some evaluation =>
    simp only [evalIs] at ran
    obtain ⟨-, progOk⟩ := pend.evaluating evaluation evalIs
    cases issued : evaluation.issued with
    | false =>
      simp only [issued, Bool.false_eq_true, ↓reduceIte] at ran
      try simp only [pure_bind] at ran
      generalize evaluation.program = program at ran progOk
      published_tail progOk
    | true =>
      simp only [issued, ↓reduceIte] at ran
      cases progIs : evaluation.program with
      | done v =>
        simp only [progIs] at ran
        obtain ⟨_, thrown, -⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
        simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at thrown
      | next c resume =>
        simp only [progIs] at ran
        cases factIs : machine.lastFact with
        | none =>
          simp only [factIs] at ran
          obtain ⟨_, thrown, -⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
          simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at thrown
        | some fact =>
          simp only [factIs] at ran
          try simp only [pure_bind] at ran
          rw [progIs] at progOk
          have stepOk : ProgramOK cur (resume fact) :=
            programOK_resume progOk (mach.lastFact fact factIs)
          generalize resume fact = program at ran stepOk
          published_tail stepOk

theorem final_inv {cur : View} {p : DevRuntime.Deferred} {m : ModelIO.Machine} {next : Nat}
    (pend : PendingOK cur p) (mach : MachineOK m) :
    ModelInv { DevRuntime.restoreState
      { p.target with config := Fvapi.Store.DevRuntime.ModelOps.spentConfig p.target m }
      (some m) with transferNext := next } where
  view := pend.target
  config := spentConfig_ok pend.config mach
  machine := fun _ found => (by cases found; exact mach)
  pending := fun _ found => (by cases found)
  rootModel := fun _ => rfl

/-- What one segment yields: a final response's state satisfies `ModelInv`; a pause keeps the
pending `PendingOK` against the base + a `MachineOK` machine. -/
def SegmentOK (state : DevRuntime.State) : DevRuntime.ModelOps.Segment → Prop
  | .final response => ModelInv response.state
  | .paused pending machine => PendingOK (stateView state) pending ∧ MachineOK machine

theorem runSegment_inv (laws : MachineLaws) {state : DevRuntime.State}
    (view : ViewInv (stateView state)) (fuel : Nat) :
    ∀ {pending : DevRuntime.Deferred} {machine : ModelIO.Machine}
      {seg : DevRuntime.ModelOps.Segment}, PendingOK (stateView state) pending →
      MachineOK machine → DevRuntime.ModelOps.runSegment fuel state pending machine = .ok seg →
      SegmentOK state seg := by
  induction fuel with
  | zero =>
    intro pending machine seg _ _ ran
    simp only [DevRuntime.ModelOps.runSegment, reduceCtorEq] at ran
  | succ fuel ih =>
    intro pending machine seg pend mach ran
    simp only [DevRuntime.ModelOps.runSegment] at ran
    cases runIs : ModelIO.run machine with
    | error failed =>
      cases failed with
      | diagnostic name m => simp only [runIs, reduceCtorEq] at ran
      | usage m => simp only [runIs, reduceCtorEq] at ran
      | operation failure m' =>
        simp only [runIs] at ran
        have mach' := laws.run_failed _ _ _ mach runIs
        cases done : m'.cleanupCompleted with
        | true =>
          simp only [done, ↓reduceIte] at ran
          obtain ⟨response, replied, rfl⟩ := FvapiProof.Store.TierB.map_eq_ok ran
          exact failedReply_inv view pend mach' replied
        | false =>
          simp only [done, Bool.false_eq_true, ↓reduceIte] at ran
          exact ih pend (cleanup_ok mach') ran
    | ok m' =>
      simp only [runIs, ModelIO.waits_model, Bool.false_eq_true, ↓reduceIte] at ran
      have mach' := laws.run_ok _ _ mach runIs
      cases acquired : DevRuntime.ModelOps.acquiredTarget pending m' with
      | error failure =>
        simp only [acquired] at ran
        exact ih pend (cleanup_ok mach') ran
      | ok pending' =>
        simp only [acquired] at ran
        have pend' := acquiredTarget_ok pend mach' acquired
        cases stop : m'.stopped.isSome with
        | true =>
          simp only [stop, ↓reduceIte, Except.ok.injEq] at ran
          subst ran
          exact ⟨pend', mach'⟩
        | false =>
          simp only [stop, Bool.false_eq_true, ↓reduceIte] at ran
          cases advanced : DevRuntime.ModelOps.advanceEvaluation pending' m' with
          | error trap => simp only [advanced, reduceCtorEq] at ran
          | ok triple =>
            obtain ⟨p, m, more⟩ := triple
            obtain ⟨pend'', mach''⟩ := advanceEvaluation_ok pend' mach' advanced
            cases more with
            | true =>
              simp only [advanced] at ran
              exact ih pend'' mach'' ran
            | false =>
              simp only [advanced, Except.ok.injEq] at ran
              subst ran
              exact final_inv pend'' mach''

/-- G4 model layer, one resumption: every response state satisfies `ModelInv`. -/
theorem resume_inv (laws : MachineLaws) {state : DevRuntime.State}
    {pending : DevRuntime.Deferred} {machine : ModelIO.Machine} {r : DevRuntime.Response}
    (view : ViewInv (stateView state)) (pend : PendingOK (stateView state) pending)
    (mach : MachineOK machine)
    (ran : DevRuntime.ModelOps.resume state pending machine = .ok r) : ModelInv r.state := by
  unfold DevRuntime.ModelOps.resume at ran
  have pend0 : PendingOK (stateView state) { pending with noNormalHeader := false } :=
    ⟨pend.target, pend.config, pend.mixed, pend.quiet, pend.evaluating⟩
  cases seg : DevRuntime.ModelOps.segment state pending machine with
  | error trap => simp only [seg, reduceCtorEq] at ran
  | ok s =>
    simp only [seg] at ran
    have segOk := runSegment_inv laws view (DevRuntime.ModelOps.segmentFuel pending) pend0 mach
      seg
    cases s with
    | paused paused m =>
      dsimp only at ran
      obtain ⟨pausedOk, mach'⟩ := segOk
      exact pausedReply_inv (pending := { paused with noNormalHeader := pending.noNormalHeader })
        view ⟨pausedOk.target, pausedOk.config, pausedOk.mixed, pausedOk.quiet, pausedOk.evaluating⟩
        mach' ran
    | final response =>
      dsimp only at ran
      split at ran
      · cases ran
      · cases ran
        exact segOk

/-- A driven operation (init, open/recover, close): its target response's state seeds the
pending; the machine takes the configured sources. -/
theorem drive_inv (laws : MachineLaws) {state : DevRuntime.State} {target r : DevRuntime.Response}
    {machine : ModelIO.Machine} {request : Fvapi.Json.Value} {tickets : List String}
    (view : ViewInv (stateView state)) (targetView : ViewInv (stateView target.state))
    (targetConfig : ConfigOpt target.state.config)
    (targetOp : textAt target.header "op" ∈ ["batch", "drain"] →
      TargetOK (stateView state) (stateView target.state))
    (mach : MachineOK machine)
    (ran : DevRuntime.ModelOps.drive state target machine request tickets = .ok r) :
    ModelInv r.state := by
  unfold DevRuntime.ModelOps.drive at ran
  apply resume_inv laws view ?pend ?mach ran
  case pend =>
    exact ⟨targetView, targetConfig, targetOp, fun _ => rfl, fun _ found => nomatch found⟩
  case mach =>
    split <;> (try apply program_ok) <;> split
    · exact mach
    · exact sources_ok mach (targetConfig _ ‹_›)
    · exact mach
    · exact sources_ok mach (targetConfig _ ‹_›)

theorem evaluationStart_ok {state : DevRuntime.State}
    {program : EntropyDemand (Except DevRuntime.Trap DevRuntime.Evaluated)}
    {purpose : ModelIO.EntropyPurpose} {request : Fvapi.Json.Value} {operation : String}
    {tickets : List String} {noNormal : Bool} {pending : DevRuntime.Deferred}
    {machine : ModelIO.Machine} (inv : ModelInv state)
    (prog : ProgramOK (stateView state) program)
    (notOpen : textAt request "op" ∉ ["init", "open", "recover"])
    (ran : DevRuntime.ModelOps.evaluationStart state program purpose request operation tickets
      noNormal = .ok (pending, machine)) :
    PendingOK (stateView state) pending ∧ MachineOK machine := by
  unfold DevRuntime.ModelOps.evaluationStart at ran
  cases configIs : state.config with
  | none =>
    simp only [configIs, throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at ran
  | some config =>
    cases modelIs : state.model with
    | none =>
      simp only [configIs, modelIs, throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at ran
    | some m =>
      simp only [configIs, modelIs, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ran
      obtain ⟨rfl, rfl⟩ := ran
      have cfg := inv.config config configIs
      refine ⟨⟨inv.view, inv.config, fun _ => targetOK_same inv.view,
        fun op => absurd op notOpen, ?_⟩, ?_⟩
      · intro e found
        cases found
        exact ⟨rfl, prog⟩
      · exact ⟨cfg.ids, cfg.cursors, cfg.temporaries, cfg.instances,
          fun _ found => (by cases found), fun _ found => (by cases found),
          fun _ found => (by cases found), fun _ found => (by cases found),
          (inv.machine _ modelIs).persistence⟩

/-- An evaluated operation (batch, drain, page/read): `ModelInv` kept when its program is
`ProgramOK` against the state and its request is no init/open/recover. -/
theorem driveEvaluation_inv (laws : MachineLaws) {state : DevRuntime.State}
    {program : EntropyDemand (Except DevRuntime.Trap DevRuntime.Evaluated)}
    {purpose : ModelIO.EntropyPurpose} {request : Fvapi.Json.Value} {operation : String}
    {tickets : List String} {noNormal : Bool} {r : DevRuntime.Response} (inv : ModelInv state)
    (prog : ProgramOK (stateView state) program)
    (notOpen : textAt request "op" ∉ ["init", "open", "recover"])
    (ran : DevRuntime.ModelOps.driveEvaluation state program purpose request operation tickets
      noNormal = .ok r) : ModelInv r.state := by
  unfold DevRuntime.ModelOps.driveEvaluation at ran
  obtain ⟨⟨pending, machine⟩, started, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
  obtain ⟨pend, mach⟩ := evaluationStart_ok inv prog notOpen started
  exact resume_inv laws inv.view pend mach ran

end Ops

section Startup

/-- A successful startup opens a reviewed-valid state: the generation payload is admissible (the
cache exposes admissible records alone), so its genesis is valid and the replay keeps validity
(`replay_reviewed`). -/
theorem startup_valid {hash : Hash} {limits : Limits} {current : Bytes}
    {objects : ObjectObservations} {sealed : SealedRoot} {reads : List ObjectKey}
    (opened : startup hash limits current objects = (.ok sealed, reads)) :
    (FvapiSpec.StoreModel.toState sealed.state).Valid := by
  unfold startup at opened
  rcases decoded : decodeCurrent current with error | value
  · rw [decoded] at opened
    simp at opened
  rw [decoded] at opened
  dsimp only at opened
  rcases after : Startup.afterCurrent hash limits value objects with ⟨result, vreads, checked⟩
  rw [after] at opened
  simp only [Prod.mk.injEq] at opened
  obtain ⟨rfl, rfl⟩ := opened
  unfold Startup.afterCurrent at after
  rcases chosen : objectRefOf (field value "generation") with _ | ref
  · simp [chosen, Fvapi.Store.Startup.graph] at after
  rcases ref with blobRef | root
  · simp [chosen, Fvapi.Store.Startup.graph] at after
  rcases visit : visitList hash objects [] [.record root] with ⟨loaded, visitReads⟩
  simp only [chosen, visit] at after
  rcases loaded with error | cache
  · simp at after
  rcases record : (cacheWorld cache).records root with _ | generation
  · simp [record, Fvapi.Store.Startup.graph] at after
  simp only [record] at after
  by_cases numbers : numberAt value "number" = numberAt generation "number"
  case neg => simp [numbers] at after
  simp only [numbers, ne_eq, not_true_eq_false, ↓reduceIte, Prod.mk.injEq] at after
  obtain ⟨recon, -, -⟩ := after
  have admissible := FvapiProof.Store.Formats.cache_world_payload_valid cache root generation
    record
  rw [FvapiProof.Store.F2Startup.current_root_kind decoded chosen] at admissible
  have spec := (FvapiProof.Store.Formats.payload_admissible .generation generation).mp admissible
  exact (FvapiProof.Store.StartupSound.replay_reviewed
    (FvapiProof.Store.StartupSound.reconstruct_ok recon)
    (FvapiProof.Store.StartupIdentity.generation_identity generation spec)).2

/-- Every root a successful startup opens satisfies the writer invariant. -/
theorem startup_rootInv {limits : Limits} {current : Bytes} {objects : ObjectObservations}
    {sealed : SealedRoot} {reads : List ObjectKey}
    (opened : startup sha256 limits current objects = (.ok sealed, reads)) : RootInv sealed :=
  startup_inv opened (startup_valid opened)

end Startup

section Capture

theorem throw_ne_ok {ε α : Type} {e : ε} {a : α} : (throw e : Except ε α) ≠ .ok a := by
  intro thrown
  cases thrown

/-- The shipped capture step on an object key: it succeeds only for a key the acquisition has not
acquired, and then = the plain insert of the bytes read into the `selected` descriptor's buffer
(startup freshness, `StartupStep.Sound`). -/
theorem capture_ok {machine m' : ModelIO.Machine} {key : ObjectKey}
    (ran : Fvapi.Store.ModelIO.action machine (.captureObject key) = .ok m') :
    ∃ (found : ModelIO.Description) (bytes : Bytes) (a : ModelIO.Acquisition),
      Fvapi.Store.ModelIO.description machine "selected" = .ok found ∧
      (machine.readBuffers.find? fun item => item.1 == found.id).map Prod.snd = some bytes ∧
      machine.acquisition = some a ∧ a.index.contains key = false ∧
      m' = { machine with acquisition := some { a with
        index := a.index.insert key (.bytes bytes) } } := by
  unfold Fvapi.Store.ModelIO.action at ran
  exits
  all_goals first
    | (simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at ran; done)
    | exact (throw_ne_ok ‹_›).elim
    | (simp only [pure, Except.pure, Except.ok.injEq] at ran
       subst ran
       exact ⟨_, _, _, ‹_›, ‹_›, ‹_›, by simpa using ‹¬_›, rfl⟩)

/-- A second capture of an acquired key is the internal diagnostic `model_startup_recapture`
(at cf2d811 the step overwrote the earlier observation and succeeded). -/
theorem capture_repeat {machine : ModelIO.Machine} {key : ObjectKey}
    {a : ModelIO.Acquisition} {found : ModelIO.Description} {bytes : Bytes}
    (described : Fvapi.Store.ModelIO.description machine "selected" = .ok found)
    (buffered : (machine.readBuffers.find? fun item => item.1 == found.id).map Prod.snd =
      some bytes)
    (acquired : machine.acquisition = some a) (present : a.index.contains key = true) :
    Fvapi.Store.ModelIO.action machine (.captureObject key) =
      .error (.diagnostic "model_startup_recapture" machine) := by
  unfold Fvapi.Store.ModelIO.action
  dsimp only
  simp only [described, pure_bind, buffered, acquired, present]
  rfl

end Capture

#print axioms evaluation_leaf
#print axioms advanceEvaluation_publication
#print axioms resume_inv
#print axioms drive_inv
#print axioms driveEvaluation_inv
#print axioms startup_valid
#print axioms startup_rootInv
#print axioms capture_ok
#print axioms capture_repeat

end FvapiProof.Store.G4Model
