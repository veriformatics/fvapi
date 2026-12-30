import FvapiProof.Store.G4Machine
import FvapiProof.Store.N22Fixture

open private Fvapi.Store.DevConfig.tape Fvapi.Store.DevConfig.entropySchema from
  Fvapi.Store.DevConfig open private Fvapi.Store.DevRuntime.evaluatedBatch
  Fvapi.Store.DevRuntime.batchEvaluation Fvapi.Store.DevRuntime.success
  Fvapi.Store.DevRuntime.renderOutcome Fvapi.Store.DevRuntime.stoppedOutcomes
  Fvapi.Store.DevRuntime.failure Fvapi.Store.DevRuntime.invalid Fvapi.Store.DevRuntime.checked
  Fvapi.Store.DevRuntime.operationSchema Fvapi.Store.DevRuntime.clockSchema
  Fvapi.Store.DevRuntime.configure Fvapi.Store.DevRuntime.clock Fvapi.Store.DevRuntime.importFixture
  Fvapi.Store.DevRuntime.enqueue Fvapi.Store.DevRuntime.ticketOperation
  Fvapi.Store.DevRuntime.lazyPage Fvapi.Store.DevRuntime.diagnosticRelease
  Fvapi.Store.DevRuntime.observe Fvapi.Store.DevRuntime.observeWith Fvapi.Store.DevRuntime.stage
  Fvapi.Store.DevRuntime.exportAnswer Fvapi.Store.DevRuntime.noBlobs
  Fvapi.Store.DevRuntime.pageOperation Fvapi.Store.DevRuntime.modelBatch
  Fvapi.Store.DevRuntime.modelDrainPrefix Fvapi.Store.DevRuntime.readOperation
  Fvapi.Store.DevRuntime.settleDrain Fvapi.Store.DevRuntime.drain Fvapi.Store.DevRuntime.initStore
  Fvapi.Store.DevRuntime.openStore Fvapi.Store.DevRuntime.initSchema
  Fvapi.Store.DevRuntime.closeQueue Fvapi.Store.DevRuntime.closeStore
  Fvapi.Store.DevRuntime.dispatchOperation from Fvapi.Store.DevRuntime

/-! Store walks G4 (driver transport), layer 2, model backend: the driver configuration the
model serves entropy from is valid (`configure`'s decoder ⇒ `ConfigOK`), and every model
`dispatch` step keeps `ModelInv`. -/
namespace FvapiProof.Store.G4ModelDriver

open Fvapi.Store FvapiProof.Store.G4Step FvapiProof.Store.G4Driver FvapiProof.Store.G4Model
  FvapiProof.Store.G4Machine
open FvapiProof.Store.WriterInstalled (Installed genesis_installed)

/-- The hash of the world this file speaks about. -/
local notation "hash" => ModelIO.World.hash ModelTables.Tables

set_option hygiene false in
/-- Closes one model exit: a throw, or a reply whose state keeps `base`'s view, configuration,
machine + pause. -/
local macro "mclose " base:term : tactic => `(tactic| (
  first
    | exact (throw_ne_ok ran).elim
    | exact (throw_ne_ok ‹_›).elim
    | (simp only [pure, Except.pure, Except.ok.injEq] at ran
       subst ran
       first
         | exact $base
         | exact modelInv_congr $base rfl rfl rfl rfl rfl rfl rfl)))

section Config

/-- A strict record names only its fields. -/
theorem member_field {fields : List Field} {v : Fvapi.Json.Value} {name : String}
    {c : Fvapi.Json.Value} (shape : Denotes (.record fields) v) (found : member v name = some c) :
    name ∈ fields.map Prod.fst := by
  cases v with
  | null | bool _ | int _ | str _ | arr _ => cases shape
  | obj ms =>
    simp only [member, Option.map_eq_some_iff] at found
    obtain ⟨kv, at_, _⟩ := found
    have named := List.find?_some at_
    have listed := List.mem_of_find?_eq_some at_
    have same : kv.1 = name := by simpa using named
    rw [← same]
    exact shape.2.1 kv listed

/-- One configured entropy entry decodes to a 32-hex candidate or `unavailable`. -/
theorem tape_valid {values : List Fvapi.Json.Value} {tape : List Entropy}
    (shape : ∀ v ∈ values, Denotes (.union [.record [required "bytes" (atom .id128)],
      .record [required "error" (literal "entropy_unavailable")]]) v)
    (ran : Fvapi.Store.DevConfig.tape values = .ok tape) : TapeValid tape := by
  unfold Fvapi.Store.DevConfig.tape at ran
  induction values generalizing tape with
  | nil =>
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at ran
    subst ran
    exact tapeValid_nil
  | cons v rest ih =>
    rw [List.mapM_cons] at ran
    obtain ⟨e, eIs, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
    obtain ⟨es, esIs, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
    simp only [pure, Except.pure, Except.ok.injEq] at ran
    subst ran
    refine tapeValid_cons ?_ (ih (fun w hw => shape w (List.mem_cons_of_mem _ hw)) esIs)
    have vShape := shape v List.mem_cons_self
    split at eIs
    · rename_i bytes bytesAt _
      simp only [Except.ok.injEq] at eIs
      subst eIs
      rcases vShape with first | second | none
      · obtain ⟨c, cAt, cDen⟩ := required_member first List.mem_cons_self
        rw [bytesAt] at cAt
        cases cAt
        exact cDen
      · exact absurd (member_field second bytesAt) (by decide)
      · exact none.elim
    · simp only [Except.ok.injEq] at eIs
      subst eIs
      trivial
    · cases eIs

theorem clock_bound {value : Fvapi.Json.Value} (shape : Denotes DevConfig.schema value) :
    numberAt value "clock_ms" ≤ maxNumber := by
  obtain ⟨c, cAt, cDen⟩ := required_member (name := "clock_ms") (schema := atom .number) shape
    (List.Mem.tail _ (List.Mem.head _))
  cases c with
  | int n =>
    simp only [numberAt, cAt]
    have bounds : 0 ≤ n ∧ n ≤ maxNumber := cDen
    omega
  | _ => cases cDen

theorem entries {value : Fvapi.Json.Value} (shape : Denotes DevConfig.schema value)
    {name : String} (named : name ∈ ["ids", "cursors", "temporaries", "instances"]) :
    ∀ v ∈ arrayAt (field value "entropy") name,
      Denotes (.union [.record [required "bytes" (atom .id128)],
        .record [required "error" (literal "entropy_unavailable")]]) v := by
  obtain ⟨ent, entAt, entDen⟩ := required_member (name := "entropy") shape
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
  have fieldIs : field value "entropy" = ent := by simp only [field, entAt, Option.getD_some]
  rw [fieldIs]
  obtain ⟨arr, arrAt, arrDen⟩ := required_member (name := name)
    (schema := Fvapi.Store.DevConfig.entropySchema) entDen (List.mem_map.mpr ⟨name, named, rfl⟩)
  cases arr with
  | arr xs =>
    simp only [arrayAt, arrAt]
    exact arrDen.2.2
  | _ => cases arrDen

set_option backward.split false in
/-- `configure`'s decoder admits a configuration whose clock + entropy sources are valid. -/
theorem decode_ok {value : Fvapi.Json.Value} {config : DevConfig.Config}
    (ran : DevConfig.decode value = .ok config) : ConfigOK config := by
  unfold DevConfig.decode at ran
  exits
  all_goals first
    | exact (throw_ne_ok ran).elim
    | exact (throw_ne_ok ‹_›).elim
    | (simp only [pure, Except.pure, Except.ok.injEq] at ran
       subst ran
       have shape : Denotes DevConfig.schema value :=
         Classical.not_not.mp ‹¬¬Denotes DevConfig.schema value›
       exact ⟨clock_bound shape,
         tape_valid (entries shape (name := "ids") (by decide)) ‹_›,
         tape_valid (entries shape (name := "cursors") (by decide)) ‹_›,
         tape_valid (entries shape (name := "temporaries") (by decide)) ‹_›,
         tape_valid (entries shape (name := "instances") (by decide)) ‹_›⟩)

end Config

section Programs

theorem error_op (op : String) (e : RuntimeError) :
    textAt (DevRender.error op e) "op" = op := by
  simp [DevRender.error, textAt, FvapiProof.Store.StartupProject.member_object]

/-- The evaluated batch target keeps the evaluation state's configuration. -/
theorem evaluation_config {st : DevRuntime.State} {config : DevConfig.Config}
    {root : SealedRoot} {commands : List Fvapi.Json.Value} {operation : String}
    {tickets : List String} {tape rest : List Entropy} {ev : DevRuntime.Evaluated}
    (ran : (Fvapi.Store.DevRuntime.batchEvaluation st config root commands operation
      tickets).run tape = (.ok ev, rest)) : ev.target.config = st.config := by
  unfold Fvapi.Store.DevRuntime.batchEvaluation at ran
  rw [run_map] at ran
  simp only [Prod.mk.injEq] at ran
  obtain ⟨ran, -⟩ := ran
  obtain ⟨prepared, -, ran⟩ := run_ok ran
  unfold Fvapi.Store.DevRuntime.evaluatedBatch at ran
  exits
  all_goals first
    | exact (throw_ne_ok ran).elim
    | exact (throw_ne_ok ‹_›).elim
    | (simp only [pure, Except.pure, Except.ok.injEq] at ran
       subst ran
       rfl)

/-- The model batch program (`modelBatch`, `modelDrainPrefix`) is `ProgramOK` against an opened
base with a valid configuration (`evaluation_leaf`). -/
theorem batch_program_ok (shape : FvapiSpec.Store.Formats.HashShape hash)
    {st : DevRuntime.State} {config : DevConfig.Config} {root : SealedRoot}
    {commands : List Fvapi.Json.Value} {operation : String} {tickets : List String}
    (view : ViewInv (stateView st)) (opened : st.opened = true) (rootIs : st.root = some root)
    (cfg : ConfigOK config) (stConfig : st.config = some config) :
    ProgramOK (stateView st)
      (Fvapi.Store.DevRuntime.batchEvaluation st config root commands operation tickets) := by
  intro tape rest ev tapeOk ran
  obtain ⟨target, published⟩ := evaluation_leaf shape view opened rootIs ⟨cfg.clock, cfg.ids⟩
    ⟨cfg.clock, tapeOk⟩ ran
  refine ⟨target.inv, ?_, fun _ => target, published⟩
  rw [evaluation_config ran, stConfig]
  intro c found
  cases found
  exact cfg

/-- A read program (`pageOperation`): every leaf keeps the base view + configuration, answers a
non-batch operation and publishes nothing. -/
theorem page_program_ok {α : Type} {st : DevRuntime.State} {operation : String}
    {program : EntropyDemand α} {g : α → Except DevRuntime.Trap DevRuntime.Evaluated}
    (view : ViewInv (stateView st)) (config : ConfigOpt st.config)
    (leaf : ∀ a ev, g a = .ok ev → savedView ev.target = stateView st ∧
      ev.target.config = st.config ∧ textAt ev.header "op" = operation ∧ ev.publication = none)
    (notMixed : operation ∉ ["batch", "drain"]) :
    ProgramOK (stateView st) (program.map g) := by
  intro tape rest ev _ ran
  rw [run_map] at ran
  simp only [Prod.mk.injEq] at ran
  obtain ⟨same, configIs, opIs, quiet⟩ := leaf _ ev ran.1
  refine ⟨same ▸ view, ?_, fun mixed => absurd (opIs ▸ mixed) notMixed, fun pub _ found _ =>
    nomatch quiet.symm.trans found⟩
  rw [configIs]
  exact config

end Programs

section Frame

theorem modelInv_congr {st st' : DevRuntime.State} (inv : ModelInv st)
    (root : st'.root = st.root) (founder : st'.founder = st.founder)
    (staged : st'.staged = st.staged) (opened : st'.opened = st.opened)
    (config : st'.config = st.config) (model : st'.model = st.model)
    (pending : st'.pending = st.pending) : ModelInv st' := by
  have view : stateView st' = stateView st := by
    unfold stateView
    rw [root, founder, staged, opened]
  constructor
  · rw [view]
    exact inv.view
  · rw [config]
    exact inv.config
  · intro m found
    rw [model] at found
    exact inv.machine m found
  · intro p found
    rw [pending] at found
    rw [view]
    exact inv.pending p found
  · intro rootSome
    rw [root] at rootSome
    rw [model]
    exact inv.rootModel rootSome


theorem enqueue_minv {st : DevRuntime.State} {config : DevConfig.Config} {root : SealedRoot}
    {header : Fvapi.Json.Value} {r : DevRuntime.Response} (inv : ModelInv st)
    (ran : Fvapi.Store.DevRuntime.enqueue st config root header = .ok r) : ModelInv r.state := by
  unfold Fvapi.Store.DevRuntime.enqueue at ran
  exits
  all_goals mclose inv

theorem ticketOperation_minv {st : DevRuntime.State} {operation : String}
    {header : Fvapi.Json.Value} {r : DevRuntime.Response} (inv : ModelInv st)
    (ran : Fvapi.Store.DevRuntime.ticketOperation st operation header = .ok r) :
    ModelInv r.state := by
  unfold Fvapi.Store.DevRuntime.ticketOperation at ran
  exits
  all_goals mclose inv

/-- SW-N26b w1: a lazy page changes the held transfer alone. -/
theorem lazyPage_minv {st : DevRuntime.State} {transfer : DevTransfer.Transfer}
    {source : DevTransfer.ObsSource} {index : Nat} {sect : DevTransfer.Section} {position : Nat}
    {r : DevRuntime.Response} (inv : ModelInv st)
    (ran : Fvapi.Store.DevRuntime.lazyPage st transfer source index sect position = .ok r) :
    ModelInv r.state := by
  unfold Fvapi.Store.DevRuntime.lazyPage at ran
  exits
  all_goals mclose inv

theorem diagnosticPage_minv {st : DevRuntime.State} {transfer : DevTransfer.Transfer}
    {header : Fvapi.Json.Value} {r : DevRuntime.Response} (inv : ModelInv st)
    (ran : Fvapi.Store.DevRuntime.diagnosticPage st transfer header = .ok r) :
    ModelInv r.state := by
  unfold Fvapi.Store.DevRuntime.diagnosticPage at ran
  exits
  all_goals first
    | mclose inv
    | exact lazyPage_minv inv ran
    | (simp only [pure, Except.pure, Except.ok.injEq] at ran
       subst ran
       exact lazyPage_minv inv ‹_›)

theorem diagnosticRelease_minv {st : DevRuntime.State} {transfer : DevTransfer.Transfer}
    {header : Fvapi.Json.Value} {r : DevRuntime.Response} (inv : ModelInv st)
    (ran : Fvapi.Store.DevRuntime.diagnosticRelease st transfer header = .ok r) :
    ModelInv r.state := by
  unfold Fvapi.Store.DevRuntime.diagnosticRelease at ran
  exits
  all_goals mclose inv

theorem startObservation_minv {st : DevRuntime.State} {request : Fvapi.Json.Value}
    {machine : Option ModelIO.Machine} {acknowledgments : Hist Acknowledgment}
    {accepted : List String} {byteLimit : Nat} {stopId : Option Nat}
    {wrap : Fvapi.Json.Value → Fvapi.Json.Value} {s' : DevRuntime.State}
    {start : Fvapi.Json.Value} (inv : ModelInv st)
    (ran : DevRuntime.startObservation st request machine acknowledgments accepted byteLimit
      stopId wrap = .ok (s', start)) : ModelInv s' := by
  unfold DevRuntime.startObservation at ran
  exits
  all_goals first
    | exact (throw_ne_ok ran).elim
    | exact (throw_ne_ok ‹_›).elim
    | (simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ran
       obtain ⟨rfl, -⟩ := ran
       exact modelInv_congr inv rfl rfl rfl rfl rfl rfl rfl)

theorem exportResponse_minv {st : DevRuntime.State} {header : Fvapi.Json.Value}
    {nodes : List FixtureNode} {acknowledgments : Hist Acknowledgment}
    {snapshot : Fvapi.Json.Value} {stopId : Option Nat}
    {wrap : Fvapi.Json.Value → Fvapi.Json.Value} {r : DevRuntime.Response} (inv : ModelInv st)
    (ran : DevRuntime.ModelOps.exportResponse st header nodes acknowledgments snapshot stopId wrap =
      .ok r) : ModelInv r.state := by
  unfold DevRuntime.ModelOps.exportResponse at ran
  exits
  all_goals mclose inv

theorem pausedExport_minv {st : DevRuntime.State} {header : Fvapi.Json.Value}
    {r : DevRuntime.Response} (inv : ModelInv st)
    (ran : DevRuntime.ModelOps.pausedExport st header = .ok r) : ModelInv r.state := by
  unfold DevRuntime.ModelOps.pausedExport at ran
  exits
  all_goals first
    | mclose inv
    | exact exportResponse_minv inv ran

/-- `stage` grows the staged data; refused while an operation is paused (dispatch). -/
theorem stage_minv {st : DevRuntime.State} {header : Fvapi.Json.Value}
    {attachments : List DevProtocol.Attachment} {r : DevRuntime.Response} (inv : ModelInv st)
    (quiet : st.pending = none)
    (ran : Fvapi.Store.DevRuntime.stage st header attachments = .ok r) : ModelInv r.state := by
  have grown : ∀ {st' : DevRuntime.State}, st'.root = st.root → st'.founder = st.founder →
      st'.opened = st.opened → st'.config = st.config → st'.model = st.model →
      st'.pending = st.pending → DataGrows st.staged st'.staged → ModelInv st' := by
    intro st' root founder opened config model pending grows
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · intro r found
      rw [show (stateView st').root = st.root from root] at found
      exact inv.view.roots r found
    · intro isOpen
      have baseOpen : st.opened = true := by
        rw [← opened]
        exact isOpen
      rw [show (stateView st').root = st.root from root]
      exact inv.view.present baseOpen
    · intro isOpen r found
      rw [show (stateView st').root = st.root from root] at found
      have baseOpen : st.opened = true := by
        rw [← opened]
        exact isOpen
      obtain ⟨founderIs, rootGrows⟩ := inv.view.ready baseOpen r found
      exact ⟨founder.trans founderIs, dataGrows_trans rootGrows grows⟩
    · rw [config]
      exact inv.config
    · intro m found
      rw [model] at found
      exact inv.machine m found
    · intro p found
      rw [pending, quiet] at found
      cases found
    · intro rootSome
      rw [root] at rootSome
      rw [model]
      exact inv.rootModel rootSome
  unfold Fvapi.Store.DevRuntime.stage at ran
  exits
  all_goals first
    | mclose inv
    | (simp only [pure, Except.pure, Except.ok.injEq] at ran
       subst ran
       first
         | exact grown rfl rfl rfl rfl rfl rfl (putBlob_grows ‹_›)
         | exact grown rfl rfl rfl rfl rfl rfl (putRecord_grows ‹_›))

end Frame

section Machines

theorem fresh_ok {events bytes windows : Nat} {temporaries : List Entropy}
    (valid : TapeValid temporaries) : MachineOK (ModelIO.fresh events bytes windows temporaries) :=
  ⟨tapeValid_nil, tapeValid_nil, valid, tapeValid_nil, fun _ found => (by cases found),
    fun _ found => (by cases found), fun _ found => (by cases found),
    fun _ found => (by cases found), FvapiProof.Store.N22Unique.fresh_runtime⟩

theorem acknowledge_ok {m : ModelIO.Machine} (ok : MachineOK m) :
    MachineOK (ModelIO.acknowledgeEpoch m) :=
  ⟨ok.ids, ok.cursors, ok.temporaries, ok.instances, ok.lastFact, ok.entropyActive,
    ok.openedRoot, ok.acquisition, ok.persistence⟩

/-- The crash-installed machine: decoded on the projection, frozen list install, re-keyed. -/
theorem install_ok {m : ModelIO.Machine} {image : Image} {header : Fvapi.Json.Value}
    {attachments : List DevProtocol.Attachment} (ok : MachineOK m)
    (decoded : DevCrash.decode m.persistence.project header attachments = .ok image) :
    MachineOK ((DevCrash.install (m.map ModelTables.Tables.project) image).map
      ModelTables.Tables.ofPersistence) :=
  ⟨ok.ids, ok.cursors, ok.temporaries, ok.instances, fun _ found => (by cases found),
    fun _ found => (by cases found), fun _ found => (by cases found),
    fun _ found => (by cases found),
    FvapiProof.Store.N22Crash.crash_runtime m.persistence.wf ok.persistence decoded _⟩

/-- The configured machine (`configure`): the configuration's entropy sources + limits. -/
theorem configured_ok {m : ModelIO.Machine} {c : DevConfig.Config} (ok : MachineOK m)
    (cfg : ConfigOK c) : MachineOK { m with
      temporaries := c.temporaries
      ids := c.ids
      cursors := c.cursors
      instances := c.instances
      eventLimit := c.observationEvents
      byteLimit := c.observationBytes
      windowLimit := c.observationWindows } :=
  ⟨cfg.ids, cfg.cursors, cfg.temporaries, cfg.instances, ok.lastFact, ok.entropyActive,
    ok.openedRoot, ok.acquisition, ok.persistence⟩

/-- A machine slot an operation fills: the held machine, else a fresh one. -/
theorem held_ok {st : DevRuntime.State} {c : DevConfig.Config} (inv : ModelInv st)
    (cfg : ConfigOK c) {events bytes windows : Nat} :
    MachineOK (st.model.getD (ModelIO.fresh events bytes windows c.temporaries)) := by
  cases modelIs : st.model with
  | none => exact fresh_ok cfg.temporaries
  | some m => exact inv.machine m modelIs

/-- A state differing in its model machine alone (a `MachineOK` one). -/
theorem modelInv_setModel {st st' : DevRuntime.State} {m : ModelIO.Machine} (inv : ModelInv st)
    (model : st'.model = some m) (ok : MachineOK m) (root : st'.root = st.root)
    (founder : st'.founder = st.founder) (staged : st'.staged = st.staged)
    (opened : st'.opened = st.opened) (config : st'.config = st.config)
    (pending : st'.pending = st.pending) : ModelInv st' := by
  have view : stateView st' = stateView st := by
    unfold stateView
    rw [root, founder, staged, opened]
  constructor
  · rw [view]
    exact inv.view
  · rw [config]
    exact inv.config
  · intro m' found
    rw [model] at found
    cases found
    exact ok
  · intro p found
    rw [pending] at found
    rw [view]
    exact inv.pending p found
  · intro _
    rw [model]
    rfl

theorem observe_minv {st : DevRuntime.State} {config : DevConfig.Config}
    {header : Fvapi.Json.Value} {r : DevRuntime.Response} (inv : ModelInv st)
    (cfgIs : st.config = some config)
    (ran : Fvapi.Store.DevRuntime.observe .model st config header = .ok r) :
    ModelInv r.state := by
  have cfg := inv.config config cfgIs
  have ran := FvapiProof.Store.G4Driver.observe_seam ran
  unfold Fvapi.Store.DevRuntime.observeWith at ran
  exits
  all_goals first
    | mclose inv
    | (simp only [pure, Except.pure, Except.ok.injEq] at ran
       subst ran
       exact startObservation_minv (st := { st with model := some _ })
         (modelInv_setModel inv rfl (held_ok inv cfg) rfl rfl rfl rfl rfl rfl) ‹_›)

theorem acquisition_ok {m : ModelIO.Machine} {paths : List String} (ok : MachineOK m) :
    MachineOK (ModelWriter.exportAcquisition m paths) :=
  start_ok (frame_ok ok rfl rfl rfl rfl rfl rfl rfl rfl ok.persistence)

end Machines

section Settings

open private Fvapi.Store.DevRuntime.ModelOps.ok from Fvapi.Store.DevModel

theorem clock_header_bound {header : Fvapi.Json.Value}
    (okIs : Fvapi.Store.DevRuntime.checked Fvapi.Store.DevRuntime.clockSchema header = .ok true) :
    numberAt header "clock_ms" ≤ maxNumber := by
  have shape : Denotes Fvapi.Store.DevRuntime.clockSchema header := by
    unfold Fvapi.Store.DevRuntime.checked at okIs
    split at okIs
    · cases okIs
    · split at okIs
      · assumption
      · cases okIs
  obtain ⟨c, cAt, cDen⟩ := required_member (name := "clock_ms") (schema := atom .number) shape
    (List.Mem.tail _ (List.Mem.head _))
  cases c with
  | int n =>
    simp only [numberAt, cAt]
    have bounds : 0 ≤ n ∧ n ≤ maxNumber := cDen
    omega
  | _ => cases cDen

theorem exportResponse_minv' {st : DevRuntime.State} {header : Fvapi.Json.Value}
    {nodes : List FixtureNode} {acknowledgments : Hist Acknowledgment}
    {snapshot : Fvapi.Json.Value} {stopId : Option Nat} {r : DevRuntime.Response}
    (ran : DevRuntime.ModelOps.exportResponse st header nodes acknowledgments snapshot stopId =
      .ok r) (inv : ModelInv st) : ModelInv r.state :=
  exportResponse_minv inv ran

/-- `configure` (model): a decoded configuration (`decode_ok`) + the held machine re-sourced. -/
theorem configure_minv {st : DevRuntime.State} {header : Fvapi.Json.Value}
    {r : DevRuntime.Response} (inv : ModelInv st)
    (ran : Fvapi.Store.DevRuntime.configure .model st header = .ok r) : ModelInv r.state := by
  unfold Fvapi.Store.DevRuntime.configure at ran
  exits
  all_goals first
    | mclose inv
    | (simp only [pure, Except.pure, Except.ok.injEq] at ran
       subst ran
       have cfg := decode_ok ‹DevConfig.decode _ = .ok _›
       refine ⟨inv.view, ?_, ?_, inv.pending, ?_⟩
       · intro c found
         cases found
         exact ⟨cfg.clock, cfg.ids, cfg.cursors, cfg.temporaries, cfg.instances⟩
       · intro m found
         cases modelIs : st.model with
         | none =>
           rw [modelIs] at found
           cases found
         | some m0 =>
           rw [modelIs] at found
           cases found
           refine configured_ok ?_ cfg
           first
             | exact acknowledge_ok (inv.machine m0 modelIs)
             | exact inv.machine m0 modelIs
       · intro rootSome
         exact Option.isSome_map.trans (inv.rootModel rootSome))

theorem clock_minv {st : DevRuntime.State} {config : DevConfig.Config}
    {header : Fvapi.Json.Value} {r : DevRuntime.Response} (inv : ModelInv st)
    (cfgIs : st.config = some config)
    (ran : Fvapi.Store.DevRuntime.clock st config header = .ok r) : ModelInv r.state := by
  have cfg := inv.config config cfgIs
  unfold Fvapi.Store.DevRuntime.clock at ran
  obtain ⟨ok, okIs, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
  cases ok with
  | false =>
    simp only [Bool.false_eq_true, not_false_eq_true, ↓reduceIte] at ran
    mclose inv
  | true =>
    have bound := clock_header_bound okIs
    simp only [not_true_eq_false, ↓reduceIte] at ran
    exits
    all_goals first
      | mclose inv
      | (simp only [pure, Except.pure, Except.ok.injEq] at ran
         subst ran
         refine ⟨inv.view, ?_, inv.machine, inv.pending, inv.rootModel⟩
         intro c found
         cases found
         exact ⟨bound, cfg.ids, cfg.cursors, cfg.temporaries, cfg.instances⟩)

theorem importFixture_minv {st : DevRuntime.State} {config : DevConfig.Config}
    {frame : DevProtocol.Frame} {r : DevRuntime.Response} (inv : ModelInv st)
    (cfgIs : st.config = some config)
    (ran : Fvapi.Store.DevRuntime.importFixture .model st config frame = .ok r) :
    ModelInv r.state := by
  have cfg := inv.config config cfgIs
  unfold Fvapi.Store.DevRuntime.importFixture at ran
  exits
  all_goals first
    | mclose inv
    | (simp only [pure, Except.pure, Except.ok.injEq] at ran
       subst ran
       exact modelInv_setModel inv rfl
         (frame_ok (held_ok inv cfg (events := config.observationEvents)
           (bytes := config.observationBytes) (windows := config.observationWindows))
           rfl rfl rfl rfl rfl rfl rfl rfl
           (FvapiProof.Store.N22Fixture.import_runtime ‹DevFixture.decode _ _ _ = .ok _›).1)
         rfl rfl rfl rfl rfl rfl)

theorem installCut_minv {st : DevRuntime.State} {config : DevConfig.Config}
    {header : Fvapi.Json.Value} {r : DevRuntime.Response} (inv : ModelInv st)
    (cfgIs : st.config = some config)
    (ran : DevRuntime.ModelOps.installCut st config header = .ok r) : ModelInv r.state := by
  have cfg := inv.config config cfgIs
  unfold DevRuntime.ModelOps.installCut at ran
  exits
  all_goals first
    | mclose inv
    | (simp only [pure, Except.pure, Except.ok.injEq] at ran
       subst ran
       exact modelInv_setModel inv rfl (frame_ok (held_ok inv cfg) rfl rfl rfl rfl rfl rfl rfl rfl
         (held_ok inv cfg).persistence)
         rfl rfl rfl rfl rfl rfl)

theorem installFaults_minv {st : DevRuntime.State} {config : DevConfig.Config}
    {header : Fvapi.Json.Value} {r : DevRuntime.Response} (inv : ModelInv st)
    (cfgIs : st.config = some config)
    (ran : DevRuntime.ModelOps.installFaults st config header = .ok r) : ModelInv r.state := by
  have cfg := inv.config config cfgIs
  unfold DevRuntime.ModelOps.installFaults at ran
  exits
  all_goals first
    | mclose inv
    | (simp only [pure, Except.pure, Except.ok.injEq] at ran
       subst ran
       exact modelInv_setModel inv rfl (frame_ok (held_ok inv cfg) rfl rfl rfl rfl rfl rfl rfl rfl
         (held_ok inv cfg).persistence)
         rfl rfl rfl rfl rfl rfl)

/-- `crash`: the driver state resets (no root, closed) over the crash-installed machine. -/
theorem crashOperation_minv {st : DevRuntime.State} {frame : DevProtocol.Frame}
    {r : DevRuntime.Response} (inv : ModelInv st)
    (ran : DevRuntime.ModelOps.crashOperation st frame = .ok r) : ModelInv r.state := by
  unfold DevRuntime.ModelOps.crashOperation at ran
  exits
  all_goals first
    | mclose inv
    | (simp only [pure, Except.pure, Except.ok.injEq] at ran
       subst ran
       refine ⟨⟨fun _ found => (by cases found), fun isOpen => (by cases isOpen),
         fun isOpen => (by cases isOpen)⟩, inv.config, ?_, fun _ found => (by cases found),
         fun _ => rfl⟩
       intro m found
       cases found
       have same := FvapiProof.Store.N22Crash.crashPause_image ‹crashPause _ _ _ = .ok _›
       exact install_ok (inv.machine _ ‹_›) (by
         rw [same]
         exact ‹DevCrash.decode _ _ _ = .ok _›))

/-- An export's answer over the state its acquisition ended in. -/
theorem exportAnswer_minv {resp r : DevRuntime.Response} {root : SealedRoot}
    {nodes : List FixtureNode} {header : Fvapi.Json.Value}
    {wrap : Fvapi.Json.Value → Fvapi.Json.Value} (inv : ModelInv resp.state)
    (ran : Fvapi.Store.DevRuntime.exportAnswer resp root nodes header wrap = .ok r) :
    ModelInv r.state := by
  unfold Fvapi.Store.DevRuntime.exportAnswer at ran
  exits
  all_goals first
    | mclose inv
    | (simp only [pure, Except.pure, Except.ok.injEq] at ran
       subst ran
       exact inv)
    | exact exportResponse_minv inv ran

theorem finishExport_minv {image : ModelIO.Machine → List FixtureNode → List FixtureNode}
    {resp r : DevRuntime.Response} {header : Fvapi.Json.Value}
    {wrap : Fvapi.Json.Value → Fvapi.Json.Value} (inv : ModelInv resp.state)
    (ran : Fvapi.Store.DevRuntime.finishExport image wrap resp header = .ok r) :
    ModelInv r.state := by
  unfold Fvapi.Store.DevRuntime.finishExport at ran
  exits
  all_goals first
    | mclose inv
    | exact exportAnswer_minv inv ran

end Settings

section Evaluations

theorem drive_minv {state : DevRuntime.State} {target r : DevRuntime.Response}
    {machine : ModelIO.Machine} {request : Fvapi.Json.Value} {tickets : List String}
    (ran : DevRuntime.ModelOps.drive state target machine request tickets = .ok r)
    (view : ViewInv (stateView state)) (targetView : ViewInv (stateView target.state))
    (targetConfig : ConfigOpt target.state.config)
    (targetOp : textAt target.header "op" ∈ ["batch", "drain"] →
      TargetOK (stateView state) (stateView target.state))
    (mach : MachineOK machine) : ModelInv r.state :=
  drive_inv machineLaws view targetView targetConfig targetOp mach ran

theorem evaluate_minv {state : DevRuntime.State}
    {program : EntropyDemand (Except DevRuntime.Trap DevRuntime.Evaluated)}
    {purpose : ModelIO.EntropyPurpose} {request : Fvapi.Json.Value} {operation : String}
    {tickets : List String} {noNormal : Bool} {r : DevRuntime.Response}
    (ran : DevRuntime.ModelOps.driveEvaluation state program purpose request operation tickets
      noNormal = .ok r) (inv : ModelInv state) (prog : ProgramOK (stateView state) program)
    (notOpen : textAt request "op" ∉ ["init", "open", "recover"]) : ModelInv r.state :=
  driveEvaluation_inv machineLaws inv prog notOpen ran

theorem success_op (st : DevRuntime.State) (op : String) (v : Fvapi.Json.Value) :
    textAt (Fvapi.Store.DevRuntime.success st op v).header "op" = op :=
  ok_op op v

/-- Model export: its acquisition is driven like any operation's program (E-A72). -/
theorem exportFixture_minv {image : ModelIO.Machine → List FixtureNode → List FixtureNode}
    {st : DevRuntime.State} {root : SealedRoot}
    {header : Fvapi.Json.Value} {r : DevRuntime.Response} (inv : ModelInv st)
    (ran : Fvapi.Store.DevRuntime.exportFixture image st root header = .ok r) :
    ModelInv r.state := by
  unfold Fvapi.Store.DevRuntime.exportFixture at ran
  exits
  all_goals first
    | mclose inv
    | exact exportResponse_minv inv ran
    | (simp only [pure, Except.pure, Except.ok.injEq] at ran
       subst ran
       exact exportResponse_minv inv ‹_›)
    | exact exportAnswer_minv (drive_minv ‹_› inv.view inv.view inv.config
        (fun mixed => (by rw [success_op] at mixed; exact absurd mixed (by decide)))
        (acquisition_ok (inv.machine _ ‹_›))) ran

theorem opening_ok {m : ModelIO.Machine} {limits : Limits} (ok : MachineOK m) :
    MachineOK (ModelWriter.opening m limits) := by
  have started := start_ok (m := m) (program := []) ok
  unfold ModelWriter.opening
  exact ⟨started.ids, started.cursors, started.temporaries, started.instances,
    fun _ found => (by cases found), fun _ found => (by cases found),
    fun _ found => (by cases found), fun _ found => (by
      cases found
      intro s suspended
      cases suspended), started.persistence⟩

theorem pageOperation_minv {st : DevRuntime.State} {config : DevConfig.Config} {operation : String}
    {header : Fvapi.Json.Value} {continuing : Bool} {limit budget : Nat}
    {r : DevRuntime.Response} (inv : ModelInv st) (modelSome : st.model.isSome = true)
    (notOpen : textAt header "op" ∉ ["init", "open", "recover"])
    (notMixed : operation ∉ ["batch", "drain"])
    (ran : Fvapi.Store.DevRuntime.pageOperation st config operation header continuing limit budget =
      .ok r) : ModelInv r.state := by
  unfold Fvapi.Store.DevRuntime.pageOperation at ran
  simp only [modelSome, ↓reduceIte] at ran
  exits
  all_goals first
    | mclose inv
    | exact evaluate_minv ran inv
        (page_program_ok inv.view inv.config (fun a ev found => by
          cases a with
          | error e =>
            cases found
            exact ⟨rfl, rfl, error_op _ _, rfl⟩
          | ok p =>
            obtain ⟨reads, value⟩ := p
            cases found
            exact ⟨rfl, rfl, ok_op _ _, rfl⟩) notMixed) notOpen

set_option backward.split false in
/-- Reads on the model backend (a held root ⇒ a machine ⇒ the modeled page). -/
theorem readOperation_minv {st : DevRuntime.State} {config : DevConfig.Config}
    {root : SealedRoot} {operation : String} {header : Fvapi.Json.Value}
    {r : DevRuntime.Response} (inv : ModelInv st) (rootIs : st.root = some root)
    (notOpen : textAt header "op" ∉ ["init", "open", "recover"])
    (notMixed : operation ∉ ["batch", "drain"])
    (ran : Fvapi.Store.DevRuntime.readOperation st config root operation header = .ok r) :
    ModelInv r.state := by
  have modelSome : st.model.isSome = true := inv.rootModel (by rw [rootIs]; rfl)
  unfold Fvapi.Store.DevRuntime.readOperation at ran
  exits
  all_goals first
    | mclose inv
    | exact pageOperation_minv inv modelSome notOpen notMixed ran

theorem modelBatch_minv (shape : FvapiSpec.Store.Formats.HashShape hash)
    {st : DevRuntime.State} {config : DevConfig.Config} {root : SealedRoot}
    {header : Fvapi.Json.Value} {r : DevRuntime.Response} (inv : ModelInv st)
    (cfgIs : st.config = some config) (opened : st.opened = true) (rootIs : st.root = some root)
    (notOpen : textAt header "op" ∉ ["init", "open", "recover"])
    (ran : Fvapi.Store.DevRuntime.modelBatch st config root header = .ok r) :
    ModelInv r.state := by
  have cfg := inv.config config cfgIs
  unfold Fvapi.Store.DevRuntime.modelBatch at ran
  exits
  all_goals first
    | mclose inv
    | exact evaluate_minv ran inv (batch_program_ok shape inv.view opened rootIs cfg cfgIs)
        notOpen

theorem modelDrainPrefix_minv (shape : FvapiSpec.Store.Formats.HashShape hash)
    {config : DevConfig.Config} {root : SealedRoot} {request : Fvapi.Json.Value} (fuel : Nat) :
    ∀ {st : DevRuntime.State} {selected : List PendingTicket} {r : DevRuntime.Response},
      ModelInv st → st.config = some config → st.opened = true → st.root = some root →
      textAt request "op" ∉ ["init", "open", "recover"] →
      Fvapi.Store.DevRuntime.modelDrainPrefix fuel st config root request selected = .ok r →
      ModelInv r.state := by
  induction fuel with
  | zero =>
    intro st selected r _ _ _ _ _ ran
    simp only [Fvapi.Store.DevRuntime.modelDrainPrefix] at ran
    cases ran
  | succ fuel ih =>
    intro st selected r inv cfgIs opened rootIs notOpen ran
    have cfg := inv.config config cfgIs
    simp only [Fvapi.Store.DevRuntime.modelDrainPrefix] at ran
    exits
    all_goals first
      | mclose inv
      | exact evaluate_minv ran inv (batch_program_ok shape inv.view opened rootIs cfg cfgIs)
          notOpen
      | exact ih inv cfgIs opened rootIs notOpen ran

theorem settleDrain_minv {st : DevRuntime.State} {selected : List PendingTicket}
    {response r : DevRuntime.Response} (inv : ModelInv response.state)
    (ran : Fvapi.Store.DevRuntime.settleDrain st selected response = .ok r) :
    ModelInv r.state := by
  unfold Fvapi.Store.DevRuntime.settleDrain at ran
  exits
  all_goals mclose inv

/-- A model drain (persistent): poisoned ⇒ unavailable outcomes over the same state; else the
prefix evaluation (`modelDrainPrefix`). -/
theorem drain_minv (shape : FvapiSpec.Store.Formats.HashShape hash) {st : DevRuntime.State}
    {config : DevConfig.Config} {root : SealedRoot} {header : Fvapi.Json.Value}
    {request : Option Fvapi.Json.Value} {r : DevRuntime.Response} (inv : ModelInv st)
    (cfgIs : st.config = some config) (opened : st.opened = true) (rootIs : st.root = some root)
    (notOpen : textAt (request.getD header) "op" ∉ ["init", "open", "recover"])
    (ran : Fvapi.Store.DevRuntime.drain st config root header true request = .ok r) :
    ModelInv r.state := by
  unfold Fvapi.Store.DevRuntime.drain at ran
  cases poisoned : st.poisoned with
  | true =>
    simp only [poisoned, ↓reduceIte] at ran
    exits
    all_goals first
      | mclose inv
      | exact settleDrain_minv (by exact inv) ran
  | false =>
    simp only [poisoned, Bool.false_eq_true, ↓reduceIte] at ran
    exits
    all_goals first
      | mclose inv
      | exact modelDrainPrefix_minv shape _ inv cfgIs opened rootIs notOpen ran

/-- Model `init`: the genesis root (`genesis_installed`) driven through the init writer. -/
theorem initStore_minv {st : DevRuntime.State} {config : DevConfig.Config}
    {header : Fvapi.Json.Value} {r : DevRuntime.Response} (inv : ModelInv st)
    (cfgIs : st.config = some config)
    (ran : Fvapi.Store.DevRuntime.initStore .model st config header = .ok r) :
    ModelInv r.state := by
  have cfg := inv.config config cfgIs
  have based : ModelInv { st with config := some config } :=
    modelInv_congr inv rfl rfl rfl rfl cfgIs.symm rfl rfl
  unfold Fvapi.Store.DevRuntime.initStore at ran
  obtain ⟨ok, okIs, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
  cases ok with
  | false =>
    simp only [Bool.false_eq_true, not_false_eq_true, ↓reduceIte] at ran
    mclose inv
  | true =>
    have valid := init_valid okIs
    simp only [not_true_eq_false, ↓reduceIte] at ran
    exits
    all_goals first
      | mclose inv
      | mclose based
      | exact drive_minv ran inv.view
          ⟨fun root found => (by cases found; exact genesis_installed ‹_› valid.1 valid.2),
            fun _ => rfl, fun _ root found => (by
              cases found
              exact ⟨(genesis_founder ‹_›).symm, dataGrows_refl _⟩)⟩
          (fun c found => (by
            cases found
            exact ⟨cfg.clock, cfg.ids, cfg.cursors, cfg.temporaries, cfg.instances⟩))
          (fun mixed => (by rw [success_op] at mixed; exact absurd mixed (by decide)))
          (start_ok (held_ok inv cfg))

/-- Model `open`/`recover`: the opening writer driven over the closed store's view. -/
theorem openStore_minv {st : DevRuntime.State} {config : DevConfig.Config}
    {header : Fvapi.Json.Value} {r : DevRuntime.Response} (inv : ModelInv st)
    (cfgIs : st.config = some config) (opening : textAt header "op" ∈ ["open", "recover"])
    (ran : Fvapi.Store.DevRuntime.openStore st config header = .ok r) : ModelInv r.state := by
  have cfg := inv.config config cfgIs
  unfold Fvapi.Store.DevRuntime.openStore at ran
  exits
  all_goals first
    | mclose inv
    | exact drive_minv ran inv.view inv.view inv.config
        (fun mixed => (by
          rw [success_op] at mixed
          exact absurd mixed (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at opening ⊢
            rcases opening with same | same <;> rw [same] <;> decide)))
        (opening_ok (held_ok inv cfg))

end Evaluations

section Close

theorem closing_notOpen :
    textAt (Fvapi.Json.Value.object [("op", .str "close"), ("blobs", .arr [])]) "op" ∉
      ["init", "open", "recover"] := by
  simp [textAt, FvapiProof.Store.StartupProject.member_object]

theorem closing_ok {m : ModelIO.Machine} (ok : MachineOK m) :
    MachineOK (ModelWriter.closing m) := by
  unfold ModelWriter.closing
  exact start_ok ok

theorem stopped_ok {m : ModelIO.Machine} (ok : MachineOK m) :
    MachineOK { m with stopped := none } :=
  ⟨ok.ids, ok.cursors, ok.temporaries, ok.instances, ok.lastFact, ok.entropyActive,
    ok.openedRoot, ok.acquisition, ok.persistence⟩

theorem model_of_root {st : DevRuntime.State} {root : SealedRoot} (inv : ModelInv st)
    (rootIs : st.root = some root) : st.model.isSome = true :=
  inv.rootModel (by rw [rootIs]; rfl)

/-- The closed view `close` answers with: held roots kept, nothing opened. -/
theorem closedView {v : View} (inv : ViewInv v) : ViewInv { v with opened := false } where
  roots := inv.roots
  present := fun isOpen => (by cases isOpen)
  ready := fun isOpen => (by cases isOpen)

theorem closed_minv {st st' : DevRuntime.State} (inv : ModelInv st)
    (root : st'.root = st.root) (opened : st'.opened = false) (config : st'.config = st.config)
    (model : st'.model = st.model) (quiet : ¬ st'.pending.isSome = true) : ModelInv st' := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro r found
    rw [show (stateView st').root = st.root from root] at found
    exact inv.view.roots r found
  · intro isOpen
    rw [show (stateView st').opened = false from opened] at isOpen
    cases isOpen
  · intro isOpen
    rw [show (stateView st').opened = false from opened] at isOpen
    cases isOpen
  · rw [config]
    exact inv.config
  · intro m found
    rw [model] at found
    exact inv.machine m found
  · intro p found
    rw [found] at quiet
    exact (quiet rfl).elim
  · intro rootSome
    rw [root] at rootSome
    rw [model]
    exact inv.rootModel rootSome

/-- The close loop drains an opened store alone: a pass over a closed store with tickets waiting
traps (`close_queue_closed`) before any drain. -/
theorem closeQueue_closed {n : Nat} {st : DevRuntime.State} {config : DevConfig.Config}
    {root : SealedRoot} (waiting : st.queue.waiting.isEmpty = false)
    (cfgIs : st.config = some config) (rootIs : st.root = some root)
    (closed : st.opened = false) :
    Fvapi.Store.DevRuntime.closeQueue (n + 1) st =
      .error (.capability "close_queue_closed") := by
  simp only [Fvapi.Store.DevRuntime.closeQueue, waiting, cfgIs, rootIs, closed,
    Bool.false_eq_true, not_false_eq_true, ↓reduceIte] <;> rfl

/-- `closeQueue`'s drain (`drain_minv`; the request = `close`, persistent). -/
theorem closeDrain_minv (shape : FvapiSpec.Store.Formats.HashShape hash)
    {st : DevRuntime.State} {config : DevConfig.Config} {root : SealedRoot}
    {r : DevRuntime.Response}
    (ran : Fvapi.Store.DevRuntime.drain st config root
      (Fvapi.Json.Value.object [("op", .str "drain"), ("blobs", .arr [])]) true
      (some (Fvapi.Json.Value.object [("op", .str "close"), ("blobs", .arr [])])) = .ok r)
    (inv : ModelInv st) (cfgIs : st.config = some config) (opened : st.opened = true)
    (rootIs : st.root = some root) : ModelInv r.state :=
  drain_minv shape inv cfgIs opened rootIs (by exact closing_notOpen) ran

/-- Model close loop: a pass over an opened store drains it (`closeDrain_minv`), a pause ends
the loop, a closed pass traps (`closeQueue_closed`). -/
theorem closeQueue_minv (shape : FvapiSpec.Store.Formats.HashShape hash) (n : Nat) :
    ∀ {st st' : DevRuntime.State} {paused : Option ObserveReply.Reply}, ModelInv st →
      Fvapi.Store.DevRuntime.closeQueue n st = .ok (st', paused) → ModelInv st' := by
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
    cases opened : st.opened with
    | false =>
      simp only [opened, Bool.false_eq_true, not_false_eq_true, ↓reduceIte] at ran
      exits
      all_goals first
        | mclose inv
        | (simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ran
           obtain ⟨rfl, -⟩ := ran
           exact inv)
    | true =>
      have modelSome : st.model.isSome = true := inv.rootModel (inv.view.present opened)
      simp only [opened, modelSome, not_true_eq_false, ↓reduceIte] at ran
      exits
      all_goals first
        | mclose inv
        | (simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ran
           obtain ⟨rfl, -⟩ := ran
           first
             | with_reducible exact inv
             | exact closeDrain_minv shape ‹_› inv ‹_› opened ‹_›)
        | exact ih (closeDrain_minv shape ‹_› inv ‹_› opened ‹_›) ran

/-- Model `close`: the settled queue (`closeQueue_minv`); a pause there answers it (its own reply);
else the closed store (reads dropped, queue emptied) is driven through the closing writer. -/
theorem closeStore_minv (shape : FvapiSpec.Store.Formats.HashShape hash)
    {st : DevRuntime.State} {header : Fvapi.Json.Value} {r : DevRuntime.Response}
    (inv : ModelInv st) (ran : Fvapi.Store.DevRuntime.closeStore st header = .ok r) :
    ModelInv r.state := by
  unfold Fvapi.Store.DevRuntime.closeStore at ran
  obtain ⟨ok, -, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
  try dsimp only at ran
  split at ran
  · mclose inv
  · split at ran
    · mclose inv
    · obtain ⟨⟨settled, paused⟩, closed, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
      have settledInv := closeQueue_minv shape _ inv closed
      try dsimp only at ran
      exits
      all_goals first
        | mclose settledInv
        | (simp only [pure, Except.pure, Except.ok.injEq] at ran
           subst ran
           first
             | with_reducible exact settledInv
             | exact closed_minv settledInv rfl rfl rfl rfl (by intro h; cases h))
        | exact drive_minv ran settledInv.view (closedView settledInv.view) settledInv.config
            (fun mixed => (by rw [success_op] at mixed; exact absurd mixed (by decide)))
            (closing_ok (settledInv.machine _ ‹_›))

/-- Model `continue`: the paused operation resumes from its frozen machine (`resume_inv`), then
`finish` (a close drained by its pause re-enters `closeStore`). -/
theorem continueOperation_minv {st : DevRuntime.State} {header : Fvapi.Json.Value}
    {finish : (Fvapi.Json.Value → Fvapi.Json.Value) → DevRuntime.Deferred → DevRuntime.Response →
      Except DevRuntime.Trap DevRuntime.Response}
    {r : DevRuntime.Response}
    (ran : DevRuntime.ModelOps.continueOperation st header finish = .ok r) (inv : ModelInv st)
    (finishOk : ∀ wrap p resp r, ModelInv resp.state → finish wrap p resp = .ok r →
      ModelInv r.state) : ModelInv r.state := by
  unfold DevRuntime.ModelOps.continueOperation at ran
  exits
  all_goals first
    | mclose inv
    | (simp only [pure, Except.pure, Except.ok.injEq] at ran
       subst ran
       have resumed := resume_inv machineLaws inv.view (inv.pending _ ‹_›)
         (stopped_ok (inv.machine _ ‹_›)) ‹_›
       have finished := finishOk _ _ _ _ resumed ‹_›
       exact finished)

/-- `dispatchOperation`'s `continue` (its finish re-enters `closeStore` for a paused close, answers
a stopped export). -/
theorem continueClose_minv (shape : FvapiSpec.Store.Formats.HashShape hash)
    {st : DevRuntime.State} {header : Fvapi.Json.Value} {r : DevRuntime.Response}
    (ran : DevRuntime.ModelOps.continueOperation st header DevRuntime.finishRun = .ok r)
    (inv : ModelInv st) : ModelInv r.state :=
  continueOperation_minv ran inv (fun wrap p resp r' respInv fin => by
    unfold DevRuntime.finishRun at fin
    split at fin
    · exact closeStore_minv shape respInv fin
    · split at fin
      · exact finishExport_minv respInv fin
      · simp only [pure, Except.pure, Except.ok.injEq] at fin
        subst fin
        exact respInv)

end Close

section Dispatch

theorem notOpening {op : String} (init : ¬ op = "init")
    (opening : ¬ (op = "open" ∨ op = "recover")) : op ∉ ["init", "open", "recover"] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  exact fun h => h.elim init opening

theorem opening_mem {op : String} (h : op = "open" ∨ op = "recover") :
    op ∈ ["open", "recover"] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  exact h

/-- `dispatchOperation`'s drain (the request = its own header). -/
theorem drainHeader_minv (shape : FvapiSpec.Store.Formats.HashShape hash)
    {st : DevRuntime.State} {config : DevConfig.Config} {root : SealedRoot}
    {header : Fvapi.Json.Value} {r : DevRuntime.Response}
    (ran : Fvapi.Store.DevRuntime.drain st config root header true none = .ok r)
    (inv : ModelInv st) (cfgIs : st.config = some config) (opened : st.opened = true)
    (rootIs : st.root = some root) (notOpen : textAt header "op" ∉ ["init", "open", "recover"]) :
    ModelInv r.state :=
  drain_minv shape inv cfgIs opened rootIs (by exact notOpen) ran

set_option hygiene false in
/-- One model `dispatchOperation` leaf `h` (its equation, or `‹_›` once the reply is fixed). -/
local macro "mleaf " h:term : tactic => `(tactic| (
  first
    | (with_reducible exact configure_minv inv $h)
    | (with_reducible exact importFixture_minv inv ‹_› $h)
    | (with_reducible exact observe_minv inv ‹_› $h)
    | (with_reducible exact installCut_minv inv ‹_› $h)
    | (with_reducible exact continueClose_minv shape $h inv)
    | (with_reducible exact crashOperation_minv inv $h)
    | (with_reducible exact installFaults_minv inv ‹_› $h)
    | (with_reducible exact clock_minv inv ‹_› $h)
    | (with_reducible exact initStore_minv inv ‹_› $h)
    | (with_reducible exact openStore_minv inv ‹_› (opening_mem ‹_›) $h)
    | (with_reducible exact closeStore_minv shape inv $h)
    | (with_reducible exact pausedExport_minv inv $h)
    | (with_reducible exact readOperation_minv inv ‹_› (notOpening ‹_› ‹_›)
                             (by first | decide | (rw [‹textAt _ "op" = _›]; decide)) $h)
    | (with_reducible exact enqueue_minv inv $h)
    | (with_reducible exact ticketOperation_minv inv $h)
    | (with_reducible exact stage_minv inv pend $h)
    | (with_reducible exact exportFixture_minv inv $h)
    | (with_reducible exact modelBatch_minv shape inv ‹_› (Decidable.of_not_not ‹_›) ‹_›
                             (notOpening ‹_› ‹_›) $h)
    | exact continueClose_minv shape $h inv))

set_option backward.split false in
/-- G4 layer 2, model backend: one `dispatchOperation` step keeps `ModelInv`. While an operation
is paused only observe, export, crash + continue proceed (the busy gate), so `stage` runs with
nothing paused. -/
theorem dispatchOperation_minv (shape : FvapiSpec.Store.Formats.HashShape hash)
    {st : DevRuntime.State} {frame : DevProtocol.Frame} {r : DevRuntime.Response}
    (inv : ModelInv st)
    (ran : Fvapi.Store.DevRuntime.dispatchOperation .model st frame = .ok r) :
    ModelInv r.state := by
  unfold Fvapi.Store.DevRuntime.dispatchOperation at ran
  cases pend : st.pending with
  | none =>
    simp only [pend, Option.isSome_none, Bool.false_eq_true, false_and, ↓reduceIte] at ran
    exits
    all_goals first
      | mclose inv
      | mleaf ran
      | (rw [model_of_root inv ‹_›] at ran
         exact drainHeader_minv shape ran inv ‹_› (Decidable.of_not_not ‹_›) ‹_›
           (notOpening ‹_› ‹_›))
      | (simp only [pure, Except.pure, Except.ok.injEq] at ran
         subst ran
         mleaf ‹_›)
  | some p =>
    simp only [pend, Option.isSome_some, true_and] at ran
    by_cases mem : textAt frame.header "op" ∈ ["observe", "export", "crash", "continue"]
    case neg =>
      simp only [mem, not_false_eq_true, ↓reduceIte] at ran
      exits
      all_goals mclose inv
    case pos =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with op | op | op | op <;>
        simp only [op, List.mem_cons, List.not_mem_nil, or_false, or_true, not_true_eq_false,
          ↓reduceIte] at ran <;>
        exits <;>
        first
          | mclose inv
          | mleaf ran
          | (simp only [pure, Except.pure, Except.ok.injEq] at ran
             subst ran
             mleaf ‹_›)

/-- G4 layer 2, model backend: one `dispatch` step (transfer gate included) keeps `ModelInv`. -/
theorem dispatch_minv (shape : FvapiSpec.Store.Formats.HashShape hash) {st : DevRuntime.State}
    {frame : DevProtocol.Frame} {r : DevRuntime.Response} (inv : ModelInv st)
    (ran : DevRuntime.dispatch .model st frame = .ok r) : ModelInv r.state := by
  unfold DevRuntime.dispatch at ran
  exits
  -- `with_reducible`: a mismatched `exact` would otherwise unfold `dispatchOperation` (heartbeats).
  all_goals first
    | mclose inv
    | (with_reducible exact dispatchOperation_minv shape inv ran)
    | (with_reducible
        exact dispatchOperation_minv shape (st := { st with transfer := none })
          (modelInv_congr inv rfl rfl rfl rfl rfl rfl rfl) ran)
    | (simp only [pure, Except.pure, Except.ok.injEq] at ran
       subst ran
       first
         | (with_reducible_and_instances exact diagnosticPage_minv inv ‹_›)
         | (with_reducible exact diagnosticRelease_minv inv ‹_›)
         | (with_reducible exact dispatchOperation_minv shape inv ‹_›)
         | (with_reducible
             exact dispatchOperation_minv shape (st := { st with transfer := none })
               (modelInv_congr inv rfl rfl rfl rfl rfl rfl rfl) ‹_›))

theorem empty_minv : ModelInv ({} : DevRuntime.State) where
  view := ⟨fun _ found => (by cases found), fun isOpen => (by cases isOpen),
    fun isOpen => (by cases isOpen)⟩
  config := fun _ found => (by cases found)
  machine := fun _ found => (by cases found)
  pending := fun _ found => (by cases found)
  rootModel := fun rootSome => (by cases rootSome)

/-- The states the materializing `dispatch` over `.model` reaches from the empty state, each with
any transfer counter (`serve` keeps the larger of the old + new counters, one of these). The
streamed session loop's states fall in it (`N26Transfers.session_reached`, under S + E-A28: every
sourced transfer a reached state holds is ready). -/
inductive ModelReached : DevRuntime.State → Prop
  | empty : ModelReached {}
  | step {st : DevRuntime.State} {frame : DevProtocol.Frame} {r : DevRuntime.Response}
      (next : Nat) : ModelReached st → DevRuntime.dispatch .model st frame = .ok r →
      ModelReached { r.state with transferNext := next }

theorem modelReached_inv (shape : FvapiSpec.Store.Formats.HashShape hash)
    {st : DevRuntime.State} (reached : ModelReached st) : ModelInv st := by
  induction reached with
  | empty => exact empty_minv
  | step next _ ran ih =>
    exact modelInv_congr (dispatch_minv shape ih ran) rfl rfl rfl rfl rfl rfl rfl

/-- G4 end to end, model backend: the root a `ModelReached` state holds satisfies the writer
invariant + represents its state (`Installed`), and an opened store's founder + staged data meet
the seal premises of the model's demand batch (`demand_installed`, via `evaluation_leaf`). -/
theorem modelReached_root (shape : FvapiSpec.Store.Formats.HashShape hash)
    {st : DevRuntime.State} {root : SealedRoot} (reached : ModelReached st)
    (rootIs : st.root = some root) :
    Installed hash root ∧ (st.opened = true →
      st.founder = root.state.founder ∧ DataGrows root.data st.staged) :=
  have inv := modelReached_inv shape reached
  ⟨inv.view.roots root rootIs, fun isOpen => inv.view.ready isOpen root rootIs⟩

/-- G4 end to end, model backend, a paused operation: the root its saved target holds is
`Installed`; a batch/drain target pairs with the live view (`TargetOK`: an opened live store's
founder + the target's staged data meet the seal premises). -/
theorem modelReached_paused (shape : FvapiSpec.Store.Formats.HashShape hash)
    {st : DevRuntime.State} {p : DevRuntime.Deferred} {root : SealedRoot}
    (reached : ModelReached st) (paused : st.pending = some p)
    (rootIs : p.target.root = some root) :
    Installed hash root ∧ (textAt p.header "op" ∈ ["batch", "drain"] → st.opened = true →
      st.founder = root.state.founder ∧ DataGrows root.data p.target.staged) :=
  have pend := (modelReached_inv shape reached).pending p paused
  ⟨pend.target.roots root rootIs, fun mixed isOpen =>
    ⟨(pend.mixed mixed).founder isOpen root rootIs,
      (pend.mixed mixed).stagedTarget isOpen root rootIs⟩⟩

end Dispatch

section Forecast

/-- The `runSegment` calls one segment makes from its first call `(fuel₀, p₀, m₀)` (`DevModel.lean`
runSegment): the first; after an operation failure not yet cleaned up (cleanup, same operation);
after a failed acquisition (cleanup); after an evaluation step with more to run
(`advanceEvaluation` on the acquired operation). -/
inductive SegmentCall (fuel₀ : Nat) (p₀ : DevRuntime.Deferred) (m₀ : ModelIO.Machine) :
    Nat → DevRuntime.Deferred → ModelIO.Machine → Prop
  | first : SegmentCall fuel₀ p₀ m₀ fuel₀ p₀ m₀
  | failed {fuel : Nat} {p : DevRuntime.Deferred} {m m' : ModelIO.Machine} {e : RuntimeError} :
      SegmentCall fuel₀ p₀ m₀ (fuel + 1) p m → ModelIO.run m = .error (.operation e m') →
      m'.cleanupCompleted = false →
      SegmentCall fuel₀ p₀ m₀ fuel p (ModelIO.cleanup m' e
        (["init", "open", "recover", "close"].contains (textAt p.header "op")))
  | unacquired {fuel : Nat} {p : DevRuntime.Deferred} {m m' : ModelIO.Machine}
      {e : RuntimeError} :
      SegmentCall fuel₀ p₀ m₀ (fuel + 1) p m → ModelIO.run m = .ok m' →
      DevRuntime.ModelOps.acquiredTarget p m' = .error e →
      SegmentCall fuel₀ p₀ m₀ fuel p (ModelIO.cleanup m' e true)
  | advanced {fuel : Nat} {p p' p'' : DevRuntime.Deferred} {m m' m'' : ModelIO.Machine} :
      SegmentCall fuel₀ p₀ m₀ (fuel + 1) p m → ModelIO.run m = .ok m' →
      DevRuntime.ModelOps.acquiredTarget p m' = .ok p' → m'.stopped.isSome = false →
      DevRuntime.ModelOps.advanceEvaluation p' m' = .ok (p'', m'', true) →
      SegmentCall fuel₀ p₀ m₀ fuel p'' m''

/-- Every `runSegment` call of a segment keeps its operation `PendingOK` + its machine `MachineOK`
against the segment base `cur`. -/
theorem segmentCall_ok {cur : View} {fuel₀ fuel : Nat} {p₀ p : DevRuntime.Deferred}
    {m₀ m : ModelIO.Machine} (call : SegmentCall fuel₀ p₀ m₀ fuel p m) (pend : PendingOK cur p₀)
    (mach : MachineOK m₀) : PendingOK cur p ∧ MachineOK m := by
  induction call with
  | first => exact ⟨pend, mach⟩
  | failed _ runIs _ ih => exact ⟨ih.1, cleanup_ok (machineLaws.run_failed _ _ _ ih.2 runIs)⟩
  | unacquired _ runIs _ ih => exact ⟨ih.1, cleanup_ok (machineLaws.run_ok _ _ ih.2 runIs)⟩
  | advanced _ runIs acquired _ advanced ih =>
    have mach' := machineLaws.run_ok _ _ ih.2 runIs
    exact advanceEvaluation_ok (acquiredTarget_ok ih.1 mach' acquired) mach' advanced

/-- reviewer-27 r2 R1 (entry alone): each evaluation step a reached `runSegment` call enters —
the interpreter ran, the operation was acquired — steps a `PendingOK` operation with a
`MachineOK` machine, whatever `advanceEvaluation` then returns (a trap included). -/
theorem segmentEntry_ok {cur : View} {fuel₀ fuel : Nat} {p₀ p p' : DevRuntime.Deferred}
    {m₀ m m' : ModelIO.Machine} (call : SegmentCall fuel₀ p₀ m₀ (fuel + 1) p m)
    (pend : PendingOK cur p₀) (mach : MachineOK m₀) (runIs : ModelIO.run m = .ok m')
    (acquired : DevRuntime.ModelOps.acquiredTarget p m' = .ok p') :
    PendingOK cur p' ∧ MachineOK m' := by
  obtain ⟨pendCall, machCall⟩ := segmentCall_ok call pend mach
  have mach' := machineLaws.run_ok _ _ machCall runIs
  exact ⟨acquiredTarget_ok pendCall mach' acquired, mach'⟩

/-- Each evaluation step (`advanceEvaluation` call) a reached `runSegment` call makes: the
acquired operation it steps is `PendingOK` (its evaluation program `ProgramOK` against the base)
with a `MachineOK` machine (its served fact valid), and so is the result — an evaluated leaf's
target is `EvalOK` (`evaluation_leaf`: its prepare + seal under the writer premises). -/
theorem segmentStep_ok {cur : View} {fuel₀ fuel : Nat} {p₀ p p' p'' : DevRuntime.Deferred}
    {m₀ m m' m'' : ModelIO.Machine} {more : Bool} (call : SegmentCall fuel₀ p₀ m₀ (fuel + 1) p m)
    (pend : PendingOK cur p₀) (mach : MachineOK m₀) (runIs : ModelIO.run m = .ok m')
    (acquired : DevRuntime.ModelOps.acquiredTarget p m' = .ok p')
    (advanced : DevRuntime.ModelOps.advanceEvaluation p' m' = .ok (p'', m'', more)) :
    (PendingOK cur p' ∧ MachineOK m') ∧ PendingOK cur p'' ∧ MachineOK m'' := by
  obtain ⟨pendCall, machCall⟩ := segmentCall_ok call pend mach
  have mach' := machineLaws.run_ok _ _ machCall runIs
  have pend' := acquiredTarget_ok pendCall mach' acquired
  exact ⟨⟨pend', mach'⟩, advanceEvaluation_ok pend' mach' advanced⟩

/-- Every segment start of a forecast run (`DevModel.lean` continuedRun): the first, then each
pause continued from `pausedState` with the stop cleared. -/
inductive ForecastStart (state : DevRuntime.State) (pending : DevRuntime.Deferred)
    (machine : ModelIO.Machine) :
    DevRuntime.State → DevRuntime.Deferred → ModelIO.Machine → Prop
  | first : ForecastStart state pending machine state pending machine
  | next {s : DevRuntime.State} {p stop : DevRuntime.Deferred} {m m' : ModelIO.Machine} :
      ForecastStart state pending machine s p m →
      DevRuntime.ModelOps.segment s p m = .ok (.paused stop m') →
      ForecastStart state pending machine (DevRuntime.ModelOps.pausedState s stop m') stop
        { m' with stopped := none }

/-- Each forecast segment starts from a base satisfying `ViewInv` with a `PendingOK` operation +
a `MachineOK` machine (`runSegment_inv` + `pausedState_inv`). -/
theorem forecastStart_ok {state s : DevRuntime.State} {pending p : DevRuntime.Deferred}
    {machine m : ModelIO.Machine} (start : ForecastStart state pending machine s p m)
    (view : ViewInv (stateView state)) (pend : PendingOK (stateView state) pending)
    (mach : MachineOK machine) :
    ViewInv (stateView s) ∧ PendingOK (stateView s) p ∧ MachineOK m := by
  induction start with
  | first => exact ⟨view, pend, mach⟩
  | @next s p stop m m' _ seg ih =>
    obtain ⟨view', pend', mach'⟩ := ih
    have pend0 : PendingOK (stateView s) { p with noNormalHeader := false } :=
      ⟨pend'.target, pend'.config, pend'.mixed, pend'.quiet, pend'.evaluating⟩
    obtain ⟨stopOk, stopMach⟩ := runSegment_inv machineLaws view'
      (DevRuntime.ModelOps.segmentFuel p) pend0 mach' seg
    have base := pausedState_inv view' stopOk stopMach
    exact ⟨base.view, base.pending _ rfl, stopped_ok stopMach⟩

/-- A segment start of the forecast of `program` from `state` (`forecast` →
`continuedEvaluation`: its `evaluationStart`, then each pause `continuedRun` continues). -/
def ForecastSegment (state : DevRuntime.State)
    (program : EntropyDemand (Except DevRuntime.Trap DevRuntime.Evaluated))
    (purpose : ModelIO.EntropyPurpose) (request : Fvapi.Json.Value) (operation : String)
    (tickets : List String) (s : DevRuntime.State) (p : DevRuntime.Deferred)
    (m : ModelIO.Machine) : Prop :=
  ∃ pending machine, DevRuntime.ModelOps.evaluationStart state program purpose request operation
    tickets false = .ok (pending, machine) ∧ ForecastStart state pending machine s p m

theorem forecastSegment_ok {state s : DevRuntime.State}
    {program : EntropyDemand (Except DevRuntime.Trap DevRuntime.Evaluated)}
    {purpose : ModelIO.EntropyPurpose} {request : Fvapi.Json.Value} {operation : String}
    {tickets : List String} {p : DevRuntime.Deferred} {m : ModelIO.Machine} (inv : ModelInv state)
    (prog : ProgramOK (stateView state) program)
    (notOpen : textAt request "op" ∉ ["init", "open", "recover"])
    (seg : ForecastSegment state program purpose request operation tickets s p m) :
    ViewInv (stateView s) ∧ PendingOK (stateView s) p ∧ MachineOK m := by
  obtain ⟨pending, machine, started, start⟩ := seg
  obtain ⟨pend, mach⟩ := evaluationStart_ok inv prog notOpen started
  exact forecastStart_ok start inv.view pend mach

/-- The forecast route (SW-K2 Integration (K6): "real/continued forecast"), prefix by prefix: every
evaluation step of every segment the forecast of `program` reaches — whatever the run ends in (a
header, a trap, pause or fuel exhaustion) — steps a `PendingOK` operation on a `MachineOK`
machine against its segment base and yields one, so each evaluation leaf it reaches is `EvalOK`
(`segmentStep_ok`). -/
theorem forecastStep_ok {state s : DevRuntime.State}
    {program : EntropyDemand (Except DevRuntime.Trap DevRuntime.Evaluated)}
    {purpose : ModelIO.EntropyPurpose} {request : Fvapi.Json.Value} {operation : String}
    {tickets : List String} {p q q' q'' : DevRuntime.Deferred} {m n n' n'' : ModelIO.Machine}
    {fuel : Nat} {more : Bool} (inv : ModelInv state) (prog : ProgramOK (stateView state) program)
    (notOpen : textAt request "op" ∉ ["init", "open", "recover"])
    (seg : ForecastSegment state program purpose request operation tickets s p m)
    (call : SegmentCall (DevRuntime.ModelOps.segmentFuel p) { p with noNormalHeader := false } m
      (fuel + 1) q n)
    (runIs : ModelIO.run n = .ok n')
    (acquired : DevRuntime.ModelOps.acquiredTarget q n' = .ok q')
    (advanced : DevRuntime.ModelOps.advanceEvaluation q' n' = .ok (q'', n'', more)) :
    (PendingOK (stateView s) q' ∧ MachineOK n') ∧ PendingOK (stateView s) q'' ∧ MachineOK n'' := by
  obtain ⟨_, pend, mach⟩ := forecastSegment_ok inv prog notOpen seg
  exact segmentStep_ok call ⟨pend.target, pend.config, pend.mixed, pend.quiet, pend.evaluating⟩
    mach runIs acquired advanced

/-- The forecasts `modelBatch` and every `modelDrainPrefix` attempt run (`forecast` over
`batchEvaluation`): every segment start keeps the invariants (`forecastSegment_ok` with
`batch_program_ok`); `forecastStep_ok` applies with the same program premise. -/
theorem batchForecast_ok (shape : FvapiSpec.Store.Formats.HashShape hash)
    {st s : DevRuntime.State} {config : DevConfig.Config} {root : SealedRoot}
    {commands : List Fvapi.Json.Value} {operation : String} {tickets : List String}
    {request : Fvapi.Json.Value} {p : DevRuntime.Deferred} {m : ModelIO.Machine}
    (inv : ModelInv st) (cfgIs : st.config = some config) (opened : st.opened = true)
    (rootIs : st.root = some root) (notOpen : textAt request "op" ∉ ["init", "open", "recover"])
    (seg : ForecastSegment st
      (Fvapi.Store.DevRuntime.batchEvaluation st config root commands operation tickets) .ids
      request operation tickets s p m) :
    ViewInv (stateView s) ∧ PendingOK (stateView s) p ∧ MachineOK m :=
  forecastSegment_ok inv
    (batch_program_ok shape inv.view opened rootIs (inv.config config cfgIs) cfgIs) notOpen seg

/-- The forecast's continued run to its header (`continuedRun`'s recursion): a final segment, or a
pause continued from `pausedState` with the stop cleared. -/
inductive ForecastRun : Nat → DevRuntime.State → DevRuntime.Deferred → ModelIO.Machine →
    DevRuntime.Response → Prop
  | final {n : Nat} {state : DevRuntime.State} {pending : DevRuntime.Deferred}
      {machine : ModelIO.Machine} {response : DevRuntime.Response} :
      DevRuntime.ModelOps.segment state pending machine = .ok (.final response) →
      ForecastRun (n + 1) state pending machine response
  | paused {n : Nat} {state : DevRuntime.State} {pending stop : DevRuntime.Deferred}
      {machine m : ModelIO.Machine} {response : DevRuntime.Response} :
      DevRuntime.ModelOps.segment state pending machine = .ok (.paused stop m) →
      ForecastRun n (DevRuntime.ModelOps.pausedState state stop m) stop
        { m with stopped := none } response →
      ForecastRun (n + 1) state pending machine response

/-- A forecast header = the header of the run's actual final segment response. -/
theorem continuedRun_final (n : Nat) :
    ∀ {state : DevRuntime.State} {pending : DevRuntime.Deferred} {machine : ModelIO.Machine}
      {header : Fvapi.Json.Value},
      DevRuntime.ModelOps.continuedRun n state pending machine = .ok (some header) →
      ∃ response, ForecastRun n state pending machine response ∧ response.header = header := by
  induction n with
  | zero =>
    intro state pending machine header ran
    simp only [DevRuntime.ModelOps.continuedRun, Except.ok.injEq, reduceCtorEq] at ran
  | succ n ih =>
    intro state pending machine header ran
    simp only [DevRuntime.ModelOps.continuedRun] at ran
    cases seg : DevRuntime.ModelOps.segment state pending machine with
    | error trap => simp only [seg, reduceCtorEq] at ran
    | ok s =>
      simp only [seg] at ran
      cases s with
      | final response =>
        simp only [Except.ok.injEq, Option.some.injEq] at ran
        exact ⟨response, .final seg, ran⟩
      | paused stop m =>
        obtain ⟨response, run, header⟩ := ih ran
        exact ⟨response, .paused seg run, header⟩

/-- The final segment of a forecast run answers from a state satisfying `ModelInv`. -/
theorem forecastRun_inv {n : Nat} {state : DevRuntime.State} {pending : DevRuntime.Deferred}
    {machine : ModelIO.Machine} {response : DevRuntime.Response}
    (run : ForecastRun n state pending machine response) :
    ViewInv (stateView state) → PendingOK (stateView state) pending → MachineOK machine →
      ModelInv response.state := by
  induction run with
  | @final _ state pending _ _ seg =>
    intro view pend mach
    have pend0 : PendingOK (stateView state) { pending with noNormalHeader := false } :=
      ⟨pend.target, pend.config, pend.mixed, pend.quiet, pend.evaluating⟩
    exact runSegment_inv machineLaws view (DevRuntime.ModelOps.segmentFuel pending) pend0 mach seg
  | @paused _ state pending _ _ _ _ seg _ ih =>
    intro view pend mach
    have pend0 : PendingOK (stateView state) { pending with noNormalHeader := false } :=
      ⟨pend.target, pend.config, pend.mixed, pend.quiet, pend.evaluating⟩
    obtain ⟨stopOk, stopMach⟩ := runSegment_inv machineLaws view
      (DevRuntime.ModelOps.segmentFuel pending) pend0 mach seg
    have base := pausedState_inv view stopOk stopMach
    exact ih base.view (base.pending _ rfl) (stopped_ok stopMach)

/-- A forecast that predicts a header (`continuedEvaluation … = .ok (some header)`): the header of
the actual final segment of the run from `program`'s `evaluationStart`, answered from a state
satisfying `ModelInv`. -/
theorem continuedEvaluation_final {state : DevRuntime.State}
    {program : EntropyDemand (Except DevRuntime.Trap DevRuntime.Evaluated)}
    {purpose : ModelIO.EntropyPurpose} {request : Fvapi.Json.Value} {operation : String}
    {tickets : List String} {header : Fvapi.Json.Value} (inv : ModelInv state)
    (prog : ProgramOK (stateView state) program)
    (notOpen : textAt request "op" ∉ ["init", "open", "recover"])
    (ran : DevRuntime.ModelOps.continuedEvaluation state program purpose request operation
      tickets = .ok (some header)) :
    ∃ pending machine response, DevRuntime.ModelOps.evaluationStart state program purpose request
      operation tickets false = .ok (pending, machine) ∧
      ForecastRun 2 state pending machine response ∧ ModelInv response.state ∧
      response.header = header := by
  unfold DevRuntime.ModelOps.continuedEvaluation at ran
  obtain ⟨⟨pending, machine⟩, started, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
  obtain ⟨pend, mach⟩ := evaluationStart_ok inv prog notOpen started
  obtain ⟨response, run, header⟩ := continuedRun_final 2 ran
  exact ⟨pending, machine, response, started, run, forecastRun_inv run inv.view pend mach,
    header⟩

end Forecast

#print axioms decode_ok
#print axioms batch_program_ok
#print axioms stage_minv
#print axioms observe_minv
#print axioms pausedExport_minv
#print axioms configure_minv
#print axioms clock_minv
#print axioms crashOperation_minv
#print axioms exportFixture_minv
#print axioms readOperation_minv
#print axioms modelBatch_minv
#print axioms drain_minv
#print axioms initStore_minv
#print axioms openStore_minv
#print axioms closeQueue_closed
#print axioms closeStore_minv
#print axioms continueClose_minv
#print axioms dispatchOperation_minv
#print axioms dispatch_minv
#print axioms modelReached_root
#print axioms modelReached_paused
#print axioms forecastStep_ok
#print axioms batchForecast_ok
#print axioms continuedEvaluation_final

end FvapiProof.Store.G4ModelDriver
