import FvapiProof.Store.N26Dispatch
import FvapiProof.Store.G4ModelDriver

open private Fvapi.Store.DevRuntime.success Fvapi.Store.DevRuntime.failure
  Fvapi.Store.DevRuntime.invalid Fvapi.Store.DevRuntime.checked Fvapi.Store.DevRuntime.configure
  Fvapi.Store.DevRuntime.clock Fvapi.Store.DevRuntime.importFixture Fvapi.Store.DevRuntime.enqueue
  Fvapi.Store.DevRuntime.ticketOperation Fvapi.Store.DevRuntime.lazyPage
  Fvapi.Store.DevRuntime.diagnosticRelease Fvapi.Store.DevRuntime.observe
  Fvapi.Store.DevRuntime.observeWith Fvapi.Store.DevRuntime.observeInline
  Fvapi.Store.DevRuntime.stage Fvapi.Store.DevRuntime.exportAnswer
  Fvapi.Store.DevRuntime.pageOperation Fvapi.Store.DevRuntime.modelBatch
  Fvapi.Store.DevRuntime.modelDrainPrefix Fvapi.Store.DevRuntime.readOperation
  Fvapi.Store.DevRuntime.drain Fvapi.Store.DevRuntime.initStore Fvapi.Store.DevRuntime.openStore
  Fvapi.Store.DevRuntime.closeQueue Fvapi.Store.DevRuntime.closeStore Fvapi.Store.DevRuntime.apply
  Fvapi.Store.DevRuntime.applyWith Fvapi.Store.DevRuntime.batch Fvapi.Store.DevRuntime.runBatch
  Fvapi.Store.DevRuntime.settleDrain Fvapi.Store.DevRuntime.pureDrainPrefix
  Fvapi.Store.DevRuntime.dispatchOperation Fvapi.Store.DevRuntime.pageRoute
  from Fvapi.Store.DevRuntime

/-! Store walks SW-N26 at the states a session reaches: every transfer that reads its pages from a
frozen source is `Ready` (`N26Start`), so the page theorems' premise on the held transfer is no
assumption there. -/

namespace FvapiProof.Store.N26Transfers

open Fvapi.Json Fvapi.Store
open FvapiProof.Store.G4Step FvapiProof.Store.G4Driver FvapiProof.Store.G4Model
  FvapiProof.Store.G4Machine FvapiProof.Store.G4ModelDriver
open FvapiProof.Store.WriterInstalled (Installed genesis_installed)
open FvapiProof.Store.History (sha256Shape)
open FvapiProof.Store.N26Start (Ready Answer Wraps start_ready page_served observe_wraps
  compactStop_wraps)

/-- The hash of the world this file speaks about. -/
local notation "hash" => ModelIO.World.hash ModelTables.Tables

/-- A held transfer that reads its pages from a frozen source has them all. -/
def TransferOK (st : DevRuntime.State) : Prop :=
  ∀ t, st.transfer = some t → t.source.isSome = true → Ready t

theorem none_ok {st : DevRuntime.State} (h : st.transfer = none) : TransferOK st := by
  intro t ht
  rw [h] at ht
  cases ht

theorem unsourced_ok {st : DevRuntime.State} {t : DevTransfer.Transfer}
    (h : st.transfer = some t) (hs : t.source = none) : TransferOK st := by
  intro t' ht hsome
  rw [h] at ht
  cases ht
  rw [hs] at hsome
  cases hsome

theorem same_ok {st st' : DevRuntime.State} (ok : TransferOK st)
    (h : st'.transfer = st.transfer) : TransferOK st' := by
  intro t ht
  rw [h] at ht
  exact ok t ht

set_option hygiene false in
/-- Closes one exit: a throw, or a reply whose state keeps the transfer or drops it. -/
local macro "tclose" : tactic => `(tactic| (
  first
    | exact (throw_ne_ok ran).elim
    | exact (throw_ne_ok ‹_›).elim
    | (simp only [pure, Except.pure, Except.ok.injEq] at ran
       subst ran
       first
         | exact same_ok ok rfl
         | exact none_ok rfl)))

section Model

theorem started_ok (shape : FvapiSpec.Store.Formats.Sha256Output32) {st s' : DevRuntime.State}
    {request start : Value} {machine : Option ModelIO.Machine} {acks : Hist Acknowledgment}
    {accepted : List String} {byteLimit : Nat} {stopId : Option Nat} {wrap : Value → Value}
    (ran : DevRuntime.startObservation st request machine acks accepted byteLimit stopId wrap =
      .ok (s', start)) (hw : Wraps wrap)
    (inv : ∀ mt, machine = some mt → FvapiProof.Store.N22Unique.RuntimeInv mt.persistence.core) :
    TransferOK s' := by
  obtain ⟨t', ht', ready⟩ := start_ready shape inv hw ran
  intro t ht _
  rw [ht'] at ht
  cases ht
  exact ready

theorem some_inv {m : ModelIO.Machine} (mach : MachineOK m) : ∀ mt, some m = some mt →
    FvapiProof.Store.N22Unique.RuntimeInv mt.persistence.core := by
  intro mt found
  cases found
  exact mach.persistence

/-- A stopped frame's transfer: none, or the one it started over the paused machine. -/
theorem pausedFrame_ok (shape : FvapiSpec.Store.Formats.Sha256Output32)
    {state : DevRuntime.State} {pending : DevRuntime.Deferred} {machine : ModelIO.Machine}
    {out : ObserveReply.Reply × Option DevTransfer.Transfer × Nat} (mach : MachineOK machine)
    (ran : DevRuntime.ModelOps.pausedFrame state pending machine = .ok out) :
    ∀ t, out.2.1 = some t → t.source.isSome = true → Ready t := by
  unfold DevRuntime.ModelOps.pausedFrame DevRuntime.ModelOps.pausedFrameWith at ran
  exits
  all_goals first
    | exact (throw_ne_ok ran).elim
    | exact (throw_ne_ok ‹_›).elim
    | (simp only [pure, Except.pure, Except.ok.injEq] at ran
       subst ran
       first
         | exact started_ok shape ‹_› (compactStop_wraps _ _ _ _) (some_inv mach)
         | (intro t ht _; cases ht))

theorem pausedReply_ok (shape : FvapiSpec.Store.Formats.Sha256Output32)
    {state : DevRuntime.State} {pending : DevRuntime.Deferred} {machine : ModelIO.Machine}
    {r : DevRuntime.Response} (mach : MachineOK machine)
    (ran : DevRuntime.ModelOps.pausedReply state pending machine = .ok r) :
    TransferOK r.state := by
  unfold DevRuntime.ModelOps.pausedReply at ran
  obtain ⟨⟨reply, transfer, transferNext⟩, framed, ran⟩ :=
    FvapiProof.Store.TierB.bind_eq_ok ran
  simp only [pure, Except.pure, Except.ok.injEq] at ran
  subst ran
  exact pausedFrame_ok shape mach framed

/-- A segment's final response: a failure keeps the transfer, a finished run holds none. -/
theorem runSegment_ok {state : DevRuntime.State} (ok : TransferOK state) (fuel : Nat) :
    ∀ {pending : DevRuntime.Deferred} {machine : ModelIO.Machine} {r : DevRuntime.Response},
      DevRuntime.ModelOps.runSegment fuel state pending machine = .ok (.final r) →
      TransferOK r.state := by
  induction fuel with
  | zero =>
    intro pending machine r ran
    simp only [DevRuntime.ModelOps.runSegment, reduceCtorEq] at ran
  | succ fuel ih =>
    intro pending machine r ran
    simp only [DevRuntime.ModelOps.runSegment, ModelIO.waits_model, Bool.false_eq_true,
      ↓reduceIte] at ran
    split at ran
    · cases ran
    · cases ran
    · split at ran
      · obtain ⟨response, replied, same⟩ := FvapiProof.Store.TierB.map_eq_ok ran
        cases same
        unfold DevRuntime.ModelOps.failedReply at replied
        obtain ⟨⟨header, queue⟩, -, replied⟩ := FvapiProof.Store.TierB.bind_eq_ok replied
        simp only [pure, Except.pure] at replied
        split at replied <;>
          (simp only [Except.ok.injEq] at replied
           subst replied
           exact same_ok ok rfl)
      · exact ih ran
    · split at ran
      · exact ih ran
      · split at ran
        · cases ran
        · split at ran
          · cases ran
          · exact ih ran
          · cases ran
            exact none_ok rfl

theorem resume_ok (shape : FvapiSpec.Store.Formats.Sha256Output32) {state : DevRuntime.State}
    {pending : DevRuntime.Deferred} {machine : ModelIO.Machine} {r : DevRuntime.Response}
    (ok : TransferOK state) (view : ViewInv (stateView state))
    (pend : PendingOK (stateView state) pending) (mach : MachineOK machine)
    (ran : DevRuntime.ModelOps.resume state pending machine = .ok r) : TransferOK r.state := by
  unfold DevRuntime.ModelOps.resume at ran
  have pend0 : PendingOK (stateView state) { pending with noNormalHeader := false } :=
    ⟨pend.target, pend.config, pend.mixed, pend.quiet, pend.evaluating⟩
  cases seg : DevRuntime.ModelOps.segment state pending machine with
  | error trap => simp only [seg, reduceCtorEq] at ran
  | ok s =>
    simp only [seg] at ran
    have segOk := runSegment_inv machineLaws view (DevRuntime.ModelOps.segmentFuel pending) pend0
      mach seg
    cases s with
    | paused paused m => exact pausedReply_ok shape segOk.2 ran
    | final response =>
      dsimp only at ran
      split at ran
      · cases ran
      · cases ran
        exact runSegment_ok ok _ seg

theorem drive_ok (shape : FvapiSpec.Store.Formats.Sha256Output32) {state : DevRuntime.State}
    {target r : DevRuntime.Response} {machine : ModelIO.Machine} {request : Value}
    {tickets : List String}
    (ran : DevRuntime.ModelOps.drive state target machine request tickets = .ok r)
    (ok : TransferOK state) (view : ViewInv (stateView state))
    (targetView : ViewInv (stateView target.state)) (targetConfig : ConfigOpt target.state.config)
    (targetOp : textAt target.header "op" ∈ ["batch", "drain"] →
      TargetOK (stateView state) (stateView target.state))
    (mach : MachineOK machine) : TransferOK r.state := by
  unfold DevRuntime.ModelOps.drive at ran
  apply resume_ok shape ok view ?pend ?mach ran
  case pend =>
    exact ⟨targetView, targetConfig, targetOp, fun _ => rfl, fun _ found => nomatch found⟩
  case mach =>
    split <;> (try apply program_ok) <;> split
    · exact mach
    · exact sources_ok mach (targetConfig _ ‹_›)
    · exact mach
    · exact sources_ok mach (targetConfig _ ‹_›)

theorem evaluate_ok (shape : FvapiSpec.Store.Formats.Sha256Output32) {state : DevRuntime.State}
    {program : EntropyDemand (Except DevRuntime.Trap DevRuntime.Evaluated)}
    {purpose : ModelIO.EntropyPurpose} {request : Value} {operation : String}
    {tickets : List String} {noNormal : Bool} {r : DevRuntime.Response}
    (ran : DevRuntime.ModelOps.driveEvaluation state program purpose request operation tickets
      noNormal = .ok r) (ok : TransferOK state) (inv : ModelInv state)
    (prog : ProgramOK (stateView state) program)
    (notOpen : textAt request "op" ∉ ["init", "open", "recover"]) : TransferOK r.state := by
  unfold DevRuntime.ModelOps.driveEvaluation at ran
  obtain ⟨⟨pending, machine⟩, started, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
  obtain ⟨pend, mach⟩ := evaluationStart_ok inv prog notOpen started
  exact resume_ok shape ok inv.view pend mach ran

end Model

/-! ## The operations, model backend -/

section Model

theorem observe_ok (shape : FvapiSpec.Store.Formats.Sha256Output32) {st : DevRuntime.State}
    {config : DevConfig.Config} {header : Value} {r : DevRuntime.Response} (ok : TransferOK st)
    (inv : ModelInv st) (cfg : ConfigOK config)
    (ran : Fvapi.Store.DevRuntime.observe .model st config header = .ok r) :
    TransferOK r.state := by
  have ran := observe_seam ran
  unfold Fvapi.Store.DevRuntime.observeWith at ran
  exits
  all_goals first
    | (simp only [pure, Except.pure, Except.ok.injEq] at ran
       subst ran
       exact started_ok shape ‹_› observe_wraps (some_inv (held_ok inv cfg)))
    | tclose

theorem exportResponse_ok {st : DevRuntime.State} {header : Value} {nodes : List FixtureNode}
    {acknowledgments : Hist Acknowledgment} {snapshot : Value} {stopId : Option Nat}
    {wrap : Value → Value} {r : DevRuntime.Response} (ok : TransferOK st)
    (ran : DevRuntime.ModelOps.exportResponse st header nodes acknowledgments snapshot stopId wrap =
      .ok r) : TransferOK r.state := by
  unfold DevRuntime.ModelOps.exportResponse at ran
  exits
  all_goals first
    | exact (throw_ne_ok ran).elim
    | exact (throw_ne_ok ‹_›).elim
    | (simp only [pure, Except.pure, Except.ok.injEq] at ran
       subst ran
       first
         | with_reducible exact ok
         | exact unsourced_ok rfl rfl)

theorem pausedExport_ok {st : DevRuntime.State} {header : Value} {r : DevRuntime.Response}
    (ok : TransferOK st) (ran : DevRuntime.ModelOps.pausedExport st header = .ok r) :
    TransferOK r.state := by
  unfold DevRuntime.ModelOps.pausedExport at ran
  exits
  all_goals first
    | tclose
    | exact exportResponse_ok ok ran

theorem exportAnswer_ok {resp r : DevRuntime.Response} {root : SealedRoot}
    {nodes : List FixtureNode} {header : Value} {wrap : Value → Value} (ok : TransferOK resp.state)
    (ran : Fvapi.Store.DevRuntime.exportAnswer resp root nodes header wrap = .ok r) :
    TransferOK r.state := by
  unfold Fvapi.Store.DevRuntime.exportAnswer at ran
  exits
  all_goals first
    | tclose
    | (simp only [pure, Except.pure, Except.ok.injEq] at ran
       subst ran
       exact ok)
    | exact exportResponse_ok ok ran

theorem finishExport_ok {image : ModelIO.Machine → List FixtureNode → List FixtureNode}
    {resp r : DevRuntime.Response} {header : Value} {wrap : Value → Value}
    (ok : TransferOK resp.state)
    (ran : Fvapi.Store.DevRuntime.finishExport image wrap resp header = .ok r) :
    TransferOK r.state := by
  unfold Fvapi.Store.DevRuntime.finishExport at ran
  exits
  all_goals first
    | tclose
    | exact exportAnswer_ok ok ran

theorem exportFixture_ok (shape : FvapiSpec.Store.Formats.Sha256Output32)
    {image : ModelIO.Machine → List FixtureNode → List FixtureNode} {st : DevRuntime.State}
    {root : SealedRoot} {header : Value} {r : DevRuntime.Response} (ok : TransferOK st)
    (inv : ModelInv st)
    (ran : Fvapi.Store.DevRuntime.exportFixture image st root header = .ok r) :
    TransferOK r.state := by
  unfold Fvapi.Store.DevRuntime.exportFixture at ran
  exits
  all_goals first
    | tclose
    | exact exportResponse_ok ok ran
    | (simp only [pure, Except.pure, Except.ok.injEq] at ran
       subst ran
       exact exportResponse_ok ok ‹_›)
    | exact exportAnswer_ok (drive_ok shape ‹_› ok inv.view inv.view inv.config
        (fun mixed => (by rw [success_op] at mixed; exact absurd mixed (by decide)))
        (acquisition_ok (inv.machine _ ‹_›))) ran

/-- The pure backend's export reads no file: no machine, no acquisition. -/
theorem exportPure_ok {image : ModelIO.Machine → List FixtureNode → List FixtureNode}
    {st : DevRuntime.State} {root : SealedRoot} {header : Value}
    {r : DevRuntime.Response} (ok : TransferOK st) (unmodelled : st.model = none)
    (ran : Fvapi.Store.DevRuntime.exportFixture image st root header = .ok r) :
    TransferOK r.state := by
  unfold Fvapi.Store.DevRuntime.exportFixture at ran
  simp only [unmodelled] at ran
  exits
  all_goals first
    | tclose
    | exact exportResponse_ok ok ran
    | (simp only [pure, Except.pure, Except.ok.injEq] at ran
       subst ran
       exact exportResponse_ok ok ‹_›)

theorem configure_ok {backend : DevRuntime.Backend} {st : DevRuntime.State} {header : Value}
    {r : DevRuntime.Response} (ok : TransferOK st)
    (ran : Fvapi.Store.DevRuntime.configure backend st header = .ok r) : TransferOK r.state := by
  unfold Fvapi.Store.DevRuntime.configure at ran
  exits
  all_goals first
    | tclose
    | (simp only [pure, Except.pure, Except.ok.injEq] at ran
       subst ran
       intro t ht hs
       have ht : (if _ then none else st.transfer) = some t := ht
       split at ht
       · cases ht
       · exact ok t ht hs)

theorem clock_ok {st : DevRuntime.State} {config : DevConfig.Config} {header : Value}
    {r : DevRuntime.Response} (ok : TransferOK st)
    (ran : Fvapi.Store.DevRuntime.clock st config header = .ok r) : TransferOK r.state := by
  unfold Fvapi.Store.DevRuntime.clock at ran
  exits
  all_goals tclose

theorem importFixture_ok {backend : DevRuntime.Backend} {st : DevRuntime.State}
    {config : DevConfig.Config} {frame : DevProtocol.Frame} {r : DevRuntime.Response}
    (ok : TransferOK st)
    (ran : Fvapi.Store.DevRuntime.importFixture backend st config frame = .ok r) :
    TransferOK r.state := by
  unfold Fvapi.Store.DevRuntime.importFixture at ran
  exits
  all_goals tclose

theorem installCut_ok {st : DevRuntime.State} {config : DevConfig.Config} {header : Value}
    {r : DevRuntime.Response} (ok : TransferOK st)
    (ran : DevRuntime.ModelOps.installCut st config header = .ok r) : TransferOK r.state := by
  unfold DevRuntime.ModelOps.installCut at ran
  exits
  all_goals tclose

theorem installFaults_ok {st : DevRuntime.State} {config : DevConfig.Config} {header : Value}
    {r : DevRuntime.Response} (ok : TransferOK st)
    (ran : DevRuntime.ModelOps.installFaults st config header = .ok r) : TransferOK r.state := by
  unfold DevRuntime.ModelOps.installFaults at ran
  exits
  all_goals tclose

theorem crashOperation_ok {st : DevRuntime.State} {frame : DevProtocol.Frame}
    {r : DevRuntime.Response} (ok : TransferOK st)
    (ran : DevRuntime.ModelOps.crashOperation st frame = .ok r) : TransferOK r.state := by
  unfold DevRuntime.ModelOps.crashOperation at ran
  exits
  all_goals tclose

theorem enqueue_ok {st : DevRuntime.State} {config : DevConfig.Config} {root : SealedRoot}
    {header : Value} {r : DevRuntime.Response} (ok : TransferOK st)
    (ran : Fvapi.Store.DevRuntime.enqueue st config root header = .ok r) :
    TransferOK r.state := by
  unfold Fvapi.Store.DevRuntime.enqueue at ran
  exits
  all_goals tclose

theorem ticketOperation_ok {st : DevRuntime.State} {operation : String} {header : Value}
    {r : DevRuntime.Response} (ok : TransferOK st)
    (ran : Fvapi.Store.DevRuntime.ticketOperation st operation header = .ok r) :
    TransferOK r.state := by
  unfold Fvapi.Store.DevRuntime.ticketOperation at ran
  exits
  all_goals tclose

theorem stage_ok {st : DevRuntime.State} {header : Value} {atts : List DevProtocol.Attachment}
    {r : DevRuntime.Response} (ok : TransferOK st)
    (ran : Fvapi.Store.DevRuntime.stage st header atts = .ok r) : TransferOK r.state := by
  unfold Fvapi.Store.DevRuntime.stage at ran
  exits
  all_goals tclose

end Model

section Evaluations

theorem pageOperation_ok (shape : FvapiSpec.Store.Formats.Sha256Output32) {st : DevRuntime.State}
    {config : DevConfig.Config} {operation : String} {header : Value} {continuing : Bool}
    {limit budget : Nat} {r : DevRuntime.Response} (ok : TransferOK st) (inv : ModelInv st)
    (modelSome : st.model.isSome = true)
    (notOpen : textAt header "op" ∉ ["init", "open", "recover"])
    (notMixed : operation ∉ ["batch", "drain"])
    (ran : Fvapi.Store.DevRuntime.pageOperation st config operation header continuing limit budget =
      .ok r) : TransferOK r.state := by
  unfold Fvapi.Store.DevRuntime.pageOperation at ran
  simp only [modelSome, ↓reduceIte] at ran
  exits
  all_goals first
    | tclose
    | exact evaluate_ok shape ran ok inv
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
theorem readOperation_ok (shape : FvapiSpec.Store.Formats.Sha256Output32) {st : DevRuntime.State}
    {config : DevConfig.Config} {root : SealedRoot} {operation : String} {header : Value}
    {r : DevRuntime.Response} (ok : TransferOK st) (inv : ModelInv st)
    (rootIs : st.root = some root) (notOpen : textAt header "op" ∉ ["init", "open", "recover"])
    (notMixed : operation ∉ ["batch", "drain"])
    (ran : Fvapi.Store.DevRuntime.readOperation st config root operation header = .ok r) :
    TransferOK r.state := by
  have modelSome : st.model.isSome = true := inv.rootModel (by rw [rootIs]; rfl)
  unfold Fvapi.Store.DevRuntime.readOperation at ran
  exits
  all_goals first
    | tclose
    | exact pageOperation_ok shape ok inv modelSome notOpen notMixed ran

theorem modelBatch_ok (shape : FvapiSpec.Store.Formats.Sha256Output32) {st : DevRuntime.State}
    {config : DevConfig.Config} {root : SealedRoot} {header : Value} {r : DevRuntime.Response}
    (ok : TransferOK st) (inv : ModelInv st) (cfgIs : st.config = some config)
    (opened : st.opened = true) (rootIs : st.root = some root)
    (notOpen : textAt header "op" ∉ ["init", "open", "recover"])
    (ran : Fvapi.Store.DevRuntime.modelBatch st config root header = .ok r) :
    TransferOK r.state := by
  have cfg := inv.config config cfgIs
  unfold Fvapi.Store.DevRuntime.modelBatch at ran
  exits
  all_goals first
    | tclose
    | exact evaluate_ok shape ran ok inv
        (batch_program_ok (sha256Shape shape) inv.view opened rootIs cfg cfgIs)
        notOpen

theorem modelDrainPrefix_ok (shape : FvapiSpec.Store.Formats.Sha256Output32)
    {config : DevConfig.Config} {root : SealedRoot} {request : Value} (fuel : Nat) :
    ∀ {st : DevRuntime.State} {selected : List PendingTicket} {r : DevRuntime.Response},
      TransferOK st → ModelInv st → st.config = some config → st.opened = true →
      st.root = some root → textAt request "op" ∉ ["init", "open", "recover"] →
      Fvapi.Store.DevRuntime.modelDrainPrefix fuel st config root request selected = .ok r →
      TransferOK r.state := by
  induction fuel with
  | zero =>
    intro st selected r _ _ _ _ _ _ ran
    simp only [Fvapi.Store.DevRuntime.modelDrainPrefix] at ran
    cases ran
  | succ fuel ih =>
    intro st selected r ok inv cfgIs opened rootIs notOpen ran
    have cfg := inv.config config cfgIs
    simp only [Fvapi.Store.DevRuntime.modelDrainPrefix] at ran
    exits
    all_goals first
      | tclose
      | exact evaluate_ok shape ran ok inv
          (batch_program_ok (sha256Shape shape) inv.view opened rootIs cfg cfgIs) notOpen
      | exact ih ok inv cfgIs opened rootIs notOpen ran

theorem settleDrain_ok {st : DevRuntime.State} {selected : List PendingTicket}
    {response r : DevRuntime.Response} (ok : TransferOK response.state)
    (ran : Fvapi.Store.DevRuntime.settleDrain st selected response = .ok r) :
    TransferOK r.state := by
  unfold Fvapi.Store.DevRuntime.settleDrain at ran
  exits
  all_goals tclose

theorem drain_ok (shape : FvapiSpec.Store.Formats.Sha256Output32) {st : DevRuntime.State}
    {config : DevConfig.Config} {root : SealedRoot} {header : Value} {request : Option Value}
    {r : DevRuntime.Response} (ok : TransferOK st) (inv : ModelInv st)
    (cfgIs : st.config = some config) (opened : st.opened = true) (rootIs : st.root = some root)
    (notOpen : textAt (request.getD header) "op" ∉ ["init", "open", "recover"])
    (ran : Fvapi.Store.DevRuntime.drain st config root header true request = .ok r) :
    TransferOK r.state := by
  unfold Fvapi.Store.DevRuntime.drain at ran
  cases poisoned : st.poisoned with
  | true =>
    simp only [poisoned, ↓reduceIte] at ran
    exits
    all_goals first
      | tclose
      | exact settleDrain_ok (by exact ok) ran
  | false =>
    simp only [poisoned, Bool.false_eq_true, ↓reduceIte] at ran
    exits
    all_goals first
      | tclose
      | exact modelDrainPrefix_ok shape _ ok inv cfgIs opened rootIs notOpen ran

theorem initStore_ok (shape : FvapiSpec.Store.Formats.Sha256Output32) {st : DevRuntime.State}
    {config : DevConfig.Config} {header : Value} {r : DevRuntime.Response} (ok : TransferOK st)
    (inv : ModelInv st) (cfgIs : st.config = some config)
    (ran : Fvapi.Store.DevRuntime.initStore .model st config header = .ok r) :
    TransferOK r.state := by
  have cfg := inv.config config cfgIs
  unfold Fvapi.Store.DevRuntime.initStore at ran
  obtain ⟨valid, validIs, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
  cases valid with
  | false =>
    simp only [Bool.false_eq_true, not_false_eq_true, ↓reduceIte] at ran
    tclose
  | true =>
    have valid := FvapiProof.Store.G4Driver.init_valid validIs
    simp only [not_true_eq_false, ↓reduceIte] at ran
    exits
    all_goals first
      | tclose
      | exact drive_ok shape ran ok inv.view
          ⟨fun root found => (by cases found; exact genesis_installed ‹_› valid.1 valid.2),
            fun _ => rfl, fun _ root found => (by
              cases found
              exact ⟨(genesis_founder ‹_›).symm, dataGrows_refl _⟩)⟩
          (fun c found => (by
            cases found
            exact ⟨cfg.clock, cfg.ids, cfg.cursors, cfg.temporaries, cfg.instances⟩))
          (fun mixed => (by rw [success_op] at mixed; exact absurd mixed (by decide)))
          (start_ok (held_ok inv cfg))

theorem openStore_ok (shape : FvapiSpec.Store.Formats.Sha256Output32) {st : DevRuntime.State}
    {config : DevConfig.Config} {header : Value} {r : DevRuntime.Response} (ok : TransferOK st)
    (inv : ModelInv st) (cfgIs : st.config = some config)
    (opening : textAt header "op" ∈ ["open", "recover"])
    (ran : Fvapi.Store.DevRuntime.openStore st config header = .ok r) : TransferOK r.state := by
  have cfg := inv.config config cfgIs
  unfold Fvapi.Store.DevRuntime.openStore at ran
  exits
  all_goals first
    | tclose
    | exact drive_ok shape ran ok inv.view inv.view inv.config
        (fun mixed => (by
          rw [success_op] at mixed
          exact absurd mixed (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at opening ⊢
            rcases opening with same | same <;> rw [same] <;> decide)))
        (opening_ok (held_ok inv cfg))

end Evaluations

section Close

theorem closeDrain_ok (shape : FvapiSpec.Store.Formats.Sha256Output32) {st : DevRuntime.State}
    {config : DevConfig.Config} {root : SealedRoot} {r : DevRuntime.Response}
    (ran : Fvapi.Store.DevRuntime.drain st config root
      (Value.object [("op", .str "drain"), ("blobs", .arr [])]) true
      (some (Value.object [("op", .str "close"), ("blobs", .arr [])])) = .ok r)
    (ok : TransferOK st) (inv : ModelInv st) (cfgIs : st.config = some config)
    (opened : st.opened = true) (rootIs : st.root = some root) : TransferOK r.state :=
  drain_ok shape ok inv cfgIs opened rootIs (by exact closing_notOpen) ran

theorem closeQueue_ok (shape : FvapiSpec.Store.Formats.Sha256Output32) (n : Nat) :
    ∀ {st st' : DevRuntime.State} {paused : Option ObserveReply.Reply}, TransferOK st →
      ModelInv st → Fvapi.Store.DevRuntime.closeQueue n st = .ok (st', paused) →
        TransferOK st' := by
  induction n with
  | zero =>
    intro st st' paused ok inv ran
    simp only [Fvapi.Store.DevRuntime.closeQueue] at ran
    split at ran
    · simp only [Except.ok.injEq, Prod.mk.injEq] at ran
      obtain ⟨rfl, -⟩ := ran
      exact ok
    · cases ran
  | succ n ih =>
    intro st st' paused ok inv ran
    simp only [Fvapi.Store.DevRuntime.closeQueue] at ran
    cases opened : st.opened with
    | false =>
      simp only [opened, Bool.false_eq_true, not_false_eq_true, ↓reduceIte] at ran
      exits
      all_goals first
        | exact (throw_ne_ok ran).elim
        | exact (throw_ne_ok ‹_›).elim
        | (simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ran
           obtain ⟨rfl, -⟩ := ran
           exact ok)
    | true =>
      have modelSome : st.model.isSome = true := inv.rootModel (inv.view.present opened)
      simp only [opened, modelSome, not_true_eq_false, ↓reduceIte] at ran
      exits
      all_goals first
        | exact (throw_ne_ok ran).elim
        | exact (throw_ne_ok ‹_›).elim
        | (simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ran
           obtain ⟨rfl, -⟩ := ran
           first
             | with_reducible exact ok
             | exact closeDrain_ok shape ‹_› ok inv ‹_› opened ‹_›)
        | exact ih (closeDrain_ok shape ‹_› ok inv ‹_› opened ‹_›)
            (closeDrain_minv (sha256Shape shape) ‹_› inv ‹_› opened ‹_›) ran

theorem closeStore_ok (shape : FvapiSpec.Store.Formats.Sha256Output32) {st : DevRuntime.State}
    {header : Value} {r : DevRuntime.Response} (ok : TransferOK st) (inv : ModelInv st)
    (ran : Fvapi.Store.DevRuntime.closeStore st header = .ok r) : TransferOK r.state := by
  unfold Fvapi.Store.DevRuntime.closeStore at ran
  obtain ⟨valid, -, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
  try dsimp only at ran
  split at ran
  · tclose
  · split at ran
    · tclose
    · obtain ⟨⟨settled, paused⟩, closed, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
      have settledInv := closeQueue_minv (sha256Shape shape) _ inv closed
      have ok := closeQueue_ok shape _ ok inv closed
      try dsimp only at ran
      exits
      all_goals first
        | tclose
        | (simp only [pure, Except.pure, Except.ok.injEq] at ran
           subst ran
           exact ok)
        | exact drive_ok shape ran ok settledInv.view (closedView settledInv.view)
            settledInv.config
            (fun mixed => (by rw [success_op] at mixed; exact absurd mixed (by decide)))
            (closing_ok (settledInv.machine _ ‹_›))

theorem continueOperation_ok (shape : FvapiSpec.Store.Formats.Sha256Output32)
    {st : DevRuntime.State} {header : Value}
    {finish : (Value → Value) → DevRuntime.Deferred → DevRuntime.Response →
      Except DevRuntime.Trap DevRuntime.Response} {r : DevRuntime.Response}
    (ran : DevRuntime.ModelOps.continueOperation st header finish = .ok r) (ok : TransferOK st)
    (inv : ModelInv st)
    (finishOk : ∀ wrap p resp r, TransferOK resp.state → ModelInv resp.state →
      finish wrap p resp = .ok r → TransferOK r.state) : TransferOK r.state := by
  unfold DevRuntime.ModelOps.continueOperation at ran
  exits
  all_goals first
    | tclose
    | (simp only [pure, Except.pure, Except.ok.injEq] at ran
       subst ran
       have resumed := resume_inv machineLaws inv.view (inv.pending _ ‹_›)
         (stopped_ok (inv.machine _ ‹_›)) ‹_›
       have resumedOk := resume_ok shape ok inv.view (inv.pending _ ‹_›)
         (stopped_ok (inv.machine _ ‹_›)) ‹_›
       have finished := finishOk _ _ _ _ resumedOk resumed ‹_›
       exact finished)

theorem continueClose_ok (shape : FvapiSpec.Store.Formats.Sha256Output32)
    {st : DevRuntime.State} {header : Value} {r : DevRuntime.Response}
    (ran : DevRuntime.ModelOps.continueOperation st header DevRuntime.finishRun = .ok r)
    (ok : TransferOK st) (inv : ModelInv st) : TransferOK r.state :=
  continueOperation_ok shape ran ok inv (fun wrap p resp r' respOk respInv fin => by
    unfold DevRuntime.finishRun at fin
    split at fin
    · exact closeStore_ok shape respOk respInv fin
    · split at fin
      · exact finishExport_ok respOk fin
      · simp only [pure, Except.pure, Except.ok.injEq] at fin
        subst fin
        exact respOk)

end Close

section Dispatch

theorem config_at {st : DevRuntime.State} {config : DevConfig.Config} (inv : ModelInv st)
    (h : st.config = some config) : ConfigOK config := inv.config config h

theorem release_ok {st : DevRuntime.State} {transfer : DevTransfer.Transfer} {header : Value}
    {r : DevRuntime.Response} (ok : TransferOK st)
    (ran : Fvapi.Store.DevRuntime.diagnosticRelease st transfer header = .ok r) :
    TransferOK r.state := by
  unfold Fvapi.Store.DevRuntime.diagnosticRelease at ran
  exits
  all_goals tclose

/-- A page request on the held transfer: an eager one stays without a source, a ready one stays
ready (`page_served`). -/
theorem page_ok (shape : FvapiSpec.Store.Formats.Sha256Output32) {st : DevRuntime.State}
    {transfer : DevTransfer.Transfer} {header : Value} {r : DevRuntime.Response}
    (ok : TransferOK st) (held : st.transfer = some transfer)
    (ran : Fvapi.Store.DevRuntime.diagnosticPage st transfer header = .ok r) :
    TransferOK r.state := by
  cases hs : transfer.source with
  | some source =>
    obtain ⟨r', h, _, _, _, _, ⟨_, _, _, _, _, _, ready, out⟩ | ⟨_, out⟩⟩ :=
      page_served shape (ok transfer held (by rw [hs]; rfl)) st header
    · rw [h] at ran
      cases ran
      intro t ht _
      have same : r.state = _ := congrArg Prod.fst out
      rw [same] at ht
      cases ht
      exact ready
    · rw [h] at ran
      cases ran
      exact same_ok ok (congrArg (fun o => o.1.transfer) out)
  | none =>
    unfold Fvapi.Store.DevRuntime.diagnosticPage at ran
    simp only [hs] at ran
    exits
    all_goals first
      | exact (throw_ne_ok ran).elim
      | exact (throw_ne_ok ‹_›).elim
      | (simp only [pure, Except.pure, Except.ok.injEq] at ran
         subst ran
         first
           | exact unsourced_ok rfl rfl
           | exact same_ok ok rfl)

set_option hygiene false in
/-- One model `dispatchOperation` leaf `h` (its equation, or `‹_›` once the reply is fixed). -/
local macro "mstep " h:term : tactic => `(tactic| (
  first
    | (with_reducible exact configure_ok ok $h)
    | (with_reducible exact importFixture_ok ok $h)
    | (with_reducible exact observe_ok shape ok inv (config_at inv ‹_›) $h)
    | (with_reducible exact installCut_ok ok $h)
    | (with_reducible exact continueClose_ok shape $h ok inv)
    | (with_reducible exact crashOperation_ok ok $h)
    | (with_reducible exact installFaults_ok ok $h)
    | (with_reducible exact clock_ok ok $h)
    | (with_reducible exact initStore_ok shape ok inv ‹_› $h)
    | (with_reducible exact openStore_ok shape ok inv ‹_› (opening_mem ‹_›) $h)
    | (with_reducible exact closeStore_ok shape ok inv $h)
    | (with_reducible exact pausedExport_ok ok $h)
    | (with_reducible exact readOperation_ok shape ok inv ‹_› (notOpening ‹_› ‹_›)
                             (by first | decide | (rw [‹textAt _ "op" = _›]; decide)) $h)
    | (with_reducible exact enqueue_ok ok $h)
    | (with_reducible exact ticketOperation_ok ok $h)
    | (with_reducible exact stage_ok ok $h)
    | (with_reducible exact exportFixture_ok shape ok inv $h)
    | (with_reducible exact modelBatch_ok shape ok inv ‹_› (Decidable.of_not_not ‹_›) ‹_›
                             (notOpening ‹_› ‹_›) $h)
    | exact continueClose_ok shape $h ok inv))

theorem drainHeader_ok (shape : FvapiSpec.Store.Formats.Sha256Output32)
    {st : DevRuntime.State} {config : DevConfig.Config} {root : SealedRoot} {header : Value}
    {r : DevRuntime.Response}
    (ran : Fvapi.Store.DevRuntime.drain st config root header true none = .ok r)
    (ok : TransferOK st) (inv : ModelInv st) (cfgIs : st.config = some config)
    (opened : st.opened = true) (rootIs : st.root = some root)
    (notOpen : textAt header "op" ∉ ["init", "open", "recover"]) : TransferOK r.state :=
  drain_ok shape ok inv cfgIs opened rootIs (by exact notOpen) ran

set_option backward.split false in
theorem dispatchOperation_ok (shape : FvapiSpec.Store.Formats.Sha256Output32)
    {st : DevRuntime.State} {frame : DevProtocol.Frame} {r : DevRuntime.Response}
    (ok : TransferOK st) (inv : ModelInv st)
    (ran : Fvapi.Store.DevRuntime.dispatchOperation .model st frame = .ok r) :
    TransferOK r.state := by
  unfold Fvapi.Store.DevRuntime.dispatchOperation at ran
  cases pend : st.pending with
  | none =>
    simp only [pend, Option.isSome_none, Bool.false_eq_true, false_and, ↓reduceIte] at ran
    exits
    all_goals first
      | exact (throw_ne_ok ran).elim
      | exact (throw_ne_ok ‹_›).elim
      | mstep ran
      | (rw [model_of_root inv ‹_›] at ran
         exact drainHeader_ok shape ran ok inv ‹_› (Decidable.of_not_not ‹_›) ‹_›
           (notOpening ‹_› ‹_›))
      | (simp only [pure, Except.pure, Except.ok.injEq] at ran
         subst ran
         first
           | exact same_ok ok rfl
           | mstep ‹_›)
  | some p =>
    simp only [pend, Option.isSome_some, true_and] at ran
    by_cases mem : textAt frame.header "op" ∈ ["observe", "export", "crash", "continue"]
    case neg =>
      simp only [mem, not_false_eq_true, ↓reduceIte] at ran
      exits
      all_goals tclose
    case pos =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with op | op | op | op <;>
        simp only [op, List.mem_cons, List.not_mem_nil, or_false, or_true, not_true_eq_false,
          ↓reduceIte] at ran <;>
        exits <;>
        first
          | exact (throw_ne_ok ran).elim
          | exact (throw_ne_ok ‹_›).elim
          | mstep ran
          | (simp only [pure, Except.pure, Except.ok.injEq] at ran
             subst ran
             first
               | exact same_ok ok rfl
               | mstep ‹_›)

theorem dispatch_ok (shape : FvapiSpec.Store.Formats.Sha256Output32) {st : DevRuntime.State}
    {frame : DevProtocol.Frame} {r : DevRuntime.Response} (ok : TransferOK st) (inv : ModelInv st)
    (ran : DevRuntime.dispatch .model st frame = .ok r) : TransferOK r.state := by
  have dropped : TransferOK { st with transfer := none } := none_ok rfl
  have droppedInv : ModelInv { st with transfer := none } :=
    modelInv_congr inv rfl rfl rfl rfl rfl rfl rfl
  unfold DevRuntime.dispatch at ran
  exits
  all_goals first
    | exact (throw_ne_ok ran).elim
    | exact (throw_ne_ok ‹_›).elim
    | (with_reducible exact dispatchOperation_ok shape ok inv ran)
    | (with_reducible exact dispatchOperation_ok shape dropped droppedInv ran)
    | (simp only [pure, Except.pure, Except.ok.injEq] at ran
       subst ran
       first
         | (with_reducible_and_instances exact page_ok shape ok ‹_› ‹_›)
         | (with_reducible exact release_ok ok ‹_›)
         | (with_reducible exact dispatchOperation_ok shape ok inv ‹_›)
         | (with_reducible exact dispatchOperation_ok shape dropped droppedInv ‹_›)
         | exact same_ok ok rfl)

/-- Every state the model backend reaches holds a ready transfer, an eager one or none. -/
theorem modelReached_ok (shape : FvapiSpec.Store.Formats.Sha256Output32) {st : DevRuntime.State}
    (reached : ModelReached st) : TransferOK st := by
  induction reached with
  | empty => exact none_ok rfl
  | step next prior ran ih =>
    exact same_ok (dispatch_ok shape ih (modelReached_inv (sha256Shape shape) prior) ran) rfl

end Dispatch

/-! ## The operations, pure backend -/

section Pure

theorem pureObserve_ok (shape : FvapiSpec.Store.Formats.Sha256Output32) {st : DevRuntime.State}
    {config : DevConfig.Config} {header : Value} {r : DevRuntime.Response} (ok : TransferOK st)
    (ran : Fvapi.Store.DevRuntime.observe .pure st config header = .ok r) :
    TransferOK r.state := by
  have ran := observe_seam ran
  unfold Fvapi.Store.DevRuntime.observeWith at ran
  exits
  all_goals first
    | (simp only [pure, Except.pure, Except.ok.injEq] at ran
       subst ran
       exact started_ok shape ‹_› observe_wraps (by intro _ found; cases found))
    | tclose

theorem apply_ok {st : DevRuntime.State} {config : DevConfig.Config} {root : SealedRoot}
    {header : Value} {r : DevRuntime.Response} (ok : TransferOK st)
    (ran : Fvapi.Store.DevRuntime.apply st config root header = .ok r) :
    TransferOK r.state := by
  unfold Fvapi.Store.DevRuntime.apply Fvapi.Store.DevRuntime.applyWith at ran
  exits
  all_goals tclose

theorem runBatch_ok {st : DevRuntime.State} {config : DevConfig.Config} {root : SealedRoot}
    {header : Value} {commands : List Value} {r : DevRuntime.Response} (ok : TransferOK st)
    (ran : Fvapi.Store.DevRuntime.runBatch st config root header commands = .ok (some r)) :
    TransferOK r.state := by
  unfold Fvapi.Store.DevRuntime.runBatch at ran
  exits
  all_goals first
    | exact (throw_ne_ok ran).elim
    | (simp only [pure, Except.pure, Except.ok.injEq, reduceCtorEq] at ran; done)
    | (simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at ran
       subst ran
       exact same_ok ok rfl)

theorem batch_ok {st : DevRuntime.State} {config : DevConfig.Config} {root : SealedRoot}
    {header : Value} {r : DevRuntime.Response} (ok : TransferOK st)
    (ran : Fvapi.Store.DevRuntime.batch st config root header = .ok r) :
    TransferOK r.state := by
  unfold Fvapi.Store.DevRuntime.batch at ran
  exits
  all_goals first
    | tclose
    | (simp only [pure, Except.pure, Except.ok.injEq] at ran
       subst ran
       exact runBatch_ok ok ‹_›)

theorem pureInit_ok {st : DevRuntime.State} {config : DevConfig.Config} {header : Value}
    {r : DevRuntime.Response} (ok : TransferOK st)
    (ran : Fvapi.Store.DevRuntime.initStore .pure st config header = .ok r) :
    TransferOK r.state := by
  unfold Fvapi.Store.DevRuntime.initStore at ran
  exits
  all_goals tclose

theorem purePage_ok {st : DevRuntime.State} {config : DevConfig.Config} {operation : String}
    {header : Value} {continuing : Bool} {limit budget : Nat} {r : DevRuntime.Response}
    (ok : TransferOK st) (inv : PureInv st)
    (ran : Fvapi.Store.DevRuntime.pageOperation st config operation header continuing limit budget =
      .ok r) : TransferOK r.state := by
  unfold Fvapi.Store.DevRuntime.pageOperation at ran
  simp only [inv.model, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at ran
  exits
  all_goals tclose

set_option backward.split false in
theorem pureRead_ok {st : DevRuntime.State} {config : DevConfig.Config} {root : SealedRoot}
    {operation : String} {header : Value} {r : DevRuntime.Response} (ok : TransferOK st)
    (inv : PureInv st)
    (ran : Fvapi.Store.DevRuntime.readOperation st config root operation header = .ok r) :
    TransferOK r.state := by
  unfold Fvapi.Store.DevRuntime.readOperation at ran
  exits
  all_goals first
    | tclose
    | exact purePage_ok ok inv ran

theorem pureDrainPrefix_ok {st : DevRuntime.State} {config : DevConfig.Config}
    {root : SealedRoot} (ok : TransferOK st) (fuel : Nat) :
    ∀ {selected : List PendingTicket} {r : DevRuntime.Response},
      Fvapi.Store.DevRuntime.pureDrainPrefix fuel st config root selected = .ok r →
      TransferOK r.state := by
  induction fuel with
  | zero =>
    intro selected r ran
    simp only [Fvapi.Store.DevRuntime.pureDrainPrefix, reduceCtorEq] at ran
  | succ fuel ih =>
    intro selected r ran
    simp only [Fvapi.Store.DevRuntime.pureDrainPrefix] at ran
    exits
    all_goals first
      | exact (throw_ne_ok ran).elim
      | exact (throw_ne_ok ‹_›).elim
      | exact ih ran
      | (simp only [pure, Except.pure, Except.ok.injEq] at ran
         subst ran
         exact settleDrain_ok (runBatch_ok ok ‹_›) ‹_›)

theorem pureDrain_ok {st : DevRuntime.State} {config : DevConfig.Config} {root : SealedRoot}
    {header : Value} {request : Option Value} {r : DevRuntime.Response} (ok : TransferOK st)
    (ran : Fvapi.Store.DevRuntime.drain st config root header false request = .ok r) :
    TransferOK r.state := by
  unfold Fvapi.Store.DevRuntime.drain at ran
  simp only [Bool.false_eq_true, ↓reduceIte] at ran
  exits
  all_goals first
    | tclose
    | exact settleDrain_ok (by exact ok) ran
    | exact pureDrainPrefix_ok ok _ ran

theorem pureCloseQueue_ok (shape : FvapiSpec.Store.Formats.Sha256Output32) (n : Nat) :
    ∀ {st st' : DevRuntime.State} {paused : Option ObserveReply.Reply}, TransferOK st →
      PureInv st → Fvapi.Store.DevRuntime.closeQueue n st = .ok (st', paused) →
        TransferOK st' := by
  induction n with
  | zero =>
    intro st st' paused ok _ ran
    simp only [Fvapi.Store.DevRuntime.closeQueue] at ran
    split at ran
    · simp only [Except.ok.injEq, Prod.mk.injEq] at ran
      obtain ⟨rfl, -⟩ := ran
      exact ok
    · cases ran
  | succ n ih =>
    intro st st' paused ok inv ran
    simp only [Fvapi.Store.DevRuntime.closeQueue, inv.model, Option.isSome_none] at ran
    exits
    all_goals first
      | exact (throw_ne_ok ran).elim
      | (simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ran
         obtain ⟨rfl, -⟩ := ran
         first
           | exact ok
           | exact pureDrain_ok ok ‹_›)
      | exact ih (pureDrain_ok ok ‹_›) (drain_inv (sha256Shape shape) inv ‹_› ‹_›) ran

theorem pureClose_ok (shape : FvapiSpec.Store.Formats.Sha256Output32) {st : DevRuntime.State}
    {header : Value} {r : DevRuntime.Response} (ok : TransferOK st) (inv : PureInv st)
    (ran : Fvapi.Store.DevRuntime.closeStore st header = .ok r) : TransferOK r.state := by
  unfold Fvapi.Store.DevRuntime.closeStore at ran
  obtain ⟨checked, -, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
  try dsimp only at ran
  split at ran
  · tclose
  · split at ran
    · tclose
    · obtain ⟨⟨settled, paused⟩, closed, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
      have settledOk := pureCloseQueue_ok shape _ ok inv closed
      have settledInv := closeQueue_inv (sha256Shape shape) _ inv closed
      try dsimp only at ran
      simp only [settledInv.model] at ran
      exits
      all_goals
        simp only [pure, Except.pure, Except.ok.injEq] at ran
        subst ran
        exact same_ok settledOk rfl

set_option hygiene false in
/-- One pure `dispatchOperation` leaf `h`. -/
local macro "pstep " h:term : tactic => `(tactic| (
  first
    | (with_reducible exact configure_ok ok $h)
    | (with_reducible exact importFixture_ok ok $h)
    | (with_reducible exact pureObserve_ok shape ok $h)
    | (with_reducible exact clock_ok ok $h)
    | (with_reducible exact pureInit_ok ok $h)
    | (with_reducible exact pureClose_ok shape ok inv $h)
    | (with_reducible exact pureRead_ok ok inv $h)
    | (with_reducible exact enqueue_ok ok $h)
    | (with_reducible exact pureDrain_ok ok $h)
    | (with_reducible exact ticketOperation_ok ok $h)
    | (with_reducible exact stage_ok ok $h)
    | (with_reducible exact exportPure_ok ok inv.model $h)
    | (with_reducible exact apply_ok ok $h)
    | (with_reducible exact batch_ok ok $h)))

set_option backward.split false in
theorem pureOperation_ok (shape : FvapiSpec.Store.Formats.Sha256Output32)
    {st : DevRuntime.State} {frame : DevProtocol.Frame} {r : DevRuntime.Response}
    (ok : TransferOK st) (inv : PureInv st)
    (ran : Fvapi.Store.DevRuntime.dispatchOperation .pure st frame = .ok r) :
    TransferOK r.state := by
  unfold Fvapi.Store.DevRuntime.dispatchOperation at ran
  simp only [inv.pending, inv.model, Option.isSome_none, Bool.false_eq_true, false_and,
    ↓reduceIte] at ran
  exits
  all_goals first
    | exact (throw_ne_ok ran).elim
    | exact (throw_ne_ok ‹_›).elim
    | pstep ran
    | (simp only [pure, Except.pure, Except.ok.injEq] at ran
       subst ran
       first
         | exact same_ok ok rfl
         | pstep ‹_›)

theorem pureDispatch_ok (shape : FvapiSpec.Store.Formats.Sha256Output32) {st : DevRuntime.State}
    {frame : DevProtocol.Frame} {r : DevRuntime.Response} (ok : TransferOK st) (inv : PureInv st)
    (ran : DevRuntime.dispatch .pure st frame = .ok r) : TransferOK r.state := by
  have dropped : TransferOK { st with transfer := none } := none_ok rfl
  have droppedInv : PureInv { st with transfer := none } := pureInv_congr inv rfl rfl rfl rfl rfl
  unfold DevRuntime.dispatch at ran
  exits
  all_goals first
    | exact (throw_ne_ok ran).elim
    | exact (throw_ne_ok ‹_›).elim
    | (with_reducible exact pureOperation_ok shape ok inv ran)
    | (with_reducible exact pureOperation_ok shape dropped droppedInv ran)
    | (simp only [pure, Except.pure, Except.ok.injEq] at ran
       subst ran
       first
         | (with_reducible_and_instances exact page_ok shape ok ‹_› ‹_›)
         | (with_reducible exact release_ok ok ‹_›)
         | (with_reducible exact pureOperation_ok shape ok inv ‹_›)
         | (with_reducible exact pureOperation_ok shape dropped droppedInv ‹_›)
         | exact same_ok ok rfl)

/-- Every state the pure backend reaches holds a ready transfer, an eager one or none. -/
theorem reached_ok (shape : FvapiSpec.Store.Formats.Sha256Output32) {st : DevRuntime.State}
    (reached : Reached st) : TransferOK st := by
  induction reached with
  | empty => exact none_ok rfl
  | step next prior ran ih =>
    exact same_ok (pureDispatch_ok shape ih (reached_inv (sha256Shape shape) prior) ran) rfl

end Pure

/-! ## The shipped session, both simulated backends -/

section Session

/-- The states the shipped session loop reaches: `serve`'s steps over `dispatchStreamed` (any batch
size, any transfer counter). -/
inductive Session (backend : DevRuntime.Backend) : DevRuntime.State → Prop
  | empty : Session backend {}
  | step {st s' : DevRuntime.State} {frame : DevProtocol.Frame}
      {plan : Fvapi.Store.ObservePage.FramePlan} (batch next : Nat) : Session backend st →
      DevRuntime.dispatchStreamed backend batch st frame = .ok (s', plan) →
      Session backend { s' with transferNext := next }

/-- The states the materializing `dispatch` reaches; the native backend is no simulation. -/
def ReachedOn : DevRuntime.Backend → DevRuntime.State → Prop
  | .pure, st => Reached st
  | .model, st => ModelReached st
  | .native _, _ => False

/-- The two backends whose driver invariants are proved. -/
def Simulated (backend : DevRuntime.Backend) : Prop :=
  backend = .pure ∨ backend = .model

theorem reachedOn_ok (shape : FvapiSpec.Store.Formats.Sha256Output32)
    {backend : DevRuntime.Backend} {st : DevRuntime.State} (reached : ReachedOn backend st) :
    TransferOK st := by
  cases backend with
  | pure => exact reached_ok shape reached
  | model => exact modelReached_ok shape reached
  | native _ => exact reached.elim

variable (S : FvapiProof.Store.N26Emit.StreamedSha)
  (shape : FvapiSpec.Store.Formats.Sha256Output32) {backend : DevRuntime.Backend}
  (simulated : Simulated backend)
include S shape simulated

/-- The streamed session reaches the materializing dispatch's states alone. -/
theorem session_reached {st : DevRuntime.State} (session : Session backend st) :
    ReachedOn backend st := by
  induction session with
  | empty => rcases simulated with rfl | rfl <;> exact .empty
  | step batch next _ ran ih =>
    obtain ⟨r, plain, rfl, -⟩ := FvapiProof.Store.N26Dispatch.dispatchStreamed_bytes S shape
      backend batch _ _ (fun t ht hs => (reachedOn_ok shape ih t ht hs).held) ran
    rcases simulated with rfl | rfl
    · exact .step next ih plain
    · exact .step next ih plain

/-- SW-N26 end to end, with no premise on the held transfer: at every state the shipped session
reaches, a streamed step has `dispatch`'s outcome, and its plan's bytes, whatever the reply's kind,
are the frozen `writeFrame`'s for `dispatch`'s reply. -/
theorem session_bytes {st s' : DevRuntime.State} {batch : Nat} {frame : DevProtocol.Frame}
    {plan : Fvapi.Store.ObservePage.FramePlan} (session : Session backend st)
    (ran : DevRuntime.dispatchStreamed backend batch st frame = .ok (s', plan)) :
    ∃ r, DevRuntime.dispatch backend st frame = .ok r ∧ r.state = s' ∧
      r.reply.denote = plan.denote ∧
      FvapiProof.Store.N26Dispatch.planBytes plan =
        FvapiProof.Store.N26Emit.frameBytes r.reply.denote.1 r.reply.denote.2 :=
  FvapiProof.Store.N26Dispatch.dispatchStreamed_bytes S shape backend batch st frame
    (fun t ht hs => (reachedOn_ok shape (session_reached S shape simulated session) t ht hs).held)
    ran

/-- B3 end to end: at every state the shipped session reaches, every page request that passes the
transport checks on a sourced transfer is answered: the contract's page for a section it holds, the
typed `invalid` otherwise, never a trap. -/
theorem session_served {st : DevRuntime.State} (session : Session backend st) (batch : Nat)
    {frame : DevProtocol.Frame} {t : DevTransfer.Transfer}
    (page : FvapiProof.Store.N26Dispatch.PageFrame frame) (held : st.transfer = some t)
    (sourced : t.source.isSome = true) :
    ∃ s' plan, DevRuntime.dispatchStreamed backend batch st frame = .ok (s', plan) ∧
      Answer t st frame.header (s', plan.denote) :=
  FvapiProof.Store.N26Dispatch.dispatchStreamed_served S shape backend batch page held sourced
    (reachedOn_ok shape (session_reached S shape simulated session) t held sourced)

end Session

/-! ## G4 at the shipped session's states -/

section Roots

variable (S : FvapiProof.Store.N26Emit.StreamedSha)
  (shape : FvapiSpec.Store.Formats.Sha256Output32)
include S shape

/-- `G4Driver.reached_root` for the shipped loop, pure backend: every root a session holds is
`Installed`, its founder = the driver's, the staged data grows from its data. -/
theorem session_root {st : DevRuntime.State} {root : SealedRoot} (session : Session .pure st)
    (rootIs : st.root = some root) :
    Installed hash root ∧ st.founder = root.state.founder ∧ DataGrows root.data st.staged :=
  reached_root (sha256Shape shape) (session_reached S shape (.inl rfl) session) rootIs

/-- `G4ModelDriver.modelReached_root` for the shipped loop, model backend. -/
theorem session_modelRoot {st : DevRuntime.State} {root : SealedRoot} (session : Session .model st)
    (rootIs : st.root = some root) :
    Installed hash root ∧ (st.opened = true →
      st.founder = root.state.founder ∧ DataGrows root.data st.staged) :=
  modelReached_root (sha256Shape shape) (session_reached S shape (.inr rfl) session) rootIs

end Roots

#print axioms reached_ok
#print axioms modelReached_ok
#print axioms session_reached
#print axioms session_bytes
#print axioms session_served
#print axioms session_root
#print axioms session_modelRoot

end FvapiProof.Store.N26Transfers
