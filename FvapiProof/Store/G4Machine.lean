import FvapiProof.Store.G4Model
import FvapiProof.Store.Opening

open private Fvapi.Store.ModelIO.action Fvapi.Store.ModelIO.transition Fvapi.Store.ModelIO.emit
  Fvapi.Store.ModelIO.perform Fvapi.Store.ModelIO.fillEntropy Fvapi.Store.ModelIO.openDescription
  from Fvapi.Store.ModelIO

/-! Store walks G4 (driver transport), model backend, the machine laws (`G4Model.MachineLaws`):
every step of the model interpreter keeps `MachineOK` — its result machine and the machine an
operation failure carries. Goal-directed: `Safe post r` = an `.ok` result meets `post`, an
operation failure's machine is `MachineOK`, diagnostics and usage traps are unconstrained. -/
namespace FvapiProof.Store.G4Machine

open Fvapi.Store FvapiProof.Store.G4Step FvapiProof.Store.G4Model

/-- The hash of the world this file speaks about. -/
local notation "hash" => ModelIO.World.hash ModelTables.Tables

set_option hygiene false in
/-- A leaf machine built from the latest `MachineOK` machine by non-invariant fields (the base is
fixed first: `rfl` alone would unify it with the leaf). -/
local macro "frame_close" : tactic => `(tactic| (
  have frameBase := ‹MachineOK _›
  exact frame_ok frameBase rfl rfl rfl rfl rfl rfl rfl rfl (by
    first
      | exact frameBase.persistence
      | exact FvapiProof.Store.N22Unique.tables_withLock_runtime frameBase.persistence _
      | exact FvapiProof.Store.N22Unique.tables_withRoot_runtime frameBase.persistence _)))

set_option hygiene false in
/-- `frame_close`, the entropy fields allowed to become valid values (`none`, `unavailable`). -/
local macro "machine_close" : tactic => `(tactic| (
  have frameBase := ‹MachineOK _›
  refine frame_ok' frameBase rfl rfl rfl rfl ?_ ?_ rfl rfl (by
    first
      | exact frameBase.persistence
      | exact FvapiProof.Store.N22Unique.tables_withLock_runtime frameBase.persistence _
      | exact FvapiProof.Store.N22Unique.tables_withRoot_runtime frameBase.persistence _)
  · first
      | exact frameBase.lastFact
      | (intro _ found; cases found; done)
      | (intro _ found; cases found; trivial)
      | (intro _ found; cases found; exact getD_valid frameBase.entropyActive)
  · first
      | exact frameBase.entropyActive
      | (intro _ found; cases found; done)))

set_option hygiene false in
/-- Goal-directed split of an interpreter do-block into its exits. -/
local macro "wp" : tactic => `(tactic| (
  repeat' (first
    | (with_reducible apply safe_bind)
    | (with_reducible apply emit_safe)
    | (with_reducible apply safe_operation)
    | (with_reducible apply safe_diagnostic)
    | (with_reducible apply safe_usage)
    | (with_reducible apply safe_pure)
    | split
    | (dsimp only))))

set_option hygiene false in
/-- Goal-directed split of `perform`'s do-block; a transition hands its successor `MachineOK`. -/
local macro "pwp" : tactic => `(tactic| (
  repeat' (first
    | (with_reducible apply rets_transition)
    | (with_reducible apply rets_fill)
    | (with_reducible apply rets_throw)
    | (with_reducible apply rets_pure)
    | (with_reducible apply rets_bind)
    | (dsimp only)
    | split
    | (intro _ _)
    | (with_reducible apply rets_any))))

section Frame

/-- A machine agreeing with a `MachineOK` one on the invariant's fields is `MachineOK`. -/
theorem frame_ok {m m' : ModelIO.Machine} (ok : MachineOK m) (ids : m'.ids = m.ids)
    (cursors : m'.cursors = m.cursors) (temporaries : m'.temporaries = m.temporaries)
    (instances : m'.instances = m.instances) (lastFact : m'.lastFact = m.lastFact)
    (entropyActive : m'.entropyActive = m.entropyActive)
    (openedRoot : m'.openedRoot = m.openedRoot) (acquisition : m'.acquisition = m.acquisition)
    (persistence : FvapiProof.Store.N22Unique.RuntimeInv m'.persistence.core) :
    MachineOK m' where
  ids := ids ▸ ok.ids
  cursors := cursors ▸ ok.cursors
  temporaries := temporaries ▸ ok.temporaries
  instances := instances ▸ ok.instances
  lastFact := fun f found => ok.lastFact f (lastFact ▸ found)
  entropyActive := fun f found => ok.entropyActive f (entropyActive ▸ found)
  openedRoot := fun r found => ok.openedRoot r (openedRoot ▸ found)
  acquisition := fun a found => ok.acquisition a (acquisition ▸ found)
  persistence := persistence


/-- `frame_ok` with the entropy fields given by validity instead of equality. -/
theorem frame_ok' {m m' : ModelIO.Machine} (ok : MachineOK m) (ids : m'.ids = m.ids)
    (cursors : m'.cursors = m.cursors) (temporaries : m'.temporaries = m.temporaries)
    (instances : m'.instances = m.instances) (lastFact : ∀ f, m'.lastFact = some f → FactValid f)
    (entropyActive : ∀ f, m'.entropyActive = some f → FactValid f)
    (openedRoot : m'.openedRoot = m.openedRoot) (acquisition : m'.acquisition = m.acquisition)
    (persistence : FvapiProof.Store.N22Unique.RuntimeInv m'.persistence.core) :
    MachineOK m' where
  ids := ids ▸ ok.ids
  cursors := cursors ▸ ok.cursors
  temporaries := temporaries ▸ ok.temporaries
  instances := instances ▸ ok.instances
  lastFact := lastFact
  entropyActive := entropyActive
  openedRoot := fun r found => ok.openedRoot r (openedRoot ▸ found)
  acquisition := fun a found => ok.acquisition a (acquisition ▸ found)
  persistence := persistence

theorem transition_ok {m m' : ModelIO.Machine} {op : PersistenceOp} (ok : MachineOK m)
    (ran : Fvapi.Store.ModelIO.transition m op = .ok m') : MachineOK m' := by
  unfold Fvapi.Store.ModelIO.transition at ran
  split at ran
  · cases ran
  · rename_i p stepped
    cases ran
    exact frame_ok ok rfl rfl rfl rfl rfl rfl rfl rfl
      (FvapiProof.Store.N22Unique.tables_step_runtime ok.persistence stepped)

end Frame

section Safe

/-- An interpreter result: `.ok` meets `post`; an operation failure carries a `MachineOK` machine;
diagnostics + usage traps (internal defects, driver misuse) are unconstrained. -/
def Safe {α : Type} (post : α → Prop) : Except ModelIO.Failure α → Prop
  | .ok a => post a
  | .error (.operation _ m) => MachineOK m
  | .error (.diagnostic _ _) => True
  | .error (.usage _) => True

theorem safe_pure {α : Type} {post : α → Prop} {a : α} (h : post a) :
    Safe post (pure a : Except ModelIO.Failure α) := h

theorem safe_operation {α : Type} {post : α → Prop} {e : RuntimeError} {m : ModelIO.Machine}
    (h : MachineOK m) : Safe post (throw (ModelIO.FailureOf.operation e m) : Except _ α) := h

theorem safe_diagnostic {α : Type} {post : α → Prop} {n : String} {m : ModelIO.Machine} :
    Safe post (throw (ModelIO.FailureOf.diagnostic n m) : Except _ α) := trivial

theorem safe_usage {α : Type} {post : α → Prop} {m : ModelIO.Machine} :
    Safe post (throw (ModelIO.FailureOf.usage m) : Except _ α) := trivial

theorem safe_bind {α β : Type} {post : β → Prop} {x : Except ModelIO.Failure α}
    {f : α → Except ModelIO.Failure β} (h : Safe (fun a => Safe post (f a)) x) :
    Safe post (x >>= f) := by
  cases x with
  | ok a => exact h
  | error e =>
    cases e with
    | operation _ _ => exact h
    | diagnostic _ _ => exact h
    | usage _ => exact h


theorem emit_safe {m : ModelIO.Machine} {hook role : String} {event : Unit → Fvapi.Json.Value}
    (ok : MachineOK m) : Safe MachineOK (Fvapi.Store.ModelIO.emit m hook role event) := by
  unfold Fvapi.Store.ModelIO.emit
  wp
  all_goals frame_close

end Safe

section Perform

/-- Every `.ok` value of an interpreter helper meets `post`. -/
def Rets {α : Type} (post : α → Prop) (x : Except RuntimeError α) : Prop :=
  ∀ a, x = .ok a → post a

theorem rets_pure {α : Type} {post : α → Prop} {a : α} (h : post a) :
    Rets post (pure a : Except RuntimeError α) := by
  intro a' same
  cases same
  exact h

theorem rets_throw {α : Type} {post : α → Prop} {e : RuntimeError} :
    Rets post (throw e : Except RuntimeError α) := by
  intro _ same
  cases same

theorem rets_any {α : Type} {post : α → Prop} {x : Except RuntimeError α} (h : ∀ a, post a) :
    Rets post x := fun a _ => h a

theorem rets_bind {α β : Type} {post : β → Prop} {x : Except RuntimeError α}
    {f : α → Except RuntimeError β} (h : Rets (fun a => Rets post (f a)) x) :
    Rets post (x >>= f) := by
  intro b ran
  obtain ⟨a, xa, fa⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
  exact h a xa b fa

theorem rets_transition {post : ModelIO.Machine → Prop} {m : ModelIO.Machine}
    {op : PersistenceOp} (ok : MachineOK m) (h : ∀ m', MachineOK m' → post m') :
    Rets post (Fvapi.Store.ModelIO.transition m op) :=
  fun m' ran => h m' (transition_ok ok ran)

theorem rets_fill {m : ModelIO.Machine} {event : Entropy} {short : Option Nat}
    (ok : MachineOK m) :
    Rets (fun p => MachineOK p.1) (Fvapi.Store.ModelIO.fillEntropy m event short) := by
  unfold Fvapi.Store.ModelIO.fillEntropy
  intro p ran
  split at ran
  · cases ran
    exact ok
  · split at ran
    · split at ran
      · cases ran
      · cases ran
        exact ok
    · cases ran


/-- Every machine `perform` returns is `MachineOK`. -/
theorem perform_ok {m m' : ModelIO.Machine} {call : ModelIO.Call} {short : Option Nat} {v : Nat}
    (ok : MachineOK m) (ran : Fvapi.Store.ModelIO.perform m call short = .ok (m', v)) :
    MachineOK m' := by
  have safe : Rets (fun p => MachineOK p.1) (Fvapi.Store.ModelIO.perform m call short) := by
    unfold Fvapi.Store.ModelIO.perform
    pwp
    all_goals frame_close
  exact safe (m', v) ran

end Perform

section Entropy

open private Fvapi.Store.ModelIO.consumeSource from Fvapi.Store.ModelIO

theorem getD_valid {o : Option Entropy} (valid : ∀ f, o = some f → FactValid f) :
    FactValid (o.getD .unavailable) := by
  cases o with
  | none => trivial
  | some f => exact valid f rfl

theorem tapeValid_drop {tape : List Entropy} (valid : TapeValid tape) (n : Nat) :
    TapeValid (tape.drop n) := fun event member => valid event (List.mem_of_mem_drop member)

theorem head_valid {tape : List Entropy} (valid : TapeValid tape) :
    FactValid (tape.head?.getD .unavailable) := by
  cases tape with
  | nil => trivial
  | cons f rest => exact valid f List.mem_cons_self

/-- An acquisition starting: one source event consumed, the observed fact (active or the source
head) recorded as active. -/
theorem consume_ok {b : ModelIO.Machine} {purpose : ModelIO.EntropyPurpose} (ok : MachineOK b) :
    MachineOK { Fvapi.Store.ModelIO.consumeSource b purpose with
      entropyActive := some (b.entropyActive.getD
        ((ModelIO.source b purpose).head?.getD .unavailable))
      entropyPurpose := some purpose
      entropyOffset := 0 } := by
  have observed : FactValid (b.entropyActive.getD
      ((ModelIO.source b purpose).head?.getD .unavailable)) := by
    cases active : b.entropyActive with
    | some f => exact ok.entropyActive f active
    | none =>
      cases purpose
      · exact head_valid ok.ids
      · exact head_valid ok.cursors
      · exact head_valid ok.temporaries
      · exact head_valid ok.instances
  have active : ∀ f, some (b.entropyActive.getD
      ((ModelIO.source b purpose).head?.getD .unavailable)) = some f → FactValid f := by
    intro f found
    cases found
    exact observed
  cases purpose
  · exact ⟨tapeValid_drop ok.ids 1, ok.cursors, ok.temporaries, ok.instances, ok.lastFact,
      active, ok.openedRoot, ok.acquisition, ok.persistence⟩
  · exact ⟨ok.ids, tapeValid_drop ok.cursors 1, ok.temporaries, ok.instances, ok.lastFact,
      active, ok.openedRoot, ok.acquisition, ok.persistence⟩
  · exact ⟨ok.ids, ok.cursors, tapeValid_drop ok.temporaries 1, ok.instances, ok.lastFact,
      active, ok.openedRoot, ok.acquisition, ok.persistence⟩
  · exact ⟨ok.ids, ok.cursors, ok.temporaries, tapeValid_drop ok.instances 1, ok.lastFact,
      active, ok.openedRoot, ok.acquisition, ok.persistence⟩

instance : LawfulHashable ObjectKey := ⟨fun _ _ same => by rw [eq_of_beq same]⟩

/-- A fresh capture keeps the suspended startup's agreement (observations agreeing with the
grown index agree with the old one). -/
theorem acqOK_insert {a : ModelIO.Acquisition} {key : ObjectKey} {v : SourceRead}
    (ok : AcqOK a) (fresh : ¬ a.index.contains key = true) :
    AcqOK { a with index := a.index.insert key v } := by
  intro s suspended
  obtain ⟨kind, bytes, agrees⟩ := ok s suspended
  refine ⟨kind, bytes, fun observed agree => agrees observed ?_⟩
  intro k source found
  apply agree k source
  show (a.index.insert key v)[k]? = some source
  rw [Std.HashMap.getElem?_insert]
  split
  · rename_i same
    have equal : key = k := eq_of_beq same
    subst equal
    exfalso
    apply fresh
    have present : a.index[key]? = some source := found
    rw [Std.HashMap.contains_eq_isSome_getElem?, present]
    rfl
  · exact found

end Entropy

theorem safe_mono {α : Type} {p q : α → Prop} {x : Except ModelIO.Failure α}
    (h : Safe p x) (weaken : ∀ a, p a → q a) : Safe q x := by
  cases x with
  | ok a => exact weaken a h
  | error e =>
    cases e with
    | operation _ _ => exact h
    | diagnostic _ _ => exact h
    | usage _ => exact h

/-- A bound machine: the computation keeps `MachineOK`, then the continuation sees a `MachineOK`
variable (so later records reduce against a hypothesis). -/
theorem safe_bind_machine {β : Type} {post : β → Prop} {x : Except ModelIO.Failure ModelIO.Machine}
    {f : ModelIO.Machine → Except ModelIO.Failure β} (h : Safe MachineOK x)
    (k : ∀ b, MachineOK b → Safe post (f b)) : Safe post (x >>= f) :=
  safe_bind (safe_mono h k)

section Action

open private Fvapi.Store.ModelIO.callFailure Fvapi.Store.ModelIO.closeFailed
  Fvapi.Store.ModelIO.updateCount from Fvapi.Store.ModelIO

theorem closeFailed_ok {m : ModelIO.Machine} {call : ModelIO.Call} (ok : MachineOK m) :
    MachineOK (Fvapi.Store.ModelIO.closeFailed m call) := by
  unfold Fvapi.Store.ModelIO.closeFailed
  repeat' split
  all_goals frame_close

theorem callFailure_ok {m : ModelIO.Machine} {call : ModelIO.Call} {callId count : Nat}
    {role : String} {failure : RuntimeError} (ok : MachineOK m) :
    MachineOK (Fvapi.Store.ModelIO.callFailure m call callId count role failure) := by
  have base : MachineOK (Fvapi.Store.ModelIO.closeFailed (Fvapi.Store.ModelIO.updateCount m
      (Fvapi.Store.ModelIO.callName call) role (some false)) call) :=
    closeFailed_ok (frame_ok ok rfl rfl rfl rfl rfl rfl rfl rfl ok.persistence)
  unfold Fvapi.Store.ModelIO.callFailure
  simp only [Id.run]
  repeat' (first | split | (dsimp only))
  all_goals (first | machine_close | skip)

open private Fvapi.Store.ModelIO.executeStart Fvapi.Store.ModelIO.executeResult
  Fvapi.Store.ModelIO.callProgress Fvapi.Store.ModelIO.reusedFile Fvapi.Store.ModelIO.selectRoot
  Fvapi.Store.ModelIO.stepped from Fvapi.Store.ModelIO

theorem executeStart_safe {b : ModelIO.Machine} {call : ModelIO.Call} (ok : MachineOK b) :
    Safe MachineOK (Fvapi.Store.ModelIO.executeStart b call) := by
  unfold Fvapi.Store.ModelIO.executeStart
  wp
  all_goals first
    | machine_close
    | exact consume_ok ok

theorem executeResult_ok {b : ModelIO.Machine} {call : ModelIO.Call}
    {injected : Option ModelFaults.Result} {after : ModelIO.Machine} {v : Nat} (ok : MachineOK b)
    (ran : Fvapi.Store.ModelIO.executeResult b call injected = .ok (after, v)) :
    MachineOK after := by
  unfold Fvapi.Store.ModelIO.executeResult at ran
  split at ran
  all_goals first
    | (cases ran; done)
    | exact perform_ok ok ran

set_option backward.split false in
theorem issue_safe {m : ModelIO.Machine} {call : ModelIO.Call} {role : String}
    (ok : MachineOK m) : Safe (fun p => MachineOK p.1) (ModelIO.issue m call role) := by
  unfold ModelIO.issue
  apply safe_bind_machine
  · exact executeStart_safe (frame_ok ok rfl rfl rfl rfl rfl rfl rfl rfl ok.persistence)
  intro b hb
  wp
  all_goals machine_close

theorem callProgress_ok {m : ModelIO.Machine} {call : ModelIO.Call} {callId count : Nat}
    {role : String} {value : Nat} (ok : MachineOK m) :
    MachineOK (Fvapi.Store.ModelIO.callProgress m call callId count role value) := by
  unfold Fvapi.Store.ModelIO.callProgress
  simp only [Id.run]
  repeat' (first | split | (dsimp only))
  all_goals machine_close

theorem settle_ok {before : ModelIO.Machine} {call : ModelIO.Call} {callId count : Nat}
    {role : String} {result : Except RuntimeError (ModelIO.Machine × Nat)}
    (ok : MachineOK before) (answered : ∀ after v, result = .ok (after, v) → MachineOK after) :
    MachineOK (ModelIO.settle before call callId count role result) := by
  unfold ModelIO.settle
  split
  · exact callFailure_ok ok
  · rename_i after v
    have done := answered after v rfl
    exact callProgress_ok (frame_ok done rfl rfl rfl rfl rfl rfl rfl rfl done.persistence)

theorem execute_safe {m : ModelIO.Machine} {call : ModelIO.Call} {callId count : Nat}
    {role : String} (ok : MachineOK m) :
    Safe MachineOK (Fvapi.Store.ModelIO.action m (.execute call callId count role)) := by
  unfold Fvapi.Store.ModelIO.action
  dsimp only
  have issued := issue_safe (call := call) (role := role) ok
  cases ran : ModelIO.issue m call role with
  | error e =>
    rw [ran] at issued
    exact safe_bind (by cases e <;> exact issued)
  | ok p =>
    rw [ran] at issued
    exact safe_pure (settle_ok issued fun after v found => executeResult_ok issued found)

open Fvapi.Store.Startup in
/-- `startupNext`: a `.need` keeps the suspended opening tracking `startup` (stepwise soundness);
`.done (.ok root)` opens a root `startup` reaches over the completed index ⇒ `RootInv`. -/
theorem startupNext_safe {m : ModelIO.Machine} (ok : MachineOK m) :
    Safe MachineOK (Fvapi.Store.ModelIO.action m .startupNext) := by
  unfold Fvapi.Store.ModelIO.action
  dsimp only
  rw [show ModelIO.World.hash ModelTables.Tables = hash from rfl]
  cases acqIs : m.acquisition with
  | none =>
    dsimp only
    exact safe_diagnostic
  | some a =>
    dsimp only
    have aok := ok.acquisition a acqIs
    let observed0 : ObjectObservations := fun key => (a.index[key]?).getD .missing
    have agree0 : Agrees (fun key => a.index[key]?) observed0 := by
      intro key source found
      simp only [observed0, found, Option.getD_some]
    cases sus : a.suspended with
    | none =>
      dsimp only
      have sound := fun observed (agree : Agrees (fun key => a.index[key]?) observed) =>
        startupBegin_sound hash a.limits a.current (fun key => a.index[key]?) observed agree
      rw [FvapiProof.Store.Opening.openingBegin_eq]
      cases step : startupBegin hash a.limits a.current (fun key => a.index[key]?) with
      | need key s' =>
        dsimp only
        apply safe_pure
        refine ⟨ok.ids, ok.cursors, ok.temporaries, ok.instances, ok.lastFact, ok.entropyActive,
          ok.openedRoot, ?_, ok.persistence⟩
        intro a' found
        cases found
        intro s'' found
        cases found
        refine ⟨FvapiProof.Store.Opening.begin_root step, a.current, fun observed agree => ?_⟩
        have here := sound observed agree
        rw [step] at here
        exact here.2
      | done result =>
        obtain ⟨out, reads⟩ := result
        dsimp only
        cases out with
        | error e =>
          dsimp only
          exact safe_operation ⟨ok.ids, ok.cursors, ok.temporaries, ok.instances, ok.lastFact,
            ok.entropyActive, ok.openedRoot, fun _ found => (by cases found), ok.persistence⟩
        | ok root =>
          dsimp only
          apply safe_pure
          refine ⟨ok.ids, ok.cursors, ok.temporaries, ok.instances, ok.lastFact,
            ok.entropyActive, ?_, fun _ found => (by cases found), ok.persistence⟩
          intro r found
          cases found
          have here := sound observed0 agree0
          rw [step] at here
          exact FvapiProof.Store.WriterInstalled.startup_installed (Eq.symm here)
    | some s =>
      dsimp only
      obtain ⟨kind, bytes, tracks⟩ := aok s sus
      have sound := fun observed (agree : Agrees (fun key => a.index[key]?) observed) =>
        startupResume_sound hash a.limits (fun key => a.index[key]?) observed agree s
      rw [FvapiProof.Store.Opening.openingResume_eq hash a.limits _ kind]
      cases step : startupResume hash a.limits (fun key => a.index[key]?) s with
      | need key s' =>
        dsimp only
        apply safe_pure
        refine ⟨ok.ids, ok.cursors, ok.temporaries, ok.instances, ok.lastFact, ok.entropyActive,
          ok.openedRoot, ?_, ok.persistence⟩
        intro a' found
        cases found
        intro s'' found
        cases found
        refine ⟨(FvapiProof.Store.Opening.resume_root step ▸ kind), bytes,
          fun observed agree => ?_⟩
        have here := sound observed agree
        rw [step] at here
        exact here.2.trans (tracks observed agree)
      | done result =>
        obtain ⟨out, reads⟩ := result
        dsimp only
        cases out with
        | error e =>
          dsimp only
          exact safe_operation ⟨ok.ids, ok.cursors, ok.temporaries, ok.instances, ok.lastFact,
            ok.entropyActive, ok.openedRoot, fun _ found => (by cases found), ok.persistence⟩
        | ok root =>
          dsimp only
          apply safe_pure
          refine ⟨ok.ids, ok.cursors, ok.temporaries, ok.instances, ok.lastFact,
            ok.entropyActive, ?_, fun _ found => (by cases found), ok.persistence⟩
          intro r found
          cases found
          have here := sound observed0 agree0
          rw [step] at here
          exact FvapiProof.Store.WriterInstalled.startup_installed
            (Eq.symm (Eq.trans here (tracks observed0 agree0)))

theorem reused_safe {m : ModelIO.Machine} {path : String}
    {post : ModelIO.Description × ModelIO.Facts → Prop} (ok : MachineOK m) (any : ∀ p, post p) :
    Safe post (ModelIO.World.reused m path) := by
  show Safe post (Fvapi.Store.ModelIO.reusedFile m path)
  unfold Fvapi.Store.ModelIO.reusedFile
  wp
  all_goals first
    | exact ok
    | exact any _

theorem stepped_ok {m : ModelIO.Machine} {t : ModelTables.Tables} {op : PersistenceOp}
    (ok : MachineOK m) (ran : Fvapi.Store.ModelIO.stepped m.persistence op = .ok t) :
    MachineOK { m with persistence := t } := by
  refine transition_ok (op := op) ok ?_
  unfold Fvapi.Store.ModelIO.stepped at ran
  unfold Fvapi.Store.ModelIO.transition
  cases took : ModelIO.ModelStore.step m.persistence op with
  | error e => rw [took] at ran; cases ran
  | ok p => rw [took] at ran; cases ran; rfl

theorem selectRoot_ok {m : ModelIO.Machine} {t : ModelTables.Tables} {initial : Bool}
    {generation : RecordRef .generation} {number : Nat} (ok : MachineOK m)
    (ran : ModelIO.World.selectRoot m.persistence initial generation number = .ok t) :
    MachineOK { m with persistence := t } := by
  change Fvapi.Store.ModelIO.selectRoot m.persistence initial generation number = .ok t at ran
  unfold Fvapi.Store.ModelIO.selectRoot at ran
  split at ran
  · exact stepped_ok ok ran
  · cases ran

set_option hygiene false in
/-- Leaves of the remaining instructions: frames, transitions, CURRENT/object captures. -/
local macro "action_close" : tactic => `(tactic| (
  first
    | machine_close
    | (have moved := stepped_ok ok ‹_›; machine_close)
    | (have moved := selectRoot_ok ok ‹_›; machine_close)
    | exact ⟨ok.ids, ok.cursors, ok.temporaries, ok.instances, ok.lastFact, ok.entropyActive,
        ok.openedRoot, fun _ found => (by
          cases found
          have tracked := ok.acquisition _ ‹_›
          exact tracked), ok.persistence⟩
    | exact ⟨ok.ids, ok.cursors, ok.temporaries, ok.instances, ok.lastFact, ok.entropyActive,
        ok.openedRoot, fun _ found => (by
          cases found
          exact acqOK_insert (ok.acquisition _ ‹_›) ‹_›), ok.persistence⟩))

set_option backward.split false in
/-- G4 model machine law, one step: `action` keeps `MachineOK` (result + failure machine). -/
theorem action_safe {m : ModelIO.Machine} {i : ModelIO.Instruction} (ok : MachineOK m) :
    Safe MachineOK (Fvapi.Store.ModelIO.action m i) := by
  cases i with
  | execute call callId count role => exact execute_safe ok
  | startupNext => exact startupNext_safe ok
  | equalBytes path bytes =>
    unfold Fvapi.Store.ModelIO.action
    refine safe_bind (reused_safe ok fun p => ?_)
    wp
    all_goals exact ok
  | _ =>
    unfold Fvapi.Store.ModelIO.action
    dsimp only
    wp
    all_goals action_close

end Action

section Laws

theorem runSteps_safe (fuel : Nat) :
    ∀ {m : ModelIO.Machine}, MachineOK m → Safe MachineOK (ModelIO.runSteps fuel m) := by
  induction fuel with
  | zero =>
    intro m ok
    simp only [ModelIO.runSteps]
    split
    · exact ok
    · trivial
  | succ fuel ih =>
    intro m ok
    simp only [ModelIO.runSteps]
    split
    · exact ok
    · split
      · exact ok
      · exact safe_bind_machine
          (action_safe (frame_ok ok rfl rfl rfl rfl rfl rfl rfl rfl ok.persistence))
          fun _ next => ih next

theorem run_safe {m : ModelIO.Machine} (ok : MachineOK m) : Safe MachineOK (ModelIO.run m) := by
  unfold ModelIO.run
  rw [show ModelIO.World.external ModelTables.Tables = false from rfl]
  exact runSteps_safe _ ok

/-- G4 model backend: the machine laws hold for the shipped interpreter. -/
theorem machineLaws : MachineLaws where
  run_ok := fun m m' ok ran => by
    have safe := run_safe ok
    rw [ran] at safe
    exact safe
  run_failed := fun m e m' ok ran => by
    have safe := run_safe ok
    rw [ran] at safe
    exact safe

end Laws

#print axioms emit_safe
#print axioms perform_ok
#print axioms callFailure_ok
#print axioms action_safe
#print axioms machineLaws

end FvapiProof.Store.G4Machine
