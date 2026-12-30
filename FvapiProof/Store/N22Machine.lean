import FvapiProof.Store.N22Exact
import Fvapi.Store.ModelIO
import FvapiRef.Store.ModelIO

/-! Store walks SW-N22: the keyed model machine refines the list machine. `π` replaces the
persistence of a machine by its frozen projection; every interpreter cut commutes with it, so a
keyed run's result (success or failure, machine included) projects to the list run's result on the
projected machine (`run_π`). The list instance = the frozen expressions
(`N22Skeleton.listStore`). -/
namespace FvapiProof.Store.N22Machine

open Fvapi.Store Fvapi.Store.ModelTables Fvapi.Store.ModelIO

open private Fvapi.Store.ModelIO.resolve Fvapi.Store.ModelIO.pathParent
  Fvapi.Store.ModelIO.pathNode Fvapi.Store.ModelIO.transition Fvapi.Store.ModelIO.consumeSource
  Fvapi.Store.ModelIO.named Fvapi.Store.ModelIO.callRole Fvapi.Store.ModelIO.operands
  Fvapi.Store.ModelIO.openDescription Fvapi.Store.ModelIO.fillEntropy Fvapi.Store.ModelIO.perform
  Fvapi.Store.ModelIO.occurrence Fvapi.Store.ModelIO.emit Fvapi.Store.ModelIO.updateCount
  Fvapi.Store.ModelIO.requested Fvapi.Store.ModelIO.errnoOf Fvapi.Store.ModelIO.closeFailed
  Fvapi.Store.ModelIO.callFailure Fvapi.Store.ModelIO.executeStart
  Fvapi.Store.ModelIO.executeResult Fvapi.Store.ModelIO.action Fvapi.Store.ModelIO.randomPurpose
  Fvapi.Store.ModelIO.factsOf Fvapi.Store.ModelIO.wholeRead Fvapi.Store.ModelIO.reusedFile
  Fvapi.Store.ModelIO.stepped Fvapi.Store.ModelIO.selectRoot Fvapi.Store.ModelIO.callProgress
  from Fvapi.Store.ModelIO

/-! A model world's answers = the interpreter's own functions (contract U4B N1). -/
section Worlds

variable {σ : Type} [ModelStore σ] (m : MachineOf σ)

theorem world_external : World.external σ = false := rfl
theorem world_observed : World.observed m = true := rfl
theorem world_answer (call : Call) (injected : Option ModelFaults.Result) :
    World.answer m call injected = Fvapi.Store.ModelIO.executeResult m call injected := rfl
theorem world_operands (call : Call) :
    World.operands m call = Fvapi.Store.ModelIO.operands m call := rfl
theorem world_requested (call : Call) :
    World.requested m call = Fvapi.Store.ModelIO.requested m call := rfl
theorem world_errnoOf (call : Call) (failure : RuntimeError) :
    World.errnoOf m call failure = Fvapi.Store.ModelIO.errnoOf m call failure := rfl
theorem world_facts (found : Description) :
    World.facts m found = Fvapi.Store.ModelIO.factsOf m found := rfl
theorem world_reused (path : String) :
    World.reused m path = Fvapi.Store.ModelIO.reusedFile m path := rfl
theorem world_seen (path : String) : World.seen m path =
    Decidable.decide (ModelStore.source (ModelStore.root m.persistence) m.persistence path ≠
      SourceRead.missing) := rfl
theorem world_selectRoot (p : σ) (initial : Bool) (generation : RecordRef .generation)
    (number : Nat) : World.selectRoot p initial generation number =
      Fvapi.Store.ModelIO.selectRoot p initial generation number := rfl
theorem world_sealRoot (p : σ) :
    World.sealRoot p = Fvapi.Store.ModelIO.stepped p .sealRoot := rfl
theorem world_hash : World.hash σ = sha256 := rfl
theorem world_windowCount (p : σ) : World.windowCount p = ModelStore.windowCount p := rfl
theorem world_liveBytes (p : σ) : World.liveBytes p = ModelStore.liveBytes p := rfl

end Worlds

/-- The machine with its persistence replaced by `f` of it; every other field kept. -/
def mapM {σ τ : Type} (f : σ → τ) (m : MachineOf σ) : MachineOf τ :=
  { m with persistence := f m.persistence }

/-- The frozen projection of the tables. -/
abbrev π (t : Tables) : Persistence := t.project

@[simp] theorem mapM_persistence {σ τ : Type} (f : σ → τ) (x : MachineOf σ) :
    (mapM f x).persistence = f x.persistence := rfl

@[simp] theorem mapM_descriptions {σ τ : Type} (g : σ → τ) (x : MachineOf σ) :
    (mapM g x).descriptions = x.descriptions := rfl
@[simp] theorem mapM_readBuffers {σ τ : Type} (g : σ → τ) (x : MachineOf σ) :
    (mapM g x).readBuffers = x.readBuffers := rfl
@[simp] theorem mapM_nextInode {σ τ : Type} (g : σ → τ) (x : MachineOf σ) :
    (mapM g x).nextInode = x.nextInode := rfl
@[simp] theorem mapM_nextDescription {σ τ : Type} (g : σ → τ) (x : MachineOf σ) :
    (mapM g x).nextDescription = x.nextDescription := rfl
@[simp] theorem mapM_nextCall {σ τ : Type} (g : σ → τ) (x : MachineOf σ) :
    (mapM g x).nextCall = x.nextCall := rfl
@[simp] theorem mapM_sequence {σ τ : Type} (g : σ → τ) (x : MachineOf σ) :
    (mapM g x).sequence = x.sequence := rfl
@[simp] theorem mapM_counts {σ τ : Type} (g : σ → τ) (x : MachineOf σ) :
    (mapM g x).counts = x.counts := rfl
@[simp] theorem mapM_events {σ τ : Type} (g : σ → τ) (x : MachineOf σ) :
    (mapM g x).events = x.events := rfl
@[simp] theorem mapM_eventBytes {σ τ : Type} (g : σ → τ) (x : MachineOf σ) :
    (mapM g x).eventBytes = x.eventBytes := rfl
@[simp] theorem mapM_epoch {σ τ : Type} (g : σ → τ) (x : MachineOf σ) :
    (mapM g x).epoch = x.epoch := rfl
@[simp] theorem mapM_afterSequence {σ τ : Type} (g : σ → τ) (x : MachineOf σ) :
    (mapM g x).afterSequence = x.afterSequence := rfl
@[simp] theorem mapM_occurrences {σ τ : Type} (g : σ → τ) (x : MachineOf σ) :
    (mapM g x).occurrences = x.occurrences := rfl
@[simp] theorem mapM_program {σ τ : Type} (g : σ → τ) (x : MachineOf σ) :
    (mapM g x).program = x.program := rfl
@[simp] theorem mapM_cut {σ τ : Type} (g : σ → τ) (x : MachineOf σ) :
    (mapM g x).cut = x.cut := rfl
@[simp] theorem mapM_stopped {σ τ : Type} (g : σ → τ) (x : MachineOf σ) :
    (mapM g x).stopped = x.stopped := rfl
@[simp] theorem mapM_nextStop {σ τ : Type} (g : σ → τ) (x : MachineOf σ) :
    (mapM g x).nextStop = x.nextStop := rfl
@[simp] theorem mapM_acknowledged {σ τ : Type} (g : σ → τ) (x : MachineOf σ) :
    (mapM g x).acknowledged = x.acknowledged := rfl
@[simp] theorem mapM_exported {σ τ : Type} (g : σ → τ) (x : MachineOf σ) :
    (mapM g x).exported = x.exported := rfl
@[simp] theorem mapM_lockCreated {σ τ : Type} (g : σ → τ) (x : MachineOf σ) :
    (mapM g x).lockCreated = x.lockCreated := rfl
@[simp] theorem mapM_unkeyedIndex {σ τ : Type} (g : σ → τ) (x : MachineOf σ) :
    (mapM g x).unkeyedIndex = x.unkeyedIndex := rfl
@[simp] theorem mapM_temporaries {σ τ : Type} (g : σ → τ) (x : MachineOf σ) :
    (mapM g x).temporaries = x.temporaries := rfl
@[simp] theorem mapM_ids {σ τ : Type} (g : σ → τ) (x : MachineOf σ) :
    (mapM g x).ids = x.ids := rfl
@[simp] theorem mapM_cursors {σ τ : Type} (g : σ → τ) (x : MachineOf σ) :
    (mapM g x).cursors = x.cursors := rfl
@[simp] theorem mapM_instances {σ τ : Type} (g : σ → τ) (x : MachineOf σ) :
    (mapM g x).instances = x.instances := rfl
@[simp] theorem mapM_faults {σ τ : Type} (g : σ → τ) (x : MachineOf σ) :
    (mapM g x).faults = x.faults := rfl
@[simp] theorem mapM_retries {σ τ : Type} (g : σ → τ) (x : MachineOf σ) :
    (mapM g x).retries = x.retries := rfl
@[simp] theorem mapM_entropyActive {σ τ : Type} (g : σ → τ) (x : MachineOf σ) :
    (mapM g x).entropyActive = x.entropyActive := rfl
@[simp] theorem mapM_entropyPurpose {σ τ : Type} (g : σ → τ) (x : MachineOf σ) :
    (mapM g x).entropyPurpose = x.entropyPurpose := rfl
@[simp] theorem mapM_entropyOffset {σ τ : Type} (g : σ → τ) (x : MachineOf σ) :
    (mapM g x).entropyOffset = x.entropyOffset := rfl
@[simp] theorem mapM_collectingEntropy {σ τ : Type} (g : σ → τ) (x : MachineOf σ) :
    (mapM g x).collectingEntropy = x.collectingEntropy := rfl
@[simp] theorem mapM_lastFact {σ τ : Type} (g : σ → τ) (x : MachineOf σ) :
    (mapM g x).lastFact = x.lastFact := rfl
@[simp] theorem mapM_instanceId {σ τ : Type} (g : σ → τ) (x : MachineOf σ) :
    (mapM g x).instanceId = x.instanceId := rfl
@[simp] theorem mapM_lastEntropy {σ τ : Type} (g : σ → τ) (x : MachineOf σ) :
    (mapM g x).lastEntropy = x.lastEntropy := rfl
@[simp] theorem mapM_allocating {σ τ : Type} (g : σ → τ) (x : MachineOf σ) :
    (mapM g x).allocating = x.allocating := rfl
@[simp] theorem mapM_currentTemp {σ τ : Type} (g : σ → τ) (x : MachineOf σ) :
    (mapM g x).currentTemp = x.currentTemp := rfl
@[simp] theorem mapM_activeJob {σ τ : Type} (g : σ → τ) (x : MachineOf σ) :
    (mapM g x).activeJob = x.activeJob := rfl
@[simp] theorem mapM_primaryError {σ τ : Type} (g : σ → τ) (x : MachineOf σ) :
    (mapM g x).primaryError = x.primaryError := rfl
@[simp] theorem mapM_secondaryError {σ τ : Type} (g : σ → τ) (x : MachineOf σ) :
    (mapM g x).secondaryError = x.secondaryError := rfl
@[simp] theorem mapM_cleanupCompleted {σ τ : Type} (g : σ → τ) (x : MachineOf σ) :
    (mapM g x).cleanupCompleted = x.cleanupCompleted := rfl
@[simp] theorem mapM_locked {σ τ : Type} (g : σ → τ) (x : MachineOf σ) :
    (mapM g x).locked = x.locked := rfl
@[simp] theorem mapM_currentAttempted {σ τ : Type} (g : σ → τ) (x : MachineOf σ) :
    (mapM g x).currentAttempted = x.currentAttempted := rfl
@[simp] theorem mapM_installed {σ τ : Type} (g : σ → τ) (x : MachineOf σ) :
    (mapM g x).installed = x.installed := rfl
@[simp] theorem mapM_acquisition {σ τ : Type} (g : σ → τ) (x : MachineOf σ) :
    (mapM g x).acquisition = x.acquisition := rfl
@[simp] theorem mapM_openedRoot {σ τ : Type} (g : σ → τ) (x : MachineOf σ) :
    (mapM g x).openedRoot = x.openedRoot := rfl
@[simp] theorem mapM_eventLimit {σ τ : Type} (g : σ → τ) (x : MachineOf σ) :
    (mapM g x).eventLimit = x.eventLimit := rfl
@[simp] theorem mapM_byteLimit {σ τ : Type} (g : σ → τ) (x : MachineOf σ) :
    (mapM g x).byteLimit = x.byteLimit := rfl
@[simp] theorem mapM_windowLimit {σ τ : Type} (g : σ → τ) (x : MachineOf σ) :
    (mapM g x).windowLimit = x.windowLimit := rfl

section Methods

variable (t : Tables)

theorem inode_π (id : Nat) : ModelStore.inode (π t) id = ModelStore.inode t id :=
  (FvapiProof.Store.N22Exact.Core.inode_exact t.wf id).symm

theorem binding_π (parent : Nat) (name : String) :
    ModelStore.binding (π t) parent name = ModelStore.binding t parent name :=
  (FvapiProof.Store.N22Exact.Core.binding_exact t.wf parent name).symm

theorem step_π (op : PersistenceOp) :
    ModelStore.step (π t) op = (ModelStore.step t op).map π := by
  show Fvapi.Store.step t.core.project op = (Tables.step t op).map Tables.project
  rw [← FvapiProof.Store.N22Exact.Core.step_exact t.wf op]
  unfold Tables.step
  split <;> rename_i heq <;> simp [heq, Except.map, Tables.project]

/-- `emit`'s window guard: the SW-N24 caches = the frozen counts. -/
theorem windowCount_π : ModelStore.windowCount (π t) = ModelStore.windowCount t := by
  show t.core.project.files.length + t.core.project.directories.length =
    t.sizes.files + t.sizes.directories
  rw [t.exact.files, t.exact.directories]
  exact (FvapiProof.Store.N22Exact.Core.windowCount_exact (t := t.core)).symm

/-- `run`'s fuel source: the SW-N24 cache = the frozen live byte sum. -/
theorem liveBytes_π : ModelStore.liveBytes (π t) = ModelStore.liveBytes t := by
  show (t.core.project.live.inodes.map fun inode => inode.bytes.size).sum = t.sizes.bytes
  rw [t.exact.bytes]
  exact (FvapiProof.Store.N22Exact.Core.liveBytes_exact (t := t.core)).symm

theorem source_π (root : Nat) (path : String) :
    ModelStore.source root (π t) path = ModelStore.source root t path := by
  show sourceWith (π t).live.inode (π t).live.binding root path =
    sourceWith t.inode t.binding root path
  have hi : (π t).live.inode = t.inode := funext fun id => (inode_π t id)
  have hb : (π t).live.binding = t.binding := funext fun p => funext fun n => binding_π t p n
  rw [hi, hb]

theorem inode_fun_π : ModelStore.inode (π t) = ModelStore.inode t := funext (inode_π t)

theorem root_π : ModelStore.root (π t) = ModelStore.root t := rfl

theorem selector_π : ModelStore.selector (π t) = ModelStore.selector t := rfl

theorem withLock_π (lock : Nat) : ModelStore.withLock (π t) lock = π (ModelStore.withLock t lock) :=
  rfl

theorem withRoot_π (root : Nat) : ModelStore.withRoot (π t) root = π (ModelStore.withRoot t root) :=
  rfl

end Methods

theorem resolve_π (t : Tables) (root : Nat) (path : String) :
    Fvapi.Store.ModelIO.resolve (π t) root path = Fvapi.Store.ModelIO.resolve t root path := by
  unfold Fvapi.Store.ModelIO.resolve
  simp only [inode_π, binding_π]

theorem pathParent_π (t : Tables) (path : String) :
    Fvapi.Store.ModelIO.pathParent (π t) path = Fvapi.Store.ModelIO.pathParent t path := by
  unfold Fvapi.Store.ModelIO.pathParent
  simp only [resolve_π, root_π]

theorem pathNode_π (t : Tables) (path : String) :
    Fvapi.Store.ModelIO.pathNode (π t) path = Fvapi.Store.ModelIO.pathNode t path := by
  unfold Fvapi.Store.ModelIO.pathNode
  simp only [inode_π, binding_π, resolve_π, inode_fun_π, root_π]

theorem transition_π (m : MachineOf Tables) (op : PersistenceOp) :
    Fvapi.Store.ModelIO.transition (mapM π m) op =
      (Fvapi.Store.ModelIO.transition m op).map (mapM π) := by
  unfold Fvapi.Store.ModelIO.transition
  rw [show (mapM π m).persistence = π m.persistence from rfl, step_π]
  cases ModelStore.step m.persistence op <;> rfl

section Small

variable (m : MachineOf Tables)

theorem consumeSource_π (purpose : EntropyPurpose) :
    Fvapi.Store.ModelIO.consumeSource (mapM π m) purpose =
      mapM π (Fvapi.Store.ModelIO.consumeSource m purpose) := by
  cases purpose <;> rfl

theorem source_eq (purpose : EntropyPurpose) :
    ModelIO.source (mapM π m) purpose = ModelIO.source m purpose := by
  cases purpose <;> rfl

theorem description_π (slot : String) :
    Fvapi.Store.ModelIO.description (mapM π m) slot = Fvapi.Store.ModelIO.description m slot := rfl

theorem callRole_π (call : Call) :
    Fvapi.Store.ModelIO.callRole (mapM π m) call = Fvapi.Store.ModelIO.callRole m call := by
  cases call <;> rfl

theorem occurrence_π (hook role : String) :
    Fvapi.Store.ModelIO.occurrence (mapM π m) hook role =
      Fvapi.Store.ModelIO.occurrence m hook role :=
  rfl

theorem requested_π (call : Call) :
    Fvapi.Store.ModelIO.requested (mapM π m) call = Fvapi.Store.ModelIO.requested m call := by
  cases call <;> rfl

theorem openDescription_π (slot role : String) (inode : Inode) :
    Fvapi.Store.ModelIO.openDescription (mapM π m) slot role inode =
      (mapM π (Fvapi.Store.ModelIO.openDescription m slot role inode).1,
        (Fvapi.Store.ModelIO.openDescription m slot role inode).2) := rfl

theorem retireDescription_π (id : Nat) :
    Fvapi.Store.ModelIO.retireDescription (mapM π m) id =
      mapM π (Fvapi.Store.ModelIO.retireDescription m id) := rfl

theorem updateCount_π (name role : String) (success : Option Bool) :
    Fvapi.Store.ModelIO.updateCount (mapM π m) name role success =
      mapM π (Fvapi.Store.ModelIO.updateCount m name role success) := rfl

theorem fillEntropy_π (event : Entropy) (short : Option Nat) :
    Fvapi.Store.ModelIO.fillEntropy (mapM π m) event short =
      (Fvapi.Store.ModelIO.fillEntropy m event short).map fun r => (mapM π r.1, r.2) := by
  unfold Fvapi.Store.ModelIO.fillEntropy
  split
  · rfl
  · cases event with
    | candidate id =>
      by_cases hx : Hex 32 id
      · simp only [hx, not_true_eq_false, ↓reduceIte, Except.map]
        rfl
      · simp only [hx, not_false_eq_true, ↓reduceIte, Except.map]
    | unavailable => rfl

theorem named_π (call : Call) :
    Fvapi.Store.ModelIO.named (mapM π m) call = Fvapi.Store.ModelIO.named m call := by
  unfold Fvapi.Store.ModelIO.named
  simp only [show (mapM π m).persistence = π m.persistence from rfl, pathNode_π, root_π,
    requested_π, show Fvapi.Store.ModelIO.pathParent (π m.persistence) =
      Fvapi.Store.ModelIO.pathParent m.persistence from funext (pathParent_π m.persistence)]
  rfl

theorem operands_π (call : Call) :
    Fvapi.Store.ModelIO.operands (mapM π m) call = Fvapi.Store.ModelIO.operands m call := by
  unfold Fvapi.Store.ModelIO.operands
  rw [named_π]
  rfl

theorem errnoOf_π (call : Call) (failure : RuntimeError) :
    Fvapi.Store.ModelIO.errnoOf (mapM π m) call failure =
      Fvapi.Store.ModelIO.errnoOf m call failure := by
  unfold Fvapi.Store.ModelIO.errnoOf
  simp only [show (mapM π m).persistence = π m.persistence from rfl, pathNode_π]

theorem closeFailed_π (call : Call) :
    Fvapi.Store.ModelIO.closeFailed (mapM π m) call =
      mapM π (Fvapi.Store.ModelIO.closeFailed m call) := by
  unfold Fvapi.Store.ModelIO.closeFailed
  cases call <;> try rfl
  rename_i slot
  simp only [description_π]
  cases (Fvapi.Store.ModelIO.description m slot).toOption <;> rfl

end Small

/-- A failure with its machine projected. -/
def mapF {σ τ : Type} (f : σ → τ) : FailureOf σ → FailureOf τ
  | .operation e m => .operation e (mapM f m)
  | .diagnostic n m => .diagnostic n (mapM f m)
  | .usage m => .usage (mapM f m)

/-- An interpreter result with its machine (success or failure) projected. -/
def mapR {σ τ : Type} (f : σ → τ) :
    Except (FailureOf σ) (MachineOf σ) → Except (FailureOf τ) (MachineOf τ)
  | .ok m => .ok (mapM f m)
  | .error e => .error (mapF f e)

section Emit

variable (m : MachineOf Tables)

theorem emit_π (hook role : String) (event : Unit → Fvapi.Json.Value) :
    Fvapi.Store.ModelIO.emit (mapM π m) hook role event =
      mapR π (Fvapi.Store.ModelIO.emit m hook role event) := by
  unfold Fvapi.Store.ModelIO.emit
  simp only [world_observed, Bool.not_true, Bool.false_eq_true, ↓reduceIte, world_windowCount,
    show (mapM π m).persistence = π m.persistence from rfl, windowCount_π, occurrence_π]
  dsimp only [mapM]
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw,
    apply_ite (mapR π)]
  congr 1
  congr 1
  cases m.cut with
  | none => rfl
  | some cut =>
    dsimp only
    simp only [apply_ite (mapR π)]
    congr 1

theorem bind_map_except {ε α β γ : Type} (x : Except ε α) (f : α → β) (g : β → Except ε γ) :
    (x.map f >>= g) = (x >>= fun a => g (f a)) := by
  cases x <;> rfl

theorem map_bind_except {ε α β γ : Type} (x : Except ε α) (g : α → Except ε β) (f : β → γ) :
    (x >>= g).map f = (x >>= fun a => (g a).map f) := by
  cases x <;> rfl

theorem map_ite_except {ε α β : Type} (c : Prop) [Decidable c] (a b : Except ε α) (f : α → β) :
    (if c then a else b).map f = if c then a.map f else b.map f := by
  split <;> rfl

theorem error_bind_except {ε α β : Type} (e : ε) (k : α → Except ε β) :
    ((Except.error e : Except ε α) >>= k) = Except.error e := rfl

theorem pure_bind_except {ε α β : Type} (a : α) (k : α → Except ε β) :
    ((pure a : Except ε α) >>= k) = k a := rfl

theorem map_error_except {ε α β : Type} (e : ε) (f : α → β) :
    (Except.error e : Except ε α).map f = Except.error e := rfl

theorem map_pure_except {ε α β : Type} (a : α) (f : α → β) :
    (pure a : Except ε α).map f = pure (f a) := rfl

theorem map_ok_except {ε α β : Type} (a : α) (f : α → β) :
    (Except.ok a : Except ε α).map f = Except.ok (f a) := rfl

/-- A record whose persistence is a projection = the projected record (folds literals back). -/
theorem mk_π (p : Tables) (x1) (x2) (x3) (x4) (x5) (x6) (x7) (x8) (x9) (x10) (x11) (x12) (x13)
    (x14) (x15) (x16) (x17) (x18) (x19) (x20) (x21) (x22) (x23) (x24) (x25) (x26) (x27) (x28) (x29)
    (x30) (x31) (x32) (x33) (x34) (x35) (x36) (x37) (x38) (x39) (x40) (x41) (x42) (x43) (x44) (x45)
    (x46) (x47) :
    (MachineOf.mk (π p) x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
        x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43
        x44 x45 x46 x47 : MachineOf Persistence) = mapM π (MachineOf.mk p x1 x2 x3 x4 x5 x6 x7 x8 x9
        x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32
        x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47) := rfl

syntax "close_π" : tactic
macro_rules
  | `(tactic| close_π) => `(tactic| first
    | rfl
    | contradiction
    | (split <;> (try simp only [*, ↓reduceIte, map_ite_except, map_error_except, map_pure_except,
        map_bind_except, bind_map_except, transition_π, error_bind_except, pure_bind_except,
        mapM_persistence, root_π, selector_π, mapM_descriptions, mapM_readBuffers, mapM_nextInode,
          mapM_nextDescription, mapM_nextCall, mapM_sequence, mapM_counts, mapM_events,
          mapM_eventBytes, mapM_epoch, mapM_afterSequence, mapM_occurrences, mapM_program, mapM_cut,
          mapM_stopped, mapM_nextStop, mapM_acknowledged, mapM_exported, mapM_lockCreated,
          mapM_unkeyedIndex, mapM_temporaries, mapM_ids, mapM_cursors, mapM_instances, mapM_faults,
          mapM_retries, mapM_entropyActive, mapM_entropyPurpose, mapM_entropyOffset,
          mapM_collectingEntropy, mapM_lastFact, mapM_instanceId, mapM_lastEntropy, mapM_allocating,
          mapM_currentTemp, mapM_activeJob, mapM_primaryError, mapM_secondaryError,
          mapM_cleanupCompleted, mapM_locked, mapM_currentAttempted, mapM_installed,
          mapM_acquisition, mapM_openedRoot, mapM_eventLimit, mapM_byteLimit, mapM_windowLimit]) <;>
        close_π)
    | (congr 1; funext a; close_π))

theorem perform_π (call : Call) (short : Option Nat) :
    Fvapi.Store.ModelIO.perform (mapM π m) call short =
      (Fvapi.Store.ModelIO.perform m call short).map fun r => (mapM π r.1, r.2) := by
  cases call <;> unfold Fvapi.Store.ModelIO.perform <;>
    simp only [mapM_persistence, pathParent_π, pathNode_π, mapM_descriptions, mapM_readBuffers,
      mapM_nextInode, mapM_nextDescription, mapM_nextCall, mapM_sequence, mapM_counts, mapM_events,
      mapM_eventBytes, mapM_epoch, mapM_afterSequence, mapM_occurrences, mapM_program, mapM_cut,
      mapM_stopped, mapM_nextStop, mapM_acknowledged, mapM_exported, mapM_lockCreated,
      mapM_unkeyedIndex, mapM_temporaries, mapM_ids, mapM_cursors, mapM_instances, mapM_faults,
      mapM_retries, mapM_entropyActive, mapM_entropyPurpose, mapM_entropyOffset,
      mapM_collectingEntropy, mapM_lastFact, mapM_instanceId, mapM_lastEntropy, mapM_allocating,
      mapM_currentTemp, mapM_activeJob, mapM_primaryError, mapM_secondaryError,
      mapM_cleanupCompleted, mapM_locked, mapM_currentAttempted, mapM_installed, mapM_acquisition,
      mapM_openedRoot, mapM_eventLimit, mapM_byteLimit, mapM_windowLimit,
      inode_π, binding_π, root_π, selector_π, description_π, map_bind_except,
      transition_π, bind_map_except, fillEntropy_π, openDescription_π, retireDescription_π,
      withLock_π, withRoot_π, map_ite_except, throw, throwThe, MonadExceptOf.throw,
      error_bind_except, pure_bind_except, map_error_except, map_pure_except] <;>
    close_π

theorem mapR_ok {σ τ : Type} (f : σ → τ) (x : MachineOf σ) :
    mapR f (Except.ok x) = Except.ok (mapM f x) := rfl

theorem mapR_pure {σ τ : Type} (f : σ → τ) (x : MachineOf σ) :
    mapR f (pure x) = pure (mapM f x) := rfl

theorem mapR_error {σ τ : Type} (f : σ → τ) (e : FailureOf σ) :
    mapR f (Except.error e) = Except.error (mapF f e) := rfl

theorem mapR_ite {σ τ : Type} (f : σ → τ) (c : Prop) [Decidable c]
    (a b : Except (FailureOf σ) (MachineOf σ)) :
    mapR f (if c then a else b) = if c then mapR f a else mapR f b := by
  split <;> rfl

theorem mapF_operation {σ τ : Type} (f : σ → τ) (e : RuntimeError) (x : MachineOf σ) :
    mapF f (FailureOf.operation e x) = FailureOf.operation e (mapM f x) := rfl

theorem mapF_diagnostic {σ τ : Type} (f : σ → τ) (n : String) (x : MachineOf σ) :
    mapF f (FailureOf.diagnostic n x) = FailureOf.diagnostic n (mapM f x) := rfl

theorem mapF_usage {σ τ : Type} (f : σ → τ) (x : MachineOf σ) :
    mapF f (FailureOf.usage x) = FailureOf.usage (mapM f x) := rfl

/-- A bind on a projected interpreter result = the keyed bind, projected per branch. -/
theorem bind_mapR {σ τ β : Type} (f : σ → τ) (x : Except (FailureOf σ) (MachineOf σ))
    (g : MachineOf τ → Except (FailureOf τ) β) :
    (mapR f x >>= g) = match x with
      | .ok a => g (mapM f a)
      | .error e => .error (mapF f e) := by
  cases x <;> rfl

theorem mapR_bind {σ τ : Type} (f : σ → τ) (x : Except (FailureOf σ) (MachineOf σ))
    (k : MachineOf σ → Except (FailureOf σ) (MachineOf σ)) :
    mapR f (x >>= k) = match x with
      | .ok a => mapR f (k a)
      | .error e => .error (mapF f e) := by
  cases x <;> rfl

syntax "close_R" : tactic
macro_rules
  | `(tactic| close_R) => `(tactic| first
    | rfl
    | contradiction
    | (split <;> (try simp only [*, ↓reduceIte, mapR_ite, mapR_error, mapR_ok, mapR_pure,
        mapF_operation, mapF_diagnostic, mapF_usage, error_bind_except, pure_bind_except,
        mapR_bind, bind_mapR]) <;> close_R)
    | (congr 1; funext a; close_R))

syntax "close_M" : tactic
macro_rules
  | `(tactic| close_M) => `(tactic| first
    | rfl
    | contradiction
    | (split <;> (try simp only [*, ↓reduceIte, apply_ite (mapM π)]) <;> close_M))

theorem executeStart_π (call : Call) :
    Fvapi.Store.ModelIO.executeStart (mapM π m) call =
      mapR π (Fvapi.Store.ModelIO.executeStart m call) := by
  unfold Fvapi.Store.ModelIO.executeStart
  simp only [mapM_entropyActive, mapM_entropyPurpose, source_eq, consumeSource_π,
    throw, throwThe, MonadExceptOf.throw, error_bind_except]
  close_R

theorem executeResult_π (call : Call) (injected : Option ModelFaults.Result) :
    Fvapi.Store.ModelIO.executeResult (mapM π m) call injected =
      (Fvapi.Store.ModelIO.executeResult m call injected).map fun r => (mapM π r.1, r.2) := by
  unfold Fvapi.Store.ModelIO.executeResult
  cases injected with
  | none => exact perform_π m call none
  | some r =>
    cases r with
    | errno e => rfl
    | short n => exact perform_π m call (some n)
    | zero => exact perform_π m call (some 0)
    | eintr n => rfl

theorem factsOf_π (found : Description) :
    Fvapi.Store.ModelIO.factsOf (mapM π m) found = Fvapi.Store.ModelIO.factsOf m found := by
  unfold Fvapi.Store.ModelIO.factsOf
  rw [show (mapM π m).persistence = π m.persistence from rfl, inode_π]

theorem wholeRead_π (found : Description) :
    Fvapi.Store.ModelIO.wholeRead (mapM π m) found = Fvapi.Store.ModelIO.wholeRead m found := by
  unfold Fvapi.Store.ModelIO.wholeRead
  rw [world_facts, world_facts, factsOf_π]

theorem reusedFile_π (path : String) :
    Fvapi.Store.ModelIO.reusedFile (mapM π m) path =
      match Fvapi.Store.ModelIO.reusedFile m path with
      | .ok found => .ok found
      | .error e => .error (mapF π e) := by
  unfold Fvapi.Store.ModelIO.reusedFile
  simp only [mapM_persistence, pathNode_π, mapM_descriptions, mapM_readBuffers]
  cases Fvapi.Store.ModelIO.pathNode m.persistence path with
  | none => rfl
  | some inode =>
    dsimp only
    split <;> rfl

theorem stepped_π (t : Tables) (op : PersistenceOp) :
    Fvapi.Store.ModelIO.stepped (π t) op = (Fvapi.Store.ModelIO.stepped t op).map π := by
  unfold Fvapi.Store.ModelIO.stepped
  rw [step_π]
  cases ModelStore.step t op <;> rfl

theorem selectRoot_π (t : Tables) (initial : Bool) (generation : RecordRef .generation)
    (number : Nat) : Fvapi.Store.ModelIO.selectRoot (π t) initial generation number =
      (Fvapi.Store.ModelIO.selectRoot t initial generation number).map π := by
  unfold Fvapi.Store.ModelIO.selectRoot
  rw [root_π, binding_π]
  cases ModelStore.binding t (ModelStore.root t) "CURRENT" with
  | none => rfl
  | some inode => exact stepped_π t _

theorem callFailure_π (call : Call) (callId count : Nat) (role : String) (failure : RuntimeError) :
    Fvapi.Store.ModelIO.callFailure (mapM π m) call callId count role failure =
      mapM π (Fvapi.Store.ModelIO.callFailure m call callId count role failure) := by
  unfold Fvapi.Store.ModelIO.callFailure
  simp only [world_errnoOf, errnoOf_π, updateCount_π, closeFailed_π]
  generalize Fvapi.Store.ModelIO.closeFailed (Fvapi.Store.ModelIO.updateCount m
    (Fvapi.Store.ModelIO.callName call) role (some false)) call = X
  simp only [mapM_persistence, mapM_descriptions, mapM_readBuffers, mapM_nextInode,
    mapM_nextDescription, mapM_sequence, mapM_counts, mapM_events, mapM_eventBytes,
    mapM_epoch, mapM_afterSequence, mapM_occurrences, mapM_program, mapM_cut, mapM_stopped,
    mapM_nextStop, mapM_acknowledged, mapM_exported, mapM_lockCreated, mapM_unkeyedIndex,
    mapM_temporaries, mapM_ids, mapM_cursors, mapM_instances, mapM_faults, mapM_retries,
    mapM_entropyActive, mapM_entropyPurpose, mapM_entropyOffset, mapM_collectingEntropy,
    mapM_lastFact, mapM_instanceId, mapM_lastEntropy, mapM_allocating, mapM_currentTemp,
    mapM_activeJob, mapM_primaryError, mapM_secondaryError, mapM_cleanupCompleted, mapM_locked,
    mapM_currentAttempted, mapM_installed, mapM_acquisition, mapM_openedRoot, mapM_eventLimit,
    mapM_byteLimit, mapM_windowLimit, Id.run, apply_ite (mapM π)]
  close_M

theorem issue_π (call : Call) (role : String) :
    ModelIO.issue (mapM π m) call role = match ModelIO.issue m call role with
      | .ok (before, injected) => .ok (mapM π before, injected)
      | .error e => .error (mapF π e) := by
  unfold ModelIO.issue
  rw [updateCount_π, executeStart_π]
  cases Fvapi.Store.ModelIO.executeStart (Fvapi.Store.ModelIO.updateCount m
      (Fvapi.Store.ModelIO.callName call) role none) call with
  | error e => rfl
  | ok before =>
    simp only [mapR_ok, bind, Except.bind, world_observed, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, world_requested, requested_π, mapM_counts, mapM_faults, mapM_entropyActive]
    generalize ModelFaults.select _ _ _ _ _ _ = selected
    cases selected with
    | error e => rfl
    | ok selected =>
      obtain ⟨faults, injected⟩ := selected
      dsimp only [pure, Except.pure]
      split
      · cases injected with
        | none => rfl
        | some r =>
          cases r with
          | short length =>
            simp only [throw, throwThe, MonadExceptOf.throw]
            split
            · next h => exact (ite_eq_left h).trans rfl
            · next h => exact (ite_eq_right h).trans rfl
          | errno e => rfl
          | zero => rfl
          | eintr n => rfl
      · rfl

theorem callProgress_π (call : Call) (callId count : Nat) (role : String) (value : Nat) :
    Fvapi.Store.ModelIO.callProgress (mapM π m) call callId count role value =
      mapM π (Fvapi.Store.ModelIO.callProgress m call callId count role value) := by
  unfold Fvapi.Store.ModelIO.callProgress
  cases call <;>
    simp only [Fvapi.Store.ModelIO.randomPurpose, Option.isSome_none, Option.isSome_some,
      Bool.false_eq_true, ↓reduceIte, Id.run, mapM_program, mapM_entropyOffset,
      mapM_entropyActive, mapM_collectingEntropy, pure, apply_ite (mapM π)] <;>
    close_M

theorem settle_π (call : Call) (callId count : Nat) (role : String)
    (result : Except RuntimeError (MachineOf Tables × Nat)) :
    ModelIO.settle (mapM π m) call callId count role (result.map fun r => (mapM π r.1, r.2)) =
      mapM π (ModelIO.settle m call callId count role result) := by
  unfold ModelIO.settle
  cases result with
  | error failure => exact callFailure_π m call callId count role failure
  | ok r =>
    obtain ⟨after, value⟩ := r
    simp only [Except.map, updateCount_π]
    exact callProgress_π _ call callId count role value

syntax "close_A" : tactic
macro_rules
  | `(tactic| close_A) => `(tactic| first
    | rfl
    | contradiction
    | ((try dsimp only); split <;> (try simp only [*, ↓reduceIte, mapM_persistence,
        mapM_descriptions, mapM_readBuffers, mapM_nextInode,
        mapM_nextDescription, mapM_nextCall, mapM_sequence, mapM_counts, mapM_events,
        mapM_eventBytes, mapM_epoch, mapM_afterSequence, mapM_occurrences, mapM_program, mapM_cut,
        mapM_stopped, mapM_nextStop, mapM_acknowledged, mapM_exported, mapM_lockCreated,
        mapM_unkeyedIndex, mapM_temporaries, mapM_ids, mapM_cursors, mapM_instances, mapM_faults,
        mapM_retries, mapM_entropyActive, mapM_entropyPurpose, mapM_entropyOffset,
        mapM_collectingEntropy, mapM_lastFact, mapM_instanceId, mapM_lastEntropy, mapM_allocating,
        mapM_currentTemp, mapM_activeJob, mapM_primaryError, mapM_secondaryError,
        mapM_cleanupCompleted, mapM_locked, mapM_currentAttempted, mapM_installed,
        mapM_acquisition, mapM_openedRoot, mapM_eventLimit, mapM_byteLimit, mapM_windowLimit,
        mk_π, emit_π, description_π, occurrence_π, callRole_π, operands_π, executeStart_π,
        executeResult_π, callFailure_π, updateCount_π, requested_π, map_ok_except,
        map_error_except, mapR_bind, bind_mapR, mapR_ok, mapR_error, mapR_pure, mapF_operation,
        mapF_diagnostic, mapF_usage, error_bind_except, pure_bind_except, mapR_ite]) <;> close_A)
    | (apply Eq.symm; split <;> (try simp only [*, ↓reduceIte, map_ok_except, map_error_except]) <;>
        (apply Eq.symm) <;> close_A)
    | (congr 1; funext a; close_A))

set_option maxHeartbeats 2000000 in
theorem action_π (instruction : Instruction) :
    Fvapi.Store.ModelIO.action (mapM π m) instruction =
      mapR π (Fvapi.Store.ModelIO.action m instruction) := by
  cases instruction <;> unfold Fvapi.Store.ModelIO.action <;>
    simp only [mapM_persistence, mapM_descriptions, mapM_readBuffers, mapM_nextInode,
      mapM_nextDescription, mapM_nextCall, mapM_sequence, mapM_counts, mapM_events, mapM_eventBytes,
      mapM_epoch, mapM_afterSequence, mapM_occurrences, mapM_program, mapM_cut, mapM_stopped,
      mapM_nextStop, mapM_acknowledged, mapM_exported, mapM_lockCreated, mapM_unkeyedIndex,
      mapM_temporaries, mapM_ids, mapM_cursors, mapM_instances, mapM_faults, mapM_retries,
      mapM_entropyActive, mapM_entropyPurpose, mapM_entropyOffset, mapM_collectingEntropy,
      mapM_lastFact, mapM_instanceId, mapM_lastEntropy, mapM_allocating, mapM_currentTemp,
      mapM_activeJob, mapM_primaryError, mapM_secondaryError, mapM_cleanupCompleted, mapM_locked,
      mapM_currentAttempted, mapM_installed, mapM_acquisition, mapM_openedRoot, mapM_eventLimit,
      mapM_byteLimit, mapM_windowLimit, mk_π, emit_π, description_π, occurrence_π, callRole_π,
      world_operands, operands_π, wholeRead_π, world_facts, factsOf_π, world_reused, world_seen,
      source_π, root_π,
      world_selectRoot, selectRoot_π, world_sealRoot, stepped_π, world_hash, world_observed,
      Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, mapR_error, mapR_pure, mapF_operation,
      throw, throwThe, MonadExceptOf.throw, error_bind_except, pure_bind_except] <;>
    first | close_A | skip
  case execute call callId count role =>
    rw [issue_π]
    cases ModelIO.issue m call role with
    | error e => rfl
    | ok r =>
      obtain ⟨before, injected⟩ := r
      show Except.ok (ModelIO.settle (mapM π before) call callId count role
        (Fvapi.Store.ModelIO.executeResult (mapM π before) call injected)) = _
      rw [executeResult_π, settle_π]
      rfl
  case equalBytes path bytes =>
    rw [reusedFile_π]
    cases Fvapi.Store.ModelIO.reusedFile m path with
    | error e => rfl
    | ok r =>
      obtain ⟨reader, node⟩ := r
      dsimp only [bind, Except.bind]
      split
      · next h => exact (ite_eq_left h).trans rfl
      · next h => exact (ite_eq_right h).trans rfl

end Emit

theorem runSteps_π : ∀ (fuel : Nat) (m : MachineOf Tables),
    ModelIO.runSteps fuel (mapM π m) = mapR π (ModelIO.runSteps fuel m)
  | 0, m => by
    unfold ModelIO.runSteps
    simp only [mapM_program, mapM_stopped, waits_model, Bool.false_eq_true, or_false, mapR_ite]
    split <;> rfl
  | fuel + 1, m => by
    unfold ModelIO.runSteps
    by_cases hs : m.stopped.isSome = true
    · simp only [mapM_stopped, hs, waits_model, Bool.or_false, ↓reduceIte]
      rfl
    · simp only [mapM_stopped, hs, waits_model, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      cases hp : m.program with
      | nil =>
        simp only [mapM_program, hp]
        rfl
      | cons instruction rest =>
        simp only [mapM_program, hp]
        change (Fvapi.Store.ModelIO.action (mapM π { m with program := rest }) instruction >>=
            fun machine => ModelIO.runSteps fuel machine) =
          mapR π (Fvapi.Store.ModelIO.action { m with program := rest } instruction >>=
            fun machine => ModelIO.runSteps fuel machine)
        rw [action_π, bind_mapR, mapR_bind]
        cases Fvapi.Store.ModelIO.action { m with program := rest } instruction with
        | ok a => exact runSteps_π fuel a
        | error e => rfl

/-- The machine-level refinement (reviewer-34 D2): a keyed run's result — success or failure, its
machine included — projects to the list run's result on the projected machine. -/
theorem run_π (m : MachineOf Tables) : ModelIO.run (mapM π m) = mapR π (ModelIO.run m) := by
  unfold ModelIO.run
  simp only [world_external, Bool.false_eq_true, ↓reduceIte, mapM_program, mapM_temporaries,
    mapM_persistence, world_liveBytes, liveBytes_π]
  exact runSteps_π _ m

theorem cleanup_π (m : MachineOf Tables) (primary : RuntimeError) (all : Bool) :
    ModelIO.cleanup (mapM π m) primary all = mapM π (ModelIO.cleanup m primary all) := rfl

theorem acknowledgeEpoch_π (m : MachineOf Tables) :
    ModelIO.acknowledgeEpoch (mapM π m) = mapM π (ModelIO.acknowledgeEpoch m) := rfl

theorem freshParent_owned : FvapiProof.Store.N22Exact.Core.VersionsOwned ModelIO.freshParent := by
  intro w inside
  simp [ModelIO.freshParent] at inside
  subst inside
  constructor
  · intro b hb; simp at hb
  · intro v hv; simp at hv

theorem fresh_π (events bytes windows : Nat) (temporaries : List Entropy) :
    mapM π (ModelIO.fresh events bytes windows temporaries : MachineOf Tables) =
      (ModelIO.fresh events bytes windows temporaries : MachineOf Persistence) := by
  show ({ (ModelIO.fresh events bytes windows temporaries : MachineOf Tables) with
    persistence := (Tables.ofPersistence ModelIO.freshParent).project } : MachineOf Persistence) = _
  have := FvapiProof.Store.N22Exact.Core.project_ofPersistence ModelIO.freshParent freshParent_owned
  simp only [Tables.ofPersistence, Tables.project, this]
  rfl

end FvapiProof.Store.N22Machine
