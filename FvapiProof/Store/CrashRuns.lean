import FvapiProof.Store.CrashEvaluate

open private Fvapi.Store.DevRuntime.ModelOps.spentConfig from Fvapi.Store.DevModel
open private Fvapi.Store.ModelIO.executeStart from Fvapi.Store.ModelIO

/-! U4B, B5: one run of the engine from a call to the next (contract `docs/contracts/U4B-native.md`
§ 4, O5). `Waits`: the state that a run leaves behind while the kernel has its call; `hears_flow`:
what the kernel's answer makes of it; `closed_told` + `drain_told`: how a failure is told. -/
namespace FvapiProof.Store.CrashRuns

open Fvapi.Json Fvapi.Store Fvapi.Store.ModelIO Fvapi.Sys Fvapi.Store.DevRuntime
open FvapiSpec.StoreNative (Kernel Reply after)
open FvapiRef.Store.NativeCalls
open FvapiProof.Store.CrashTurn FvapiProof.Store.CrashAnswer FvapiProof.Store.CrashDriver
  FvapiProof.Store.CrashFlow FvapiProof.Store.CrashStage FvapiProof.Store.CrashClose

variable {hash : Hash} {settings : Engine.Settings} {base state stopped : Native.State}
  {pending pending' : Deferred} {m m' : MachineOf Held} {k kernel : Kernel}
  {response : Native.Response}

/-- A run that waits: over the state it began from, its machine before the call. -/
structure Waits (base : Native.State) (pending : Deferred) (m : MachineOf Held)
    (state : Native.State) : Prop where
  is : state = ModelOps.pausedState base pending m
  idle : m.installed = false
  normal : pending.noNormalHeader = false

theorem paused_waits (idle : m.installed = false) (normal : pending.noNormalHeader = false) :
    Waits base pending m (ModelOps.pausedState base pending m) := ⟨rfl, idle, normal⟩

/-- What a run goes on from holds what it began from. -/
structure Over (base state : Native.State) : Prop where
  root : state.root = base.root
  staged : state.staged = base.staged
  founder : state.founder = base.founder
  instanceId : state.instanceId = base.instanceId
  opened : state.opened = base.opened
  poisoned : state.poisoned = base.poisoned
  reads : state.reads = base.reads
  queue : state.queue = base.queue
  transferNext : state.transferNext = base.transferNext
  replaced : state.replaced = base.replaced
  transfer : base.transfer = none → state.transfer = none

theorem over_refl (state : Native.State) : Over state state :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩

/-- However often it has stopped. -/
theorem Waits.over (waits : Waits base pending m state) : Over base { state with model := none } :=
    by
  obtain ⟨is, idle, _⟩ := waits
  subst is
  simp only [ModelOps.pausedState, saveState, restoreState, idle, Bool.false_eq_true, ↓reduceIte]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

theorem Over.waits (over : Over base state) (idle : m.installed = false)
    (normal : pending.noNormalHeader = false) :
    Waits base pending m (tells state (.paused pending m)).state := by
  refine ⟨?_, idle, normal⟩
  have same : { pending with noNormalHeader := false } = pending := by
    cases pending
    cases normal
    rfl
  show ModelOps.pausedState state { pending with noNormalHeader := false } m = _
  rw [same]
  simp only [ModelOps.pausedState, saveState, restoreState, idle, Bool.false_eq_true, ↓reduceIte,
    over.root, over.staged, over.founder, over.instanceId, over.opened, over.poisoned, over.reads,
    over.queue, over.transferNext, over.replaced]

/-- Nothing is installed at a call. -/
theorem _root_.FvapiProof.Store.CrashStage.Stage.idle {root : Files.RootPath}
    {ask : Kernel → FvapiSpec.StoreNative.Call → Prop} {I : CrashMoves.Disk → Prop}
    {done : MachineOf Held → Kernel → Prop} {lock : Option Nat}
    {heard : List (FvapiSpec.StoreNative.Call × Reply)} {c : ModelIO.Call} {id n : Nat}
    {role : String} {rest : List Instruction} (stage : Stage hash root ask I done lock heard m k)
    (head : m.program = .execute c id n role :: rest) : m.installed = false := by
  cases stage with
  | going fair _ _ _ =>
    refine Bool.eq_false_iff.mpr fun is => ?_
    exact fair.shapely.last is (.execute c id n role) (by rw [head]; exact List.mem_cons_self)
  | cleaning _ cleaning _ _ => exact cleaning.idle

/-- The request is no export, nor a close that is still draining. -/
def Alone (pending : Deferred) : Prop :=
  textAt pending.request "op" ≠ "export" ∧
    ¬ (textAt pending.request "op" = "close" ∧ textAt pending.header "op" = "drain")

theorem finish_alone (alone : Alone pending) {first : Native.Response}
    (finished : @finishRun Held (Held.world hash) (Engine.host settings)
      Engine.fixtures id pending first = .ok response) :
    response = first := by
  unfold finishRun at finished
  rw [ite_eq_right alone.2, ite_eq_right alone.1] at finished
  cases finished
  rfl

/-- The kernel's answer: the machine behind it + what the run comes to from there. -/
theorem hears_flow {w : Native.Waiting} {reply : Files.Reply} (waits : Waits base pending m state)
    (alone : Alone pending)
    (run : @Native.waiting (Held.world hash) state = .ok (some (stopped, w)))
    (inside : kernel ∈ after k (callOf w.request) (replyOf reply))
    (heard : @Native.answered (Held.world hash) (Engine.host settings)
      Engine.fixtures stopped w reply =
        .ok response) :
    stopped = { state with model := none } ∧ ∃ m' out, Heard hash m k w.request reply m' kernel ∧
      Flow hash stopped pending m' out ∧ response = tells stopped out := by
  obtain ⟨m0, rest, fault, own, model, is, head, issued, asks⟩ := waiting_run run
  obtain ⟨result, first, took, resumed, ends⟩ := answered_run heard
  rw [waits.is] at own model
  obtain rfl : pending = w.pending := Option.some.inj own
  obtain rfl : m = m0 := Option.some.inj model
  obtain ⟨out, flow, tells'⟩ := resume_flow waits.normal resumed
  refine ⟨is, _, out, ⟨⟨_, _, _, _, _, _, _, _, head, issued, asks, took, rfl⟩, inside⟩, flow, ?_⟩
  rcases ends with ⟨_, same⟩ | ⟨_, finished⟩
  · exact same.trans tells'
  · exact (finish_alone alone finished).trans tells'

/-! A run that waits within one piece of its program. -/

section Paused

variable {root : Files.RootPath} {ask : Kernel → FvapiSpec.StoreNative.Call → Prop}
  {I : CrashMoves.Disk → Prop} {done : MachineOf Held → Kernel → Prop} {lock : Option Nat}
  {heard : List (FvapiSpec.StoreNative.Call × Reply)}

/-- It has asked the kernel for a call + waits for its answer. -/
structure Paused (hash : Hash) (root : Files.RootPath)
    (ask : Kernel → FvapiSpec.StoreNative.Call → Prop) (I : CrashMoves.Disk → Prop)
    (done : MachineOf Held → Kernel → Prop) (lock : Option Nat) (base : Native.State)
    (pending : Deferred) (heard : List (FvapiSpec.StoreNative.Call × Reply)) (k : Kernel)
    (state : Native.State) (m : MachineOf Held) : Prop where
  waits : Waits base pending m state
  head : ∃ c id n role rest, m.program = .execute c id n role :: rest
  stage : Stage hash root ask I done lock heard m k

/-- What the driver says that it waits for. -/
theorem Paused.asks (paused : Paused hash root ask I done lock base pending heard k state m)
    {w : Native.Waiting}
    (run : @Native.waiting (Held.world hash) state = .ok (some (stopped, w))) :
    stopped = { state with model := none } ∧ Asks hash m w.request := by
  obtain ⟨m0, rest, fault, own, model, is, head, issued, asks⟩ := waiting_run run
  rw [paused.waits.is] at model
  obtain rfl : m = m0 := Option.some.inj model
  exact ⟨is, _, _, _, _, _, _, _, head, issued, asks⟩

theorem Paused.total [Closes ask]
    (paused : Paused hash root ask I done lock base pending heard k state m)
    (shape : ∀ {m k i rest}, done m k → m.program = i :: rest → ∃ c, i = .before c) :
    ∃ stopped w, @Native.waiting (Held.world hash) state = .ok (some (stopped, w)) := by
  obtain ⟨c, id, n, role, rest, head⟩ := paused.head
  obtain ⟨steady, going, _⟩ := paused.stage.fine shape head
  obtain ⟨w, run, _⟩ := waiting_total (s := state) (pd := pending) (m := m)
    (by rw [paused.waits.is]; rfl) (by rw [paused.waits.is]; rfl) steady going head
  exact ⟨_, w, run⟩

/-- The call is one that the piece may issue. -/
theorem Paused.fine [Closes ask]
    (paused : Paused hash root ask I done lock base pending heard k state m)
    (shape : ∀ {m k i rest}, done m k → m.program = i :: rest → ∃ c, i = .before c)
    {w : Native.Waiting}
    (run : @Native.waiting (Held.world hash) state = .ok (some (stopped, w))) :
    Fine ask root.name k (callOf w.request) ∧
      (∀ path, w.request = .openParent path → path = root.parent) ∧
      ((∃ call ∈ heard, FvapiSpec.StoreNative.fatal call.1 call.2 = true) →
        ∃ file, callOf w.request = .close file) := by
  obtain ⟨c, id, n, role, rest, head⟩ := paused.head
  obtain ⟨steady, _, _, fine, closes⟩ := paused.stage.fine shape head
  have asks := (paused.asks run).2
  exact ⟨fine _ asks, fun path is => asks_parent steady (is ▸ asks), fun failed =>
    closes failed _ asks⟩

/-- What a call on its way to the kernel leaves alone. -/
def shut (m : MachineOf Held) :=
    (m.descriptions, m.persistence.entries, m.nextDescription, m.locked,
  m.readBuffers)

theorem start_shut {c : ModelIO.Call} {s : MachineOf Held}
    (ran : Fvapi.Store.ModelIO.executeStart m c = .ok s) : shut s = shut m := by
  refine NativeRun.yields_of (post := fun s : MachineOf Held => shut s = shut m) ?_ ran
  unfold Fvapi.Store.ModelIO.executeStart
  repeat' (first
    | (with_reducible apply NativeRun.yields_throw)
    | (with_reducible apply NativeRun.yields_error)
    | (with_reducible apply NativeRun.yields_pure)
    | (with_reducible apply NativeRun.yields_ok)
    | (with_reducible apply NativeRun.yields_bind; intro _ _)
    | split
    | (dsimp only))
  all_goals first
    | rfl
    | (cases ‹EntropyPurpose› <;> rfl)

/-- Nothing that is open. -/
theorem issue_table {c : ModelIO.Call} {role : String} {fault : Option ModelFaults.Result}
    {s : MachineOf Held} {t : List CrashTable.Open} (table : CrashTable.Table m k t)
    (issued : @issue Held (Held.world hash) m c role = .ok (s, fault)) : CrashTable.Table s k t :=
      by
  letI := Held.world hash
  have same : shut s = shut m := by
    refine NativeRun.yields_of (post := fun pair : MachineOf Held × Option ModelFaults.Result =>
      shut pair.1 = shut m) ?_ issued
    obtain ⟨counts, counted⟩ := plain_count hash m (callName c) role none
    unfold issue
    rw [counted]
    refine NativeRun.yields_bind fun before started => ?_
    have started := start_shut started
    repeat' (first
      | (with_reducible apply NativeRun.yields_throw)
      | (with_reducible apply NativeRun.yields_error)
      | (with_reducible apply NativeRun.yields_pure)
      | (with_reducible apply NativeRun.yields_ok)
      | (with_reducible apply NativeRun.yields_bind; intro _ _)
      | split
      | (dsimp only))
    all_goals exact started
  simp only [shut, Prod.mk.injEq] at same
  exact table.keeps same.1 same.2.1 same.2.2.1 same.2.2.2.1
    (by rw [same.2.2.2.2]; exact table.buffers)
    rfl rfl

/-- Every answer that the kernel text admits can be heard. -/
theorem heard_total {c : ModelIO.Call} {id n : Nat} {role : String} {rest : List Instruction}
    {s : MachineOf Held} {fault : Option ModelFaults.Result} {libc : Files.Call}
    {reply : Files.Reply} (good : CrashMoves.Good I m k)
    (head : m.program = .execute c id n role :: rest)
    (issued : @issue Held (Held.world hash) { m with program := rest } c role = .ok (s, fault))
    (asks : Held.request s c = some libc)
      (inside : kernel ∈ after k (callOf libc) (replyOf reply)) :
    ∃ m', Heard hash m k libc reply m' kernel := by
  obtain ⟨t, at'⟩ := good
  have table : CrashTable.Table { m with program := rest } k t :=
    at'.table.keeps rfl rfl rfl rfl at'.table.buffers rfl rfl
  obtain ⟨result, took⟩ := take_total (issue_table table issued) asks inside
  exact ⟨_, ⟨c, id, n, role, rest, s, fault, result, head, issued, asks, took, rfl⟩, inside⟩

/-- What the disk is behind the call, its answer heard or not. -/
theorem Paused.leaves [Closes ask]
    (paused : Paused hash root ask I done lock base pending heard k state m)
    (shape : ∀ {m k i rest}, done m k → m.program = i :: rest → ∃ c, i = .before c)
    {w : Native.Waiting} {reply : Files.Reply}
    (run : @Native.waiting (Held.world hash) state = .ok (some (stopped, w)))
    (inside : kernel ∈ after k (callOf w.request) (replyOf reply)) :
    I kernel.disk ∨ ∃ m', done m' kernel := by
  obtain ⟨m0, rest, fault, _, model, _, head, issued, asks⟩ := waiting_run run
  rw [paused.waits.is] at model
  obtain rfl : m = m0 := Option.some.inj model
  obtain ⟨_, _, good, _⟩ := paused.stage.fine shape head
  obtain ⟨m', answer⟩ := heard_total good head issued asks inside
  cases paused.stage with
  | going fair _ _ keeps =>
    have next := keeps.next fun is => by
      obtain ⟨_, same⟩ := shape is head
      cases same
    rcases (next.2.2.2.2 _ _ (answer.turn fair.steady.going (.inl trivial))).here with is | ⟨_, at'⟩
    · exact .inr ⟨m', is⟩
    · exact .inl at'.holds
  | cleaning _ cleaning _ keeps =>
    have next := keeps.next fun is => by
      rw [is.program] at head
      cases head
    rcases (next.2.2.2.2 _ _ (answer.turn cleaning.steady.going (.inl trivial))).here with is |
      ⟨_, at'⟩
    · obtain ⟨_, at', _⟩ := is.at'
      exact .inl at'.holds
    · exact .inl at'.holds

/-- What it comes to behind the kernel's answer. -/
theorem Paused.hears (paused : Paused hash root ask I done lock base pending heard k state m)
    (alone : Alone pending) (alive : Alive k)
    (shape : ∀ {m k i rest}, done m k → m.program = i :: rest → ∃ c, i = .before c)
    (op : ["init", "open", "recover", "close"].contains (textAt pending.header "op") = lock.isNone)
    {w : Native.Waiting} {reply : Files.Reply}
    (run : @Native.waiting (Held.world hash) state = .ok (some (stopped, w)))
    (inside : kernel ∈ after k (callOf w.request) (replyOf reply))
    (heard' : @Native.answered (Held.world hash) (Engine.host settings)
      Engine.fixtures stopped w reply =
        .ok response) :
    Over base stopped ∧ ∃ m' out, Hears hash root ask I done lock
      ((callOf w.request, replyOf reply) :: heard) m' kernel stopped pending out ∧
        response = tells stopped out := by
  obtain ⟨rfl, m', out, answer, flow, is⟩ := hears_flow paused.waits alone run inside heard'
  exact ⟨paused.waits.over, m', out, paused.stage.hears alive shape answer op flow, is⟩

/-- It waits for the one call that gives a file the name CURRENT; `behind`: whatever is answered. -/
structure Asked (hash : Hash) (root : Files.RootPath)
    (ask : Kernel → FvapiSpec.StoreNative.Call → Prop) (I : CrashMoves.Disk → Prop)
    (behind : MachineOf Held → Kernel → Prop) (lock : Option Nat) (base : Native.State)
    (pending : Deferred) (heard : List (FvapiSpec.StoreNative.Call × Reply)) (k : Kernel)
    (state : Native.State) (m : MachineOf Held) : Prop where
  waits : Waits base pending m state
  fair : Fair root heard m
  calm : ∀ call ∈ heard, FvapiSpec.StoreNative.fatal call.1 call.2 = false
  batch : ∀ inode, lock = some inode → Batch inode heard m k
  renames : Renames (hash := hash) (sick := True) (ask := ask) (CrashMoves.Good I) behind m k

/-- A piece that ends before that call runs into it. -/
theorem near_asked {behind : MachineOf Held → Kernel → Prop} {out : ModelOps.SegmentOf Held}
    (over : Over base state) (normal : pending.noNormalHeader = false) (fair : Fair root heard m)
    (calm : ∀ call ∈ heard, FvapiSpec.StoreNative.fatal call.1 call.2 = false)
    (batch : ∀ inode, lock = some inode → Batch inode heard m k)
    (near : Nears (hash := hash) (sick := True) (ask := ask) (CrashMoves.Good I) behind m k)
    (flow : Flow hash state pending m out) :
    ∃ m1, out = .paused pending m1 ∧
      Asked hash root ask I behind lock base pending heard k (tells state out).state m1 := by
  obtain ⟨m1, c, id, n, role, rest, inner, head, renames, is⟩ := near_flow fair.steady near flow
  have fair1 := inner.fair fair
  have idle : m1.installed = false := Bool.eq_false_iff.mpr fun installed =>
    fair1.shapely.last installed (.execute c id n role) (by rw [head]; exact List.mem_cons_self)
  subst is
  exact ⟨m1, rfl, over.waits idle normal, fair1, calm,
    fun inode held => (batch inode held).inner fair.steady inner, renames⟩

theorem Asked.asks {behind : MachineOf Held → Kernel → Prop}
    (asked : Asked hash root ask I behind lock base pending heard k state m) {w : Native.Waiting}
    (run : @Native.waiting (Held.world hash) state = .ok (some (stopped, w))) :
    stopped = { state with model := none } ∧ Asks hash m w.request := by
  obtain ⟨m0, rest, fault, own, model, is, head, issued, asks⟩ := waiting_run run
  rw [asked.waits.is] at model
  obtain rfl : m = m0 := Option.some.inj model
  exact ⟨is, _, _, _, _, _, _, _, head, issued, asks⟩

theorem Asked.total {behind : MachineOf Held → Kernel → Prop}
    (asked : Asked hash root ask I behind lock base pending heard k state m) :
    ∃ stopped w, @Native.waiting (Held.world hash) state = .ok (some (stopped, w)) := by
  obtain ⟨c, id, n, role, rest, head⟩ := asked.renames.head
  obtain ⟨w, run, _⟩ := waiting_total (s := state) (pd := pending) (m := m)
    (by rw [asked.waits.is]; rfl)
      (by rw [asked.waits.is]; rfl) asked.fair.steady asked.renames.going
      head
  exact ⟨_, w, run⟩

theorem Asked.fine {behind : MachineOf Held → Kernel → Prop}
    (asked : Asked hash root ask I behind lock base pending heard k state m) {w : Native.Waiting}
    (run : @Native.waiting (Held.world hash) state = .ok (some (stopped, w))) :
    FvapiSpec.StoreNative.selects (callOf w.request) = true ∧
      FvapiSpec.StoreNative.Legal k (callOf w.request) ∧
      FvapiSpec.StoreNative.Proper root.name k (callOf w.request) ∧ ask k (callOf w.request) ∧
      ∀ path, w.request = .openParent path → path = root.parent := by
  have asks := (asked.asks run).2
  obtain ⟨is, legal, proper, own⟩ := asked.renames.asks _ asks
  exact ⟨is, legal, asked.fair.steady.root ▸ proper, own, fun path is =>
    asks_parent asked.fair.steady (is ▸ asks)⟩

theorem Asked.leaves {ask' : Kernel → FvapiSpec.StoreNative.Call → Prop}
    {I' : CrashMoves.Disk → Prop} {done' : MachineOf Held → Kernel → Prop}
    (asked : Asked hash root ask I
      (Keeps hash True ask' (CrashMoves.Good I') done') lock base pending
      heard k state m) {w : Native.Waiting} {reply : Files.Reply}
    (run : @Native.waiting (Held.world hash) state = .ok (some (stopped, w)))
    (inside : kernel ∈ after k (callOf w.request) (replyOf reply)) :
    I' kernel.disk ∨ ∃ m', done' m' kernel := by
  obtain ⟨m0, rest, fault, _, model, _, head, issued, asks⟩ := waiting_run run
  rw [asked.waits.is] at model
  obtain rfl : m = m0 := Option.some.inj model
  obtain ⟨m', answer⟩ := heard_total asked.renames.here head issued asks inside
  rcases (asked.renames.next _ _ (answer.turn asked.fair.steady.going (.inl trivial))).here with is
    |
    ⟨_, at'⟩
  · exact .inr ⟨m', is⟩
  · exact .inl at'.holds

/-- What it comes to behind that call, whatever was answered. -/
theorem Asked.hears {ask' : Kernel → FvapiSpec.StoreNative.Call → Prop}
    {I' : CrashMoves.Disk → Prop} {done' : MachineOf Held → Kernel → Prop}
    (asked : Asked hash root ask I
      (Keeps hash True ask' (CrashMoves.Good I') done') lock base pending
      heard k state m)
    (alone : Alone pending) (alive : Alive k)
    (only : lock.isSome = true → ∀ {k call}, ask k call → ∃ directory source target,
      call = .replace directory source target)
    (shape : ∀ {m k i rest}, done' m k → m.program = i :: rest → ∃ c, i = .before c)
    (op : ["init", "open", "recover", "close"].contains (textAt pending.header "op") = lock.isNone)
    {w : Native.Waiting} {reply : Files.Reply}
    (run : @Native.waiting (Held.world hash) state = .ok (some (stopped, w)))
    (inside : kernel ∈ after k (callOf w.request) (replyOf reply))
    (heard' : @Native.answered (Held.world hash) (Engine.host settings)
      Engine.fixtures stopped w reply =
        .ok response) :
    Over base stopped ∧ ∃ m' out, Hears hash root ask' I' done' lock
      ((callOf w.request, replyOf reply) :: heard) m' kernel stopped pending out ∧
        response = tells stopped out := by
  obtain ⟨_, legal, _, own, _⟩ := asked.fine run
  obtain ⟨rfl, m', out, answer, flow, is⟩ := hears_flow asked.waits alone run inside heard'
  exact ⟨asked.waits.over, m', out, answered asked.fair asked.calm asked.batch asked.renames.here
    alive legal (fun some' _ => only some' own) shape answer
      (asked.renames.next _ _ (answer.turn asked.fair.steady.going (.inl trivial))) op flow, is⟩

end Paused

/-! How a run that has done its work is told. -/

theorem merge_nothing (selected : CandidateData) : selected.mergeSources {} = .ok selected := by
  unfold CandidateData.mergeSources
  rw [Std.ExtTreeMap.foldlM_eq_foldlM_toList]
  rfl

theorem acquired_other (other : textAt pending.request "op" ∉ ["init", "open", "recover"]) :
    ModelOps.acquiredTarget pending m = .ok pending := by
  unfold ModelOps.acquiredTarget
  rw [ite_eq_left other]
  rfl

theorem acquired_made (is : textAt pending.request "op" ∈ ["init", "open", "recover"])
    (made : m.openedRoot = none) :
    ModelOps.acquiredTarget pending m = .ok { pending with target := { pending.target with
      instanceId := m.instanceId.getD pending.target.instanceId } } := by
  unfold ModelOps.acquiredTarget
  rw [ite_eq_right (fun other => other is), made]
  rfl

theorem acquired_opened {sealed : SealedRoot}
    (is : textAt pending.request "op" ∈ ["init", "open", "recover"])
    (opened : m.openedRoot = some sealed) (blank : pending.target.staged = {}) :
    ModelOps.acquiredTarget pending m = .ok { pending with
      target := { pending.target with
        instanceId := m.instanceId.getD pending.target.instanceId
        root := some sealed
        staged := sealed.data
        founder := sealed.state.founder
        opened := true
        poisoned := false
        reads := {}
        queue := {} }
      header := DevRender.ok (textAt pending.request "op") (DevRender.summary sealed.state) } := by
  unfold ModelOps.acquiredTarget
  rw [ite_eq_right (fun other => other is), opened]
  simp only [blank, merge_nothing]
  rfl

/-- A configuration that scripts no answer. -/
structure Spent (config : DevConfig.Config) : Prop where
  ids : config.ids = []
  cursors : config.cursors = []
  temporaries : config.temporaries = []
  instances : config.instances = []

/-- None is taken from it. -/
theorem spent_same {root : Files.RootPath} {saved : SavedState} {config : DevConfig.Config}
    (steady : Steady root m) (own : Spent config)
    (is : saved.config = some config) :
    Fvapi.Store.DevRuntime.ModelOps.spentConfig saved m = some config := by
  unfold Fvapi.Store.DevRuntime.ModelOps.spentConfig
  rw [is]
  show some { config with
    temporaries := m.temporaries
    ids := m.ids
    cursors := m.cursors
    instances := m.instances } = _
  rw [steady.temporaries, steady.ids, steady.cursors, steady.instances]
  obtain ⟨ids, cursors, temporaries, instances⟩ := own
  cases config
  cases ids
  cases cursors
  cases temporaries
  cases instances
  rfl

/-- Nothing is left to evaluate: what the run was for is told. -/
theorem ends_flow {root : Files.RootPath} {out : ModelOps.SegmentOf Held} (steady : Steady root m)
    (over : m.program = []) (took : ModelOps.acquiredTarget pending m = .ok pending')
    (plain : pending'.evaluation = none) (flow : Flow hash state pending m out) :
    out = .final ⟨{ restoreState { pending'.target with
      config := Fvapi.Store.DevRuntime.ModelOps.spentConfig pending'.target m } (some m) with
        transferNext := state.transferNext
        replaced := if m.installed then none else state.replaced }, .value pending'.header []⟩ := by
  have advanced : ModelOps.advanceEvaluation pending' m = .ok (pending', m, false) := by
    unfold ModelOps.advanceEvaluation
    rw [plain]
    rfl
  rcases over_flow steady over flow with ⟨_, other, _⟩ | ⟨p, same, rest⟩
  · rw [took] at other
    cases other
  · rw [took] at same
    cases same
    rcases rest with ⟨_, _, other, _⟩ | ⟨_, _, last, is⟩
    · rw [advanced] at other
      cases other
    · rw [advanced] at last
      cases last
      exact is

/-! How a failure is told. -/

/-- An init, an open or a close tells the error itself. -/
theorem closed_told {failure : RuntimeError}
    (other : textAt pending.header "op" ∉ ["batch", "drain"])
    (told : ModelOps.failedReply state pending m failure = .ok response) :
    response.state.pending = none ∧ response.reply.error?.isSome = true := by
  unfold ModelOps.failedReply ModelOps.failedHeader at told
  simp only [other, not_false_eq_true, ↓reduceIte, pure_bind] at told
  split at told <;> cases told <;> refine ⟨rfl, ?_⟩ <;>
    exact (congrArg Option.isSome (CrashRest.error_told _ _)).trans rfl

/-- A run that has closed all that it had open + tells why. -/
structure Shut (heard : List (FvapiSpec.StoreNative.Call × Reply)) (response : Native.Response)
    (k : Kernel) : Prop where
  over : response.state.pending = none
  error : response.reply.error?.isSome = true
  excused : FvapiProof.Store.CrashExcuse.Excused heard
  held : k.held = []
  free : k.locked = none

theorem table_shut (table : CrashTable.Table m k []) : k.held = [] ∧ k.locked = none := by
  constructor
  · cases is : k.held with
    | nil => rfl
    | cons held rest =>
      obtain ⟨_, ⟨⟩, _⟩ := table.only held (by rw [is]; exact List.mem_cons_self)
  · rcases table.lock with ⟨_, free, _⟩ | ⟨_, inside, _⟩
    · exact free
    · cases inside

theorem failed_shut {root : Files.RootPath} {I : CrashMoves.Disk → Prop}
    {out : ModelOps.SegmentOf Held}
    {heard : List (FvapiSpec.StoreNative.Call × Reply)}
    (failed : Failed root I none heard m k state pending out)
    (other : textAt pending.header "op" ∉ ["batch", "drain"]) : Shut heard (tells state out) k := by
  obtain ⟨_, _, excused, ⟨t, at', all, _⟩, _, _, _, told, rfl⟩ := failed
  obtain ⟨over, error⟩ := closed_told other told
  cases all rfl
  exact ⟨over, error, excused, (table_shut at'.table).1, (table_shut at'.table).2⟩

/-- What a drain that has failed tells of one of its commands: an error of its own, or how far the
batch had come. -/
def halted (m : MachineOf Held) (outcome : Value) : Value :=
  if present outcome "error" then outcome else
    .object [("error", DevRender.runtimeError (.stopped
      (if m.currentAttempted then .indeterminate else .knownNotCommitted)))]

/-- A drain's tickets are told, the store stays in hand with the root from before, poisoned. -/
theorem drain_told {failure : RuntimeError} {sealed : SealedRoot} (idle : m.installed = false)
    (is : textAt pending.header "op" = "drain") (rooted : state.root = some sealed)
    (told : ModelOps.failedReply state pending m failure = .ok response) :
    ∃ queue', settleTickets state.queue (state.queue.waiting.take pending.tickets.length)
        ((arrayAt (field pending.header "result") "settled").map fun item =>
          halted m (field item "result")) (DevReply.terminalCharge sealed.state) = .ok queue' ∧
      response.state = { state with
        config := Fvapi.Store.DevRuntime.ModelOps.spentConfig pending.target m
        model := some m
        staged := pending.target.staged
        pending := none
        poisoned := true
        queue := queue'
        replaced := if m.currentAttempted then pending.target.root else state.replaced } := by
  unfold ModelOps.failedReply ModelOps.failedHeader at told
  rw [is] at told
  simp only [idle, rooted, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
    or_false, or_true, not_true_eq_false] at told
  have same : ((arrayAt (field pending.header "result") "settled").map fun item => Value.object
      [("ticket", field item "ticket"), ("result", halted m (field item "result"))]).map
        (fun item => field item "result") =
      (arrayAt (field pending.header "result") "settled").map fun item =>
        halted m (field item "result") := by
    rw [List.map_map]
    refine List.map_congr_left fun item _ => ?_
    show field (Value.object _) "result" = _
    unfold field
    rw [FvapiProof.Store.StartupProject.member_object]
    rfl
  simp only [show ("drain" = "batch") = False from by simp,
    show ("drain" = "export") = False from by simp, ↓reduceIte] at told
  obtain ⟨pair, went, told⟩ := FvapiProof.Store.TierB.bind_eq_ok told
  split at went
  · cases went
  next queue' settles =>
  cases went
  cases told
  unfold halted at same ⊢
  rw [same] at settles
  refine ⟨queue', settles, ?_⟩
  rw [rooted]
  simp

end FvapiProof.Store.CrashRuns
