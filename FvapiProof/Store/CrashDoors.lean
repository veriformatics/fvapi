import FvapiProof.Store.CrashRuns

open private Fvapi.Store.DevRuntime.ModelOps.spentConfig from Fvapi.Store.DevModel
open private Fvapi.Store.Session.framed from Fvapi.Store.Session
open private Fvapi.Store.DevRuntime.closeStore Fvapi.Store.DevRuntime.closeQueue
  Fvapi.Store.DevRuntime.checked Fvapi.Store.DevRuntime.operationSchema
  Fvapi.Store.DevRuntime.initStore Fvapi.Store.DevRuntime.success from Fvapi.Store.DevRuntime

/-! U4B, B5: a store taken in hand + let go (contract `docs/contracts/U4B-native.md` § 4, O3, O5):
what the runs of an open, a close + an init come to, from their first call to their answer. -/
namespace FvapiProof.Store.CrashDoors

open Fvapi.Json Fvapi.Store Fvapi.Store.ModelIO Fvapi.Sys Fvapi.Store.DevRuntime
open FvapiSpec.Store.Formats
open FvapiSpec.StoreNative (Kernel Reply after fatal)
open FvapiSpec.StoreModel (toLimits)
open FvapiSpec.Store (Acknowledgments)
open FvapiRef.Store.NativeCalls
open FvapiProof.Store.CrashTurn FvapiProof.Store.CrashAnswer FvapiProof.Store.CrashTable
  FvapiProof.Store.CrashMoves FvapiProof.Store.CrashStands FvapiProof.Store.CrashReplace
  FvapiProof.Store.CrashUnborn FvapiProof.Store.CrashShelf FvapiProof.Store.CrashShape
  FvapiProof.Store.CrashClose
  FvapiProof.Store.CrashDriver FvapiProof.Store.CrashExcuse FvapiProof.Store.CrashFlow
  FvapiProof.Store.CrashStage FvapiProof.Store.CrashWorld FvapiProof.Store.CrashSession
  FvapiProof.Store.CrashOpens FvapiProof.Store.CrashRuns FvapiProof.Store.CrashClosure
  FvapiProof.Store.CrashInit FvapiProof.Store.CrashPublication FvapiProof.Store.CrashTemp
  FvapiProof.Store.CrashPath
open FvapiProof.Store.WriterInstalled (ceilings)

variable {hash : Hash} {settings : Engine.Settings} {k k0 kernel : Kernel}
  {heard : List (FvapiSpec.StoreNative.Call × Reply)} {response : Native.Response}

section Opens

variable {limits : Limits} {wall : Nat} {honest met : Prop} {record : Acknowledgments}

/-- What an open's run is for. -/
abbrev Finds (hash : Hash) (name : String) (honest : Prop) (record : Acknowledgments) (met : Prop)
    (k0 : Kernel) (m : MachineOf Held) (k : Kernel) : Prop :=
  ∃ sealed s inode t root top, Opened hash name honest record met k0 m k sealed s inode t root top

/-- What an open comes to. -/
inductive Opening (hash : Hash) (settings : Engine.Settings) (limits : Limits) (wall : Nat)
    (honest : Prop) (record : Acknowledgments) (met : Prop) (k0 : Kernel)
    (heard : List (FvapiSpec.StoreNative.Call × Reply)) (k : Kernel) (response : Native.Response) :
    Prop
  | waits {m : MachineOf Held} : response.state.pending.isSome = true →
      Paused hash settings.root Still Ground
        (Finds hash settings.root.name honest record met k0) none
        (born settings limits wall) (openPending settings limits wall) heard k response.state m →
      Opening hash settings limits wall honest record met k0 heard k response
  | ready {m : MachineOf Held} {sealed : SealedRoot} {s : Site} {inode : Nat} {t : List Open}
      {root : Open} {top : Space → Open} {n : Nat} {r : Option SealedRoot} :
      (∀ call ∈ heard, fatal call.1 call.2 = false) → Steady settings.root m →
      Opened hash settings.root.name honest record met k0 m k sealed s inode t root top →
      response = ⟨{
        config := some (Engine.config settings limits wall)
        root := some sealed
        staged := sealed.data
        founder := sealed.state.founder
        instanceId := m.instanceId.getD ""
        opened := true
        model := some m
        transferNext := n
        replaced := r },
          .value (DevRender.ok "open" (DevRender.summary sealed.state)) []⟩ →
      Opening hash settings limits wall honest record met k0 heard k response
  | shut : Shut heard response k →
      Opening hash settings limits wall honest record met k0 heard k response

theorem spent (settings : Engine.Settings) (limits : Limits) (wall : Nat) :
    Spent (Engine.config settings limits wall) := ⟨rfl, rfl, rfl, rfl⟩

theorem open_op : textAt (openPending settings limits wall).header "op" = "open" := by
  show textAt (Value.object _) "op" = _
  unfold textAt
  rw [FvapiProof.Store.StartupProject.member_object]
  rfl

theorem open_fair (root : Files.RootPath) (limits : Limits) : Fair root []
    (openMachine root limits) where
  steady := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  first := rfl
  whole := rfl
  shapely := ⟨shaped_opening _ _, fun is => by cases is⟩

/-- Where it goes on from `state`. -/
theorem opening_hears {state : Native.State} {m : MachineOf Held} {out : ModelOps.SegmentOf Held}
    (over : Over (born settings limits wall) state)
    (hears : Hears hash settings.root Still Ground
      (Finds hash settings.root.name honest record met k0) none heard m k state
        (openPending settings limits wall) out) :
    Opening hash settings limits wall honest record met k0 heard k (tells state out) := by
  cases hears with
  | waits head stage is =>
    subst is
    exact .waits rfl ⟨over.waits (stage.idle head) rfl, ⟨_, _, _, _, _, head⟩, stage⟩
  | reached inner fair calm batch found flow =>
    obtain ⟨sealed, s, inode, t, root, top, opened⟩ := found
    have took := acquired_opened (pending := openPending settings limits wall)
      (by show textAt (.obj _) "op" ∈ _; decide) opened.opened rfl
    have is := ends_flow fair.steady opened.program took rfl flow
    subst is
    rename_i m1
    refine .ready (n := state.transferNext) (r := if m1.installed then none else state.replaced)
      calm fair.steady opened ?_
    show (⟨{ restoreState { (openPending settings limits wall).target with
        config := Fvapi.Store.DevRuntime.ModelOps.spentConfig
          (openPending settings limits wall).target m1 } (some m1) with
            root := some sealed
            staged := sealed.data
            founder := sealed.state.founder
            instanceId := m1.instanceId.getD ""
            opened := true
            transferNext := state.transferNext
            replaced := if m1.installed then none else state.replaced }, _⟩ : Native.Response) = _
    rw [spent_same fair.steady (spent settings limits wall) rfl]
    rfl
  | failed failed =>
    exact .shut (failed_shut failed (by rw [open_op]; decide))

theorem opens_shape {m : MachineOf Held} {i : Instruction} {rest : List Instruction}
    (found : Finds hash settings.root.name honest record met k0 m k)
      (head : m.program = i :: rest) :
    ∃ c, i = .before c := by
  obtain ⟨_, _, _, _, _, _, opened⟩ := found
  rw [opened.program] at head
  cases head

/-- Its first response. -/
theorem opening_first {parent : Nat} (solid : Solid settings.root.name parent k) (held : k.held =
    [])
    (free : k.locked = none) (component : FvapiSpec.StoreNative.Component settings.root.name)
    (full : ceilings (toLimits limits) = toLimits limits)
    (trust : honest → k.honest = true ∧
      Shape (Convert.hash hash) record settings.root.name met k.disk)
    (ran : driven hash settings (born settings limits wall)
      (Fvapi.Store.Session.framed "open" []) = .ok response) :
    Opening hash settings limits wall honest record met k [] k response := by
  rw [driven_opens] at ran
  obtain ⟨out, flow, is⟩ := resume_flow rfl ran
  subst is
  exact opening_hears (over_refl _) (begins (open_fair _ _) (fun _ inside => by cases inside)
    (fun _ is => by cases is) solid.alive
      (opens_keeps solid held free component full trust (.inl trivial)) (by rw [open_op]; rfl) flow)

/-- Each later one. -/
theorem opening_next {state stopped : Native.State} {m : MachineOf Held} {w : Native.Waiting}
    {reply : Files.Reply} (alive : CrashClose.Alive k)
    (paused : Paused hash settings.root Still Ground
      (Finds hash settings.root.name honest record met k0) none (born settings limits wall)
        (openPending settings limits wall) heard k state m)
    (run : @Native.waiting (Held.world hash) state = .ok (some (stopped, w)))
    (inside : kernel ∈ after k (callOf w.request) (replyOf reply))
    (ran : @Native.answered (Held.world hash) (Engine.host settings)
      Engine.fixtures stopped w reply =
        .ok response) :
    Opening hash settings limits wall honest record met k0
      ((callOf w.request, replyOf reply) :: heard) kernel response := by
  obtain ⟨over, _, _, hears, rfl⟩ := paused.hears (by
      show textAt (.obj _) "op" ≠ _ ∧ ¬ (textAt (.obj _) "op" = _ ∧ _)
      constructor
      · decide
      · exact fun is => absurd is.1 (by decide)) alive opens_shape
          (by rw [open_op]; rfl) run inside ran
  exact opening_hears over hears

end Opens

section Closes

variable {state : Native.State} {m0 : MachineOf Held} {config : DevConfig.Config}

/-- The store as a close goes about it: no reader, nothing that waits. -/
def quiet (state : Native.State) : Native.State := { state with reads := {}, queue := {} }

def closePending (state : Native.State) : Deferred :=
  ⟨saveState { quiet state with opened := false }, DevRender.ok "close" (.object []),
    .obj [("blobs", .arr []), ("op", .str "close")], [], [], none, false⟩

def closeMachine (config : DevConfig.Config) (m0 : MachineOf Held) : MachineOf Held :=
  { Fvapi.Store.ModelWriter.closing m0 with
    ids := config.ids
    cursors := config.cursors
    instances := config.instances }

theorem driven_closes (transfer : state.transfer = none) (pending : state.pending = none)
    (configured : state.config = some config) (opened : state.opened = true)
    (model : state.model = some m0) (idle : state.queue.waiting = []) :
    driven hash settings state (Fvapi.Store.Session.framed "close" []) =
      @ModelOps.resume Held (Held.world hash) (Engine.host settings) (quiet state)
        (closePending state) (closeMachine config m0) := by
  letI := Held.world hash
  letI := Engine.host settings
  rw [driven_close transfer pending configured]
  have checks : Fvapi.Store.DevRuntime.checked (Fvapi.Store.DevRuntime.operationSchema "close" [])
      (.obj [("blobs", .arr []), ("op", .str "close")]) = .ok true := rfl
  have queue : Fvapi.Store.DevRuntime.closeQueue (state.queue.waiting.length + 1) state =
      .ok (state, none) := by
    unfold Fvapi.Store.DevRuntime.closeQueue
    rw [idle]
    rfl
  unfold Fvapi.Store.DevRuntime.closeStore
  have still : (¬ state.opened = true) = False := by simp [opened]
  simp only [checks, still, queue, bind, Except.bind, not_true_eq_false, ↓reduceIte]
  split
  · next none' => cases none'.symm.trans model
  next machine is =>
  cases is.symm.trans model
  show ModelOps.drive (quiet state) (Fvapi.Store.DevRuntime.success
    { quiet state with opened := false, queue := {}, pending := none } "close" (.object []))
      (Fvapi.Store.ModelWriter.closing m0) _ = _
  unfold ModelOps.drive
  have plain : ¬ textAt (.obj [("blobs", .arr []), ("op", .str "close")]) "op" ∈
      ["init", "open", "recover"] := by decide
  have own : (Fvapi.Store.DevRuntime.success { quiet state with
      opened := false
      queue := {}
      pending := none } "close" (.object [])).state.config = some config := configured
  simp only [own, plain, ↓reduceIte]
  rfl

/-- What the store's closing comes to. -/
inductive Leaving (hash : Hash) (settings : Engine.Settings) (state : Native.State) (k0 : Kernel)
    (heard : List (FvapiSpec.StoreNative.Call × Reply)) (k : Kernel) (response : Native.Response) :
    Prop
  | waits {m : MachineOf Held} : response.state.pending.isSome = true →
      Paused hash settings.root Closing (fun _ => True) (Closed (fun _ => True) k0) none
        (quiet state) (closePending state) heard k response.state m →
      Leaving hash settings state k0 heard k response
  | left : (∀ call ∈ heard, fatal call.1 call.2 = false) → response.state.pending = none →
      response.reply.error? = none → k.held = [] → k.locked = none →
      Leaving hash settings state k0 heard k response
  | shut : Shut heard response k → Leaving hash settings state k0 heard k response

theorem close_op : textAt (closePending state).header "op" = "close" := by
  show textAt (Value.object _) "op" = _
  unfold textAt
  rw [FvapiProof.Store.StartupProject.member_object]
  rfl

theorem close_same {root : Files.RootPath} (steady : Steady root m0) (own : Spent config) :
    closeMachine config m0 = Fvapi.Store.ModelWriter.closing m0 := by
  unfold closeMachine
  rw [show config.ids = m0.ids from own.ids.trans steady.ids.symm,
    show config.cursors = m0.cursors from own.cursors.trans steady.cursors.symm,
    show config.instances = m0.instances from own.instances.trans steady.instances.symm]
  rfl

theorem close_fair {root : Files.RootPath} (steady : Steady root m0) :
    Fair root [] (Fvapi.Store.ModelWriter.closing m0) where
  steady := ⟨steady.root, steady.unseen, rfl, steady.ids, steady.cursors, steady.temporaries,
    steady.instances, steady.untaped⟩
  first := rfl
  whole := rfl
  shapely := ⟨shaped_closing _, fun is => by cases is⟩

/-- Where it goes on from. -/
theorem leaving_hears {stopped : Native.State} {m : MachineOf Held} {out : ModelOps.SegmentOf Held}
    (over : Over (quiet state) stopped)
    (hears : Hears hash settings.root Closing (fun _ => True)
      (Closed (fun _ => True) k0) none heard m
      k stopped (closePending state) out) :
    Leaving hash settings state k0 heard k (tells stopped out) := by
  cases hears with
  | waits head stage is =>
    subst is
    exact .waits rfl ⟨over.waits (stage.idle head) rfl, ⟨_, _, _, _, _, head⟩, stage⟩
  | @reached m1 inner fair calm batch closed flow =>
    have took := acquired_other (pending := closePending state) (m := m1)
      (by show ¬ textAt (.obj _) "op" ∈ _; decide)
    have is := ends_flow fair.steady closed.program took rfl flow
    subst is
    refine .left calm rfl ?_ (table_shut closed.at'.table).1 (table_shut closed.at'.table).2
    show member (Value.object _) "error" = none
    rw [FvapiProof.Store.StartupProject.member_object]
    rfl
  | failed failed =>
    exact .shut (failed_shut failed (by rw [close_op]; decide))

theorem leaving_shape {m : MachineOf Held} {i : Instruction} {rest : List Instruction}
    (closed : Closed (fun _ => True) k0 m k) (head : m.program = i :: rest) :
    ∃ c, i = .before c := by
  rw [closed.program] at head
  cases head

/-- Its first response, from a store at rest. -/
theorem leaving_first {I : Disk → Prop} {t : List Open} (transfer : state.transfer = none)
    (pending : state.pending = none) (configured : state.config = some config)
    (own : Spent config) (opened : state.opened = true) (model : state.model = some m0)
    (idle : state.queue.waiting = []) (steady : Steady settings.root m0) (at' : At I m0 k t)
    (alive : CrashClose.Alive k)
    (ran : driven hash settings state (Fvapi.Store.Session.framed "close" []) = .ok response) :
    Leaving hash settings state k [] k response := by
  rw [driven_closes transfer pending configured opened model idle, close_same steady own] at ran
  obtain ⟨out, flow, is⟩ := resume_flow rfl ran
  subst is
  exact leaving_hears (over_refl _) (begins (close_fair steady) (fun _ inside => by cases inside)
    (fun _ is => by cases is) alive
      (closing_keeps ⟨at'.whole, trivial, at'.table⟩ alive) (by rw [close_op]; rfl) flow)

/-- Each later one. -/
theorem leaving_next {now stopped : Native.State} {m : MachineOf Held} {w : Native.Waiting}
    {reply : Files.Reply} (alive : CrashClose.Alive k)
    (paused : Paused hash settings.root Closing (fun _ => True) (Closed (fun _ => True) k0) none
      (quiet state) (closePending state) heard k now m)
    (run : @Native.waiting (Held.world hash) now = .ok (some (stopped, w)))
    (inside : kernel ∈ after k (callOf w.request) (replyOf reply))
    (ran : @Native.answered (Held.world hash) (Engine.host settings)
      Engine.fixtures stopped w reply =
        .ok response) :
    Leaving hash settings state k0 ((callOf w.request, replyOf reply) :: heard) kernel response :=
      by
  obtain ⟨over, _, _, hears, rfl⟩ := paused.hears (by
      refine ⟨?_, fun is => absurd (close_op.symm.trans is.2) (by decide)⟩
      show textAt (.obj _) "op" ≠ _
      decide) alive leaving_shape (by rw [close_op]; rfl) run inside ran
  exact leaving_hears over hears

end Closes

section Creates

variable {wall : Nat} {store founder : String} {honest : Prop} {sealed : SealedRoot}

/-- The state that an init is to leave. -/
def raised (settings : Engine.Settings) (wall : Nat) (founder : String) (sealed : SealedRoot) :
    Native.State :=
  { born settings settings.limits wall with
    root := some sealed
    staged := sealed.data
    founder
    opened := true }

def initFrame (store founder : String) : DevProtocol.Frame :=
  Fvapi.Store.Session.framed "init" [("store_id", .str store), ("founder", .str founder)]

def initPending (settings : Engine.Settings) (wall : Nat) (store founder : String)
    (sealed : SealedRoot) : Deferred :=
  ⟨saveState (raised settings wall founder sealed),
    DevRender.ok "init" (DevRender.summary sealed.state), (initFrame store founder).header, [], [],
      none, false⟩

def initMachine (settings : Engine.Settings) (sealed : SealedRoot) : MachineOf Held :=
  let machine := Fvapi.Store.ModelWriter.initialization (blank settings.root) settings.filesystem
    sealed
  { machine with program := .getInstance :: machine.program }

theorem init_field (name value : String) (is : (name, value) ∈ [("store_id", store),
    ("founder", founder)]) : textAt (initFrame store founder).header name = value := by
  unfold textAt initFrame Fvapi.Store.Session.framed
  dsimp only
  rw [FvapiProof.Store.StartupProject.member_object]
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at is
  rcases is with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

theorem error_isSome (operation : String) (error : RuntimeError) :
    (member (DevRender.error operation error) "error").isSome = true :=
  (congrArg Option.isSome (CrashRest.error_told operation error)).trans rfl

/-- An init's first root is sealed before its first call; what is wrong with the request is told
without one. -/
theorem driven_creates
    (ran : driven hash settings (born settings settings.limits wall) (initFrame store founder) =
      .ok response) :
    (response.state.pending = none ∧ response.reply.error?.isSome = true) ∨
      ∃ sealed, FvapiSpec.Store.Hex 32 store ∧
        FvapiSpec.Store.ScalarDenotes .token (.str founder) ∧
        sealGenesisLive founder hash store wall = .ok sealed ∧
        @ModelOps.resume Held (Held.world hash) (Engine.host settings)
          (born settings settings.limits wall) (initPending settings wall store founder sealed)
            (initMachine settings sealed) = .ok response := by
  letI := Held.world hash
  letI := Engine.host settings
  unfold initFrame at ran
  rw [driven_init rfl rfl rfl] at ran
  obtain ⟨_, _, ran⟩ := CrashRest.bound_ok ran
  have storeIs := init_field (store := store) (founder := founder) "store_id" store (by simp)
  have founderIs := init_field (store := store) (founder := founder) "founder" founder (by simp)
  unfold initFrame at storeIs founderIs
  unfold Fvapi.Store.DevRuntime.initStore at ran
  obtain ⟨well, checks, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
  split at ran
  · cases ran
    exact .inl ⟨rfl, error_isSome _ _⟩
  next good =>
  obtain rfl : well = true := by simpa using good
  obtain ⟨storeValid, founderValid⟩ := FvapiProof.Store.G4Driver.init_valid checks
  rw [storeIs] at storeValid
  rw [founderIs] at founderValid
  split at ran
  · cases ran
    exact .inl ⟨rfl, error_isSome _ _⟩
  dsimp only at ran
  rw [pure_bind, founderIs, storeIs] at ran
  split at ran
  · cases ran
    exact .inl ⟨rfl, error_isSome _ _⟩
  next sealed is =>
  refine .inr ⟨sealed, storeValid, founderValid, is, ?_⟩
  rw [← ran]
  have op : textAt (Fvapi.Store.Session.framed "init"
      [("store_id", .str store), ("founder", .str founder)]).header "op" ∈
        ["init", "open", "recover"] := by rw [framed_op]; decide
  symm
  rw [pure_bind]
  unfold ModelOps.drive
  simp only [op, ↓reduceIte]
  rfl

/-- Where an init ends: the store stands, its directories are open. -/
structure Stood (honest : Prop) (name : String) (found : FvapiSpec.Store.Image)
    (sealed : SealedRoot)
    (barriers : Bool) (m : MachineOf Held) (k : Kernel) (s : Site) (inode : Nat) (t : List Open)
    (root : Open) (top : Space → Open) : Prop where
  program : m.program = []
  opened : m.openedRoot = none
  medium : k.honest = barriers
  sound : s.Sound
  called : s.name = name
  found : s.found = found
  desk : Desk t s root top
  at' : At (fun p => Ground p ∧
    Stands honest s [⟨inode, sealed.current.data.toList, closureOf sealed⟩] p) m k t

theorem Stood.before {honest : Prop} {name : String} {found : FvapiSpec.Store.Image}
    {sealed : SealedRoot} {barriers : Bool} {m : MachineOf Held} {k : Kernel} {i : Instruction}
    {rest : List Instruction} (stood : ∃ s inode t root top,
      Stood honest name found sealed barriers m k s inode t root top)
    (head : m.program = i :: rest) : ∃ c, i = .before c := by
  obtain ⟨_, _, _, _, _, stood⟩ := stood
  rw [stood.program] at head
  cases head

/-- Up to there from CURRENT's name on. -/
abbrev Rises (hash : Hash) (sick honest : Prop) (name : String) (found : FvapiSpec.Store.Image)
    (sealed : SealedRoot) (barriers : Bool) (m : MachineOf Held) (k : Kernel) : Prop :=
  Keeps hash sick (Mine found)
    (Good fun p => Ground p ∧ Founding honest name sealed.current (closureOf sealed) p)
      (fun m k => ∃ s inode t root top,
        Stood honest name found sealed barriers m k s inode t root top) m k

/-- No store yet. -/
abbrev Bare (name : String) (p : Disk) : Prop := Ground p ∧ Unborn name p

/-- An init's run up to the call that gives CURRENT its name. -/
theorem creates_keeps {sick : Prop} {parent : Nat} (solid : Solid settings.root.name parent k)
    (held : k.held = []) (free : k.locked = none)
    (component : FvapiSpec.StoreNative.Component settings.root.name)
    (is : honest → k.honest = true)
    (named : k.disk.live.binding k.disk.parent settings.root.name = none)
    (installed' : FvapiProof.Store.WriterInstalled.Installed hash sealed)
    (made : sealGenesisLive founder hash store wall = .ok sealed) :
    Keeps hash sick (Mine k.disk.live) (Good (Bare settings.root.name))
      (Nears (hash := hash) (sick := sick) (ask := Mine k.disk.live)
        (Good (Bare settings.root.name))
        (Rises hash sick honest settings.root.name k.disk.live sealed k.honest))
      (initMachine settings sealed) k := by
  have at0 : At (Bare settings.root.name) (initMachine settings sealed) k [] :=
    ⟨solid.whole, ⟨solid.ground, solid.rooted.unborn named⟩, table_empty rfl rfl rfl held free⟩
  obtain ⟨record, generation, keyNamed⟩ := generation_stored installed'.live
  refine CrashDemand.instance_keeps at0 ⟨rfl, rfl, rfl⟩ (.inr rfl) rfl ?_
  intro m1 id _ core1 free1 active1 program1 at1
  have root1 : m1.persistence.root = settings.root :=
    core_of core1 (fun m => m.persistence.root) fun _ => rfl
  have brings := genesis_brings made
  refine (init_keeps (m := blank settings.root) (mode := settings.filesystem) (honest := honest)
    (component_iff.mp component) (closure_named installed'.live) (by rw [root1]) at1 free1 active1.2
      (fun _ known => known) is generation (brought_named installed'.live brings)
        keyNamed (genesis_covers installed'.live made generation)
          (.inr ⟨named, core_of core1 (fun m => m.persistence.taped) fun _ => rfl,
            brought_once installed'.live brings, fun item inside => by
              simpa using (List.mem_filter.mp (mem_cacheFor inside).1).2⟩) program1).then ?_
  intro m' k' near
  refine .reach ⟨near.here, near.head, near.calm, fun m2 k2 turn => ?_⟩
  obtain ⟨same, renames⟩ := near.next m2 k2 turn
  refine ⟨same, renames.here, renames.head, renames.going, renames.asks, renames.served,
    fun m3 k3 turn => ?_⟩
  refine (renames.next m3 k3 turn).then ?_
  rintro m4 k4 ⟨s, inode, t, root, top, sound, called, found, desk, ended⟩
  exact .reach ⟨s, inode, t, root, top, ended.program,
    core_of ended.core MachineOf.openedRoot (fun _ => rfl) |>.trans
      (core_of core1 MachineOf.openedRoot fun _ => rfl), ended.honest, sound, called, found, desk,
        ended.at'⟩

/-- What an init that finds its name taken may ask for. -/
abbrev Shies (found : FvapiSpec.Store.Image) (name : String) (k : Kernel)
    (call : FvapiSpec.StoreNative.Call) : Prop := Mine found k call ∧ Barred name k call

instance {found : FvapiSpec.Store.Image} {name : String} : Quiet (Shies found name) :=
  ⟨fun quiet => ⟨Quiet.quiet quiet, .inl quiet⟩⟩

/-- An init's run where something has the store's name: it ends there. -/
theorem barred_keeps {parent : Nat} (solid : Solid settings.root.name parent k)
    (held : k.held = []) (free : k.locked = none)
    (component : FvapiSpec.StoreNative.Component settings.root.name)
    (taken : (k.disk.live.binding k.disk.parent settings.root.name).isSome = true)
    (installed' : FvapiProof.Store.WriterInstalled.Installed hash sealed) :
    Keeps hash True (Shies k.disk.live settings.root.name) (Good Ground) (fun _ _ => False)
      (initMachine settings sealed) k := by
  have at0 : At Ground (initMachine settings sealed) k [] :=
    ⟨solid.whole, solid.ground, table_empty rfl rfl rfl held free⟩
  obtain ⟨record, generation, _⟩ := generation_stored installed'.live
  refine CrashDemand.instance_keeps at0 ⟨rfl, rfl, rfl⟩ (.inl trivial) rfl ?_
  intro m1 id _ core1 free1 _ program1 at1
  have root1 : m1.persistence.root = settings.root :=
    core_of core1 (fun m => m.persistence.root) fun _ => rfl
  exact init_refused (m := blank settings.root) (mode := settings.filesystem) trivial kept_ground
    (fun beside => ⟨trivial, .inr ⟨_, rfl, beside⟩⟩) (component_iff.mp component)
      (by rw [root1]) at1
      free1 solid.ground.tree.live taken generation program1

/-- What an init comes to. -/
inductive Creating (hash : Hash) (settings : Engine.Settings) (wall : Nat) (store founder : String)
    (honest : Prop) (found : FvapiSpec.Store.Image) (bare : Prop) (barriers : Bool)
    (sealed : SealedRoot) (heard : List (FvapiSpec.StoreNative.Call × Reply)) (k : Kernel)
    (response : Native.Response) : Prop
  /-- CURRENT has no name yet; `bare` = the store's own was free. -/
  | makes {m : MachineOf Held} : bare → response.state.pending.isSome = true →
      (heard.any fun call => FvapiSpec.StoreNative.selects call.1) = false →
      Paused hash settings.root (Mine found) (Bare settings.root.name)
        (Nears (hash := hash) (sick := True) (ask := Mine found) (Good (Bare settings.root.name))
          (Rises hash True honest settings.root.name found sealed barriers)) none
        (born settings settings.limits wall)
          (initPending settings wall store founder sealed) heard k
          response.state m →
      Creating hash settings wall store founder honest found bare barriers sealed heard k response
  /-- The next call gives it. -/
  | asks {m : MachineOf Held} : bare → response.state.pending.isSome = true →
      (heard.any fun call => FvapiSpec.StoreNative.selects call.1) = false →
      Asked hash settings.root (Mine found) (Bare settings.root.name)
        (Rises hash True honest settings.root.name found sealed barriers) none
        (born settings settings.limits wall)
          (initPending settings wall store founder sealed) heard k
          response.state m →
      Creating hash settings wall store founder honest found bare barriers sealed heard k response
  /-- It has been asked for. -/
  | rises {m : MachineOf Held} : bare → response.state.pending.isSome = true →
      (heard.any fun call => FvapiSpec.StoreNative.selects call.1) = true →
      Paused hash settings.root (Mine found) (fun p => Ground p ∧
        Founding honest settings.root.name sealed.current (closureOf sealed) p)
        (fun m k => ∃ s inode t root top,
          Stood honest settings.root.name found sealed barriers m k s inode t root top) none
        (born settings settings.limits wall)
          (initPending settings wall store founder sealed) heard k
          response.state m →
      Creating hash settings wall store founder honest found bare barriers sealed heard k response
  /-- Its store's name is taken. -/
  | barred {m : MachineOf Held} : ¬ bare → response.state.pending.isSome = true →
      (heard.any fun call => FvapiSpec.StoreNative.selects call.1) = false →
      Paused hash settings.root (Shies found settings.root.name) Ground (fun _ _ => False) none
        (born settings settings.limits wall)
          (initPending settings wall store founder sealed) heard k
          response.state m →
      Creating hash settings wall store founder honest found bare barriers sealed heard k response
  | ready {m : MachineOf Held} {s : Site} {inode : Nat} {t : List Open} {root : Open}
      {top : Space → Open} {n : Nat} {r : Option SealedRoot} : bare →
      (∀ call ∈ heard, fatal call.1 call.2 = false) → Steady settings.root m →
      (heard.any fun call => FvapiSpec.StoreNative.selects call.1) = true →
      Stood honest settings.root.name found sealed barriers m k s inode t root top →
      response = ⟨{ raised settings wall founder sealed with
        instanceId := m.instanceId.getD ""
        model := some m
        transferNext := n
        replaced := r }, .value (DevRender.ok "init" (DevRender.summary sealed.state)) []⟩ →
      Creating hash settings wall store founder honest found bare barriers sealed heard k response
  | shut : Shut heard response k →
      Creating hash settings wall store founder honest found bare barriers sealed heard k response

section Phases

variable {found : FvapiSpec.Store.Image} {bare : Prop} {barriers : Bool} {state : Native.State}
  {m : MachineOf Held} {out : ModelOps.SegmentOf Held}

theorem init_op : textAt (initPending settings wall store founder sealed).header "op" = "init" := by
  show textAt (Value.object _) "op" = _
  unfold textAt
  rw [FvapiProof.Store.StartupProject.member_object]
  rfl

theorem init_request :
    textAt (initPending settings wall store founder sealed).request "op" = "init" :=
  framed_op "init" _ []

theorem makes_hears (named : bare) (over : Over (born settings settings.limits wall) state)
    (none' : (heard.any fun call => FvapiSpec.StoreNative.selects call.1) = false)
    (hears : Hears hash settings.root (Mine found) (Bare settings.root.name)
      (Nears (hash := hash) (sick := True) (ask := Mine found) (Good (Bare settings.root.name))
        (Rises hash True honest settings.root.name found sealed barriers)) none heard m k state
          (initPending settings wall store founder sealed) out) :
    Creating hash settings wall store founder honest found bare barriers sealed heard k
      (tells state out) := by
  cases hears with
  | waits head stage is =>
    subst is
    exact .makes named rfl none' ⟨over.waits (stage.idle head) rfl, ⟨_, _, _, _, _, head⟩, stage⟩
  | reached inner fair calm batch near flow =>
    obtain ⟨m2, is, asked⟩ := near_asked over rfl fair calm batch near flow
    exact .asks named (by rw [is]; rfl) none' asked
  | failed failed => exact .shut (failed_shut failed (by rw [init_op]; decide))

theorem rises_hears (named : bare) (over : Over (born settings settings.limits wall) state)
    (some' : (heard.any fun call => FvapiSpec.StoreNative.selects call.1) = true)
    (hears : Hears hash settings.root (Mine found) (fun p => Ground p ∧
      Founding honest settings.root.name sealed.current (closureOf sealed) p)
      (fun m k => ∃ s inode t root top,
        Stood honest settings.root.name found sealed barriers m k s inode t root top) none heard m k
          state (initPending settings wall store founder sealed) out) :
    Creating hash settings wall store founder honest found bare barriers sealed heard k
      (tells state out) := by
  cases hears with
  | waits head stage is =>
    subst is
    exact .rises named rfl some' ⟨over.waits (stage.idle head) rfl, ⟨_, _, _, _, _, head⟩, stage⟩
  | @reached m1 inner fair calm batch stood flow =>
    obtain ⟨s, inode, t, root, top, stood⟩ := stood
    have took := acquired_made (pending := initPending settings wall store founder sealed) (m := m1)
      (by rw [init_request]; decide) stood.opened
    have is := ends_flow fair.steady stood.program took rfl flow
    subst is
    refine .ready (n := state.transferNext) (r := if m1.installed then none else state.replaced)
      named calm fair.steady some' stood ?_
    show (⟨{ restoreState { (initPending settings wall store founder sealed).target with
        config := Fvapi.Store.DevRuntime.ModelOps.spentConfig
          (initPending settings wall store founder sealed).target m1 } (some m1) with
            instanceId := m1.instanceId.getD ""
            transferNext := state.transferNext
            replaced := if m1.installed then none else state.replaced }, _⟩ : Native.Response) = _
    rw [spent_same fair.steady (spent settings settings.limits wall) rfl]
    rfl
  | failed failed => exact .shut (failed_shut failed (by rw [init_op]; decide))

theorem barred_hears (taken : ¬ bare) (over : Over (born settings settings.limits wall) state)
    (none' : (heard.any fun call => FvapiSpec.StoreNative.selects call.1) = false)
    (hears : Hears hash settings.root (Shies found settings.root.name) Ground
      (fun _ _ => False) none
      heard m k state (initPending settings wall store founder sealed) out) :
    Creating hash settings wall store founder honest found bare barriers sealed heard k
      (tells state out) := by
  cases hears with
  | waits head stage is =>
    subst is
    exact .barred taken rfl none' ⟨over.waits (stage.idle head) rfl, ⟨_, _, _, _, _, head⟩, stage⟩
  | reached _ _ _ _ is _ => exact is.elim
  | failed failed => exact .shut (failed_shut failed (by rw [init_op]; decide))

theorem init_fair (installed' : FvapiProof.Store.WriterInstalled.Installed hash sealed) :
    Fair settings.root [] (initMachine settings sealed) := by
  obtain ⟨record, generation, _⟩ := generation_stored installed'.live
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl,
    ⟨shaped_initialization _ generation, fun is => by cases is⟩⟩

/-- Its first response. -/
theorem creating_first {parent : Nat} (solid : Solid settings.root.name parent k)
    (held : k.held = []) (free : k.locked = none)
    (component : FvapiSpec.StoreNative.Component settings.root.name)
    (is : honest → k.honest = true)
    (ran : driven hash settings (born settings settings.limits wall) (initFrame store founder) =
      .ok response) :
    Shut [] response k ∨ ∃ sealed, FvapiSpec.Store.Hex 32 store ∧
      FvapiSpec.Store.ScalarDenotes .token (.str founder) ∧
      sealGenesisLive founder hash store wall = .ok sealed ∧
      Creating hash settings wall store founder honest k.disk.live
        (k.disk.live.binding k.disk.parent settings.root.name = none) k.honest sealed [] k
          response := by
  rcases driven_creates ran with ⟨over, error⟩ | ⟨sealed, storeValid, founderValid, made, ran⟩
  · exact .inl ⟨over, error, excused_nil, held, free⟩
  have installed' := FvapiProof.Store.WriterInstalled.genesis_installed made storeValid founderValid
  refine .inr ⟨sealed, storeValid, founderValid, made, ?_⟩
  obtain ⟨out, flow, is'⟩ := resume_flow rfl ran
  subst is'
  have fair := init_fair (settings := settings) installed'
  cases named : k.disk.live.binding k.disk.parent settings.root.name with
  | none =>
    exact makes_hears rfl (over_refl _) rfl (begins fair (fun _ inside => by cases inside)
      (fun _ is => by cases is) solid.alive
        (creates_keeps solid held free component is named installed' made)
          (by rw [init_op]; rfl) flow)
  | some inode =>
    exact barred_hears (fun is => by cases is) (over_refl _) rfl
      (begins fair (fun _ inside => by cases inside)
      (fun _ is => by cases is) solid.alive
        (barred_keeps solid held free component (by rw [named]; rfl) installed')
          (by rw [init_op]; rfl) flow)

theorem init_alone : Alone (initPending settings wall store founder sealed) := by
  unfold Alone
  rw [init_request]
  exact ⟨by decide, fun is => absurd is.1 (by decide)⟩

/-- Each later one. -/
theorem creating_next {before : Native.Response} {stopped : Native.State} {w : Native.Waiting}
    {reply : Files.Reply} (alive : Alive k)
    (creating : Creating hash settings wall store founder honest found bare barriers sealed heard k
      before) (pending : before.state.pending.isSome = true)
    (run : @Native.waiting (Held.world hash) before.state = .ok (some (stopped, w)))
    (inside : kernel ∈ after k (callOf w.request) (replyOf reply))
    (ran : @Native.answered (Held.world hash) (Engine.host settings)
      Engine.fixtures stopped w reply =
        .ok response) :
    Creating hash settings wall store founder honest found bare barriers sealed
      ((callOf w.request, replyOf reply) :: heard) kernel response := by
  have op : ["init", "open", "recover", "close"].contains
      (textAt (initPending settings wall store founder sealed).header "op") =
        (none : Option Nat).isNone := by rw [init_op]; rfl
  cases creating with
  | makes named _ none' paused =>
    obtain ⟨over, _, _, hears, rfl⟩ := paused.hears init_alone alive Nears.before op run inside ran
    refine makes_hears named over ?_ hears
    rw [List.any_cons, none', (paused.fine Nears.before run).1.calm]
    rfl
  | asks named _ _ asked =>
    obtain ⟨over, _, _, hears, rfl⟩ := asked.hears init_alone alive (fun is => by cases is)
      Stood.before op run inside ran
    refine rises_hears named over ?_ hears
    rw [List.any_cons, (asked.fine run).1]
    rfl
  | rises named _ some' paused =>
    obtain ⟨over, _, _, hears, rfl⟩ := paused.hears init_alone alive Stood.before op run inside ran
    refine rises_hears named over ?_ hears
    rw [List.any_cons, some', Bool.or_true]
  | barred taken _ none' paused =>
    obtain ⟨over, _, _, hears, rfl⟩ := paused.hears init_alone alive (fun is => is.elim) op run
      inside ran
    refine barred_hears taken over ?_ hears
    rw [List.any_cons, none', (paused.fine (fun is => is.elim) run).1.calm]
    rfl
  | ready _ _ _ _ _ is => rw [is] at pending; cases pending
  | shut shut => rw [shut.over] at pending; cases pending

end Phases

end Creates

end FvapiProof.Store.CrashDoors
