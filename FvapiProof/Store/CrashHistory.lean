import FvapiProof.Store.CrashNotes
import FvapiProof.Store.CrashSettle

/-! U4B, B5: every history of a store (contract `docs/contracts/U4B-native.md` § 4, O3–O6, O8): one
invariant, `Holds`, that every step keeps. Beside the process: the disk is whole + of a shape that
the record allows, every store taken in hand was found as told, every run that is over ended as
told. Of the process: at rest it has a standing store in hand; in a run it is in one of the phases
that the modules of this family follow. -/
namespace FvapiProof.Store.CrashHistory

open Fvapi.Json Fvapi.Store Fvapi.Store.DevRuntime
open Fvapi.Store.Session (SessionOf)
open Fvapi.Store.ModelIO (MachineOf Instruction)
open FvapiSpec.Store (Acknowledgments AllowedRecoveredState GenesisState)
open FvapiSpec.StoreNative (Kernel Reply adoptedAt begun durable acknowledged after changes selects
  fatal Opens)
open FvapiSpec.StoreModel (toLimits toState)
open FvapiSpec.Store.Formats
open FvapiSpec.StoreHistory (Operation Run Met Process Adoption Ended told)
open FvapiProof.Store.WriterInstalled (Installed ceilings)
open FvapiProof.Store.CrashClosure (closureOf)
open FvapiProof.Store.CrashStands FvapiProof.Store.CrashStill FvapiProof.Store.CrashUnborn
  FvapiProof.Store.CrashShape FvapiProof.Store.CrashTurn FvapiProof.Store.CrashMoves
  FvapiProof.Store.CrashRecord FvapiProof.Store.CrashWorld FvapiProof.Store.CrashDriver
  FvapiProof.Store.CrashTable FvapiProof.Store.CrashReplace FvapiProof.Store.CrashClose
  FvapiProof.Store.CrashExcuse FvapiProof.Store.CrashEvaluate FvapiProof.Store.CrashRuns
  FvapiProof.Store.CrashSession FvapiProof.Store.CrashOpens FvapiProof.Store.CrashRest
  FvapiProof.Store.CrashDoors FvapiProof.Store.CrashDrains FvapiProof.Store.CrashSettle
  FvapiProof.Store.CrashNotes FvapiProof.Store.SessionResident

/-- What the invariant reads of a world beside its process. -/
structure View where
  first : FvapiSpec.Store.Image
  kernel : Kernel
  record : Acknowledgments
  trusted : Bool

def view (w : FvapiSpec.StoreHistory.World) : View := ⟨w.first, w.kernel, w.record, w.trusted⟩

/-- Something stood under the store's name as the history began. -/
def View.stood (v : View) (name : String) (parent : Nat) : Prop :=
  ∃ store, v.first.binding parent name = some store

section Invariant

variable (hash : Hash) (parent : Nat) (v : View)

/-- What no step takes away. -/
structure Sure (name : String) : Prop where
  solid : Solid name parent v.kernel
  shape : v.trusted = true →
    Shape (Convert.hash hash) v.record name (v.stood name parent) v.kernel.disk
  fresh : v.record.initialized = false →
    v.record.acknowledged = [] ∧ v.record.lastDurableBarrier = none

variable (settings : Engine.Settings) (met : Met) (session : SessionOf Held)

/-- A store in hand, its machine at rest. -/
structure InHand (sealed : SealedRoot) (m : MachineOf Held) (s : Site) (picks : List Choice)
    (t : List Open) : Prop where
  seated : Seated hash settings session sealed
  trim : Trim session sealed
  model : session.state.model = some m
  steady : Steady settings.root m
  sound : s.Sound
  called : s.name = settings.root.name
  found : s.found = met.image
  at' : At (Stands (v.trusted = true) s picks) m v.kernel t
  latch : ∃ o ∈ t, o.latched = true ∧ o.inode = s.lock.id
  known : v.record.initialized = true
  last : v.record.acknowledged.getLast? = some (toState sealed.state)

/-- Between two runs. -/
inductive Resting : Prop
  | clean {sealed : SealedRoot} {m : MachineOf Held} {s : Site} {inode : Nat} {t : List Open}
      {top : Open} {tops : Space → Open} : session.state.poisoned = false →
      InHand hash v settings met session sealed m s
        [⟨inode, sealed.current.data.toList, closureOf sealed⟩] t →
      Desk t s top tops → (v.trusted = true → v.kernel.honest = true) →
      v.record.inFlight = none → (v.trusted = true → Follows v.record (toState sealed.state)) →
      Resting
  /-- A run has failed. -/
  | closed {sealed : SealedRoot} {m : MachineOf Held} {s : Site} {picks : List Choice}
      {t : List Open} : session.state.poisoned = true →
      InHand hash v settings met session sealed m s picks t → Resting

/-- A drain under way: the hand it started from, the record it met. -/
structure Drains (h : Hand) (taken : List PendingTicket) (goal : Option SealedRoot)
    (before : Acknowledgments) (heard : List (FvapiSpec.StoreNative.Call × Reply))
    (response : Native.Response) : Prop where
  state : h.state = session.state
  honest : h.honest = (v.trusted = true)
  called : h.site.name = settings.root.name
  found : h.site.found = met.image
  ready : Ready hash settings h
  seated : Seated hash settings session h.root
  trim : Trim session h.root
  alive : Alive h.kernel
  some' : taken ≠ []
  within : taken <+: h.selection
  known : before.initialized = true
  last : before.acknowledged.getLast? = some (toState h.root.state)
  idle : before.inFlight = none
  follows : v.trusted = true → Follows before (toState h.root.state)
  noted : Noted before (goal.map fun root => toState root.state)
    (heard.any fun call => selects call.1) v.record
  draining : Draining hash settings h taken goal heard v.kernel response

theorem Drains.front {hash : Hash} {v : View} {settings : Engine.Settings} {met : Met}
    {session : SessionOf Held} {h : Hand} {taken : List PendingTicket} {goal : Option SealedRoot}
    {before : Acknowledgments} {heard : List (FvapiSpec.StoreNative.Call × Reply)}
    {response : Native.Response}
    (drains : Drains hash v settings met session h taken goal before heard response) :
    taken <+: h.state.queue.waiting := drains.within.trans (selection_front h)

/-- What an operation has come to. -/
inductive Phase : Operation → List (FvapiSpec.StoreNative.Call × Reply) → Native.Response → Prop
  | opens {wall : Nat} {k0 : Kernel} {heard : List (FvapiSpec.StoreNative.Call × Reply)}
      {response : Native.Response} : wall ≤ FvapiSpec.Store.maxNumber → session.carried = [] →
      k0.disk.parent = parent → k0.disk.live = met.image → met.record = v.record →
      (met.trusted = true → Shape (Convert.hash hash) v.record settings.root.name
        (v.stood settings.root.name parent) k0.disk) →
      (v.trusted = true → met.trusted = true ∧ k0.honest = true) →
      Opening hash settings { settings.limits with
          tailOperations := Fvapi.Store.maxNumber, tailBytes := Fvapi.Store.maxNumber } wall
        (v.trusted = true) v.record (v.stood settings.root.name parent) k0 heard v.kernel
          response →
      Phase (.opens wall) heard response
  | creates {wall : Nat} {store founder : String} {sealed : SealedRoot} {barriers : Bool}
      {heard : List (FvapiSpec.StoreNative.Call × Reply)} {response : Native.Response} :
      wall ≤ FvapiSpec.Store.maxNumber → session.carried = [] → FvapiSpec.Store.Hex 32 store →
      FvapiSpec.Store.ScalarDenotes .token (.str founder) →
      sealGenesisLive founder hash store wall = .ok sealed →
      (v.trusted = true → barriers = true ∧ (met.image.binding parent settings.root.name = none →
        met.record.initialized = false)) →
      (met.record.initialized = false → met.record.acknowledged = [] ∧
        met.record.lastDurableBarrier = none) →
      (¬ met.image.binding parent settings.root.name = none →
        (v.kernel.disk.live.binding v.kernel.disk.parent settings.root.name).isSome = true) →
      Noted met.record (some (toState sealed.state)) (heard.any fun call => selects call.1)
        v.record →
      Creating hash settings wall store founder (v.trusted = true) met.image
        (met.image.binding parent settings.root.name = none) barriers sealed heard v.kernel
          response →
      Phase (.creates wall store founder) heard response
  /-- An init refused before its first call. -/
  | refused {wall : Nat} {store founder : String} {response : Native.Response} :
      Shut [] response v.kernel → Phase (.creates wall store founder) [] response
  | drains {h : Hand} {taken : List PendingTicket} {goal : Option SealedRoot}
      {before : Acknowledgments} {heard : List (FvapiSpec.StoreNative.Call × Reply)}
      {response : Native.Response} :
      Drains hash v settings met session h taken goal before heard response →
      Phase .drains heard response
  | closes {k0 : Kernel} {heard : List (FvapiSpec.StoreNative.Call × Reply)}
      {response : Native.Response} :
      Leaving hash settings session.state k0 heard v.kernel response → Phase .closes heard response

/-- The settings that a process works under. -/
structure Owns (root : Fvapi.Sys.Files.RootPath) : Prop where
  root : settings.root = root
  valid : settings.limits.Valid
  few : settings.limits.batchCommands ≤ 1024

/-- What holds of the process. -/
def Holding (root : Fvapi.Sys.Files.RootPath) : Option Process → Prop
  | none => v.kernel.held = [] ∧ v.kernel.locked = none
  | some p => Owns p.settings root ∧ match p.run with
    | none => Resting hash v p.settings p.met p.session
    | some under => ∃ response : Native.Response, response.state = under.state ∧
        under.state.pending.isSome = true ∧
          Phase hash parent v p.settings p.met p.session under.operation under.heard response

end Invariant

/-- What a process has taken in hand. -/
def Gained (hash : Hash) (name : String) (parent : Nat) (first : FvapiSpec.Store.Image)
    (a : Adoption) : Prop :=
  (∃ store, a.image.binding parent name = some store ∧ ∀ limits : Limits, limits.Valid →
    Opens (Convert.hash hash) (ceilings (toLimits limits)) store a.image (.ok a.state)) ∧
  match a.operation with
  | .creates _ store founder => a.met.image.binding parent name = none ∧
      GenesisState store a.state ∧ a.state.founder = founder
  | _ => a.image = a.met.image ∧ (a.met.trusted = true →
      a.met.record.initialized = true ∨ first.binding parent name = none →
        AllowedRecoveredState a.met.record a.state)

/-- How a run has ended. -/
def Past (run : Ended) : Prop :=
  ((∃ call ∈ run.heard, fatal call.1 call.2 = true) → run.failed = true) ∧
    (run.failed = true → Excused run.heard ∧
      ∀ answer ∈ run.answers, Halts (stopped run.heard) answer.2)

/-- What holds of a world, whatever its process does. -/
structure Base (hash : Hash) (root : Fvapi.Sys.Files.RootPath) (parent : Nat)
    (w : FvapiSpec.StoreHistory.World) : Prop where
  sure : Sure hash parent (view w) root.name
  gained : ∀ a ∈ w.adoptions, Gained hash root.name parent w.first a
  past : ∀ run ∈ w.past, Past run

/-- What holds of every world that a history comes to. -/
structure Holds (hash : Hash) (root : Fvapi.Sys.Files.RootPath) (parent : Nat)
    (w : FvapiSpec.StoreHistory.World) : Prop extends Base hash root parent w where
  hand : Holding hash parent (view w) root w.process

section Goes

variable {hash : Hash} {root : Fvapi.Sys.Files.RootPath} {parent : Nat}
  {w : FvapiSpec.StoreHistory.World} {p : Process} {run : Run} {response : Native.Response}
  {heard : List (FvapiSpec.StoreNative.Call × Reply)} {state : Native.State}
  {sealed : SealedRoot} {session next : SessionOf Held} {answers : List (String × Value)}
  {m : MachineOf Held}

/-! What becomes of the world, case by case. -/

theorem goes_waits (pending : response.state.pending.isSome = true) :
    w.goes p run response =
      { w with process := some { p with run := some { run with state := response.state } } } := by
  unfold FvapiSpec.StoreHistory.World.goes
  exact ite_eq_left pending

/-- The store as an init or an open leaves it, its limits the process's own again. -/
def taken (p : Process) (state : Native.State) (wall : Nat) : SessionOf Held :=
  { p.session with state := { state with
      config := some (Engine.config p.settings p.settings.limits wall) } }

theorem goes_adopts {operation : Operation} {wall : Nat} (is : operation = .opens wall ∨
      ∃ store founder, operation = .creates wall store founder)
    (over : response.state.pending = none)
    (well : response.reply.error?.isSome = false)
    (rooted : response.state.root = some sealed) :
    w.goes p ⟨operation, state, heard⟩ response = { w with
      process := some { p with session := (taken p response.state wall).rest, run := none }
      record := adoptedAt w.record (toState sealed.state)
      adoptions := ⟨operation, p.met, w.kernel.disk.live, toState sealed.state⟩ :: w.adoptions
      past := ⟨operation, heard, false, []⟩ :: w.past } := by
  rcases is with rfl | ⟨store, founder, rfl⟩ <;>
  · unfold FvapiSpec.StoreHistory.World.goes
    simp only [over, well, rooted, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, taken]

theorem goes_fails {operation : Operation} {wall : Nat} (is : operation = .opens wall ∨
      ∃ store founder, operation = .creates wall store founder)
    (over : response.state.pending = none)
    (error : response.reply.error?.isSome = true) :
    w.goes p ⟨operation, state, heard⟩ response =
      { w with process := none, past := ⟨operation, heard, true, []⟩ :: w.past } := by
  rcases is with rfl | ⟨store, founder, rfl⟩ <;>
  · unfold FvapiSpec.StoreHistory.World.goes
    simp only [over, error, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]

theorem goes_drains (over : response.state.pending = none)
    (published : SessionOf.publish { p.session with state := response.state } =
      .ok (next, answers)) :
    w.goes p ⟨.drains, state, heard⟩ response = { w with
      process := some { p with session := next, run := none }
      record := told next answers w.record
      past := ⟨.drains, heard, next.state.poisoned, answers⟩ :: w.past } := by
  unfold FvapiSpec.StoreHistory.World.goes
  simp only [over, published, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]

theorem goes_closes (over : response.state.pending = none) :
    w.goes p ⟨.closes, state, heard⟩ response = { w with
      process := none
      past := ⟨.closes, heard, response.reply.error?.isSome, []⟩ :: w.past } :=
        by
  unfold FvapiSpec.StoreHistory.World.goes
  simp only [over, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]

theorem told_clean {record : Acknowledgments} (clean : session.state.poisoned = false)
    (rooted : session.state.root = some sealed) : told session answers record =
      acknowledged { record with lastDurableBarrier := some (toState sealed.state) } := by
  unfold told
  simp only [clean, rooted, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.map_some]

theorem told_stopped {record : Acknowledgments} (closed : session.state.poisoned = true)
    (rooted : session.state.root = some sealed)
    (errors : ∀ answer ∈ answers, (member answer.2 "error").isSome = true) :
    told session answers record =
      { record with lastDurableBarrier := some (toState sealed.state) } := by
  unfold told
  simp only [closed, rooted, List.all_eq_true.mpr errors, Bool.and_self, ↓reduceIte,
    Option.map_some]

end Goes

section Rest

variable {hash : Hash} {root : Fvapi.Sys.Files.RootPath} {parent : Nat}
  {w : FvapiSpec.StoreHistory.World} {p : Process} {sealed : SealedRoot} {m : MachineOf Held}
  {s : Site} {inode : Nat} {t : List Open} {top : Open} {tops : Space → Open}

/-- The machine as it is put down between two runs. -/
def down (m : MachineOf Held) : MachineOf Held := { m with acquisition := none, openedRoot := none }

theorem down_at {I : Disk → Prop} {k : Kernel} (at' : At I m k t) : At I (down m) k t :=
  ⟨at'.whole, at'.holds, at'.table.keeps rfl rfl rfl rfl at'.table.buffers rfl rfl⟩

theorem down_steady {root : Fvapi.Sys.Files.RootPath} (steady : Steady root m) :
    Steady root (down m) :=
  ⟨steady.root, steady.unseen, steady.going, steady.ids, steady.cursors, steady.temporaries,
    steady.instances, steady.untaped⟩

/-- The root that stays selects what the root selected. -/
theorem resident_closed (inv : Installed hash sealed) :
    closureOf sealed.resident = closureOf sealed :=
  funext fun key => funext fun bytes => propext (resident_closure inv.live key bytes)

/-- A store in hand + told, nothing has failed. -/
theorem rests_clean {v : View} {settings : Engine.Settings} {met : Met} {next : SessionOf Held}
    (seated : Seated hash settings next sealed.resident) (trim : Trim next sealed.resident)
    (installed : Installed hash sealed) (clean : next.state.poisoned = false)
    (model : next.state.model = some (down m)) (steady : Steady settings.root m) (sound : s.Sound)
    (called : s.name = settings.root.name)
    (found : s.found = met.image) (at' : At (Stands (v.trusted = true) s
      [⟨inode, sealed.current.data.toList, closureOf sealed⟩]) m v.kernel t)
    (desk : Desk t s top tops) (medium : v.trusted = true → v.kernel.honest = true)
    (known : v.record.initialized = true)
    (last : v.record.acknowledged.getLast? = some (toState sealed.state))
    (idle : v.record.inFlight = none)
    (follows : v.trusted = true → Follows v.record (toState sealed.state)) :
    Resting hash v settings met next :=
  .clean (sealed := sealed.resident) (inode := inode) clean
    ⟨seated, trim, model, down_steady steady, sound, called, found, by
      rw [resident_closed installed]
      exact down_at at', desk.latch, known, last⟩ desk medium idle follows

/-- An init or an open has the store in hand + has told its state. -/
theorem adopts_holds {operation : Operation} {wall n : Nat} {i : String}
    {c : Option DevConfig.Config} {r : Option SealedRoot}
    {heard : List (FvapiSpec.StoreNative.Call × Reply)}
    (base : Base hash root parent w) (owns : Owns p.settings root)
    (clock : wall ≤ FvapiSpec.Store.maxNumber) (carried : p.session.carried = [])
    (installed : Installed hash sealed) (backed : Backed sealed)
    (steady : Steady p.settings.root m) (sound : s.Sound)
    (called : s.name = p.settings.root.name) (found : s.found = p.met.image)
    (at' : At (Stands (w.trusted = true) s
      [⟨inode, sealed.current.data.toList, closureOf sealed⟩]) m w.kernel t)
    (desk : Desk t s top tops) (medium : w.trusted = true → w.kernel.honest = true)
    (allowed : w.trusted = true → w.record.initialized = true →
      AllowedRecoveredState w.record (toState sealed.state))
    (gained : Gained hash root.name parent w.first
      ⟨operation, p.met, w.kernel.disk.live, toState sealed.state⟩)
    (calm : ∀ call ∈ heard, fatal call.1 call.2 = false) :
    Holds hash root parent { w with
      process := some { p with session := (taken p
        { config := c
          root := some sealed
          staged := sealed.data
          founder := sealed.state.founder
          instanceId := i
          opened := true
          model := some m
          transferNext := n
          replaced := r } wall).rest, run := none }
      record := adoptedAt w.record (toState sealed.state)
      adoptions := ⟨operation, p.met, w.kernel.disk.live, toState sealed.state⟩ :: w.adoptions
      past := ⟨operation, heard, false, []⟩ :: w.past } := by
  generalize whole : taken p _ wall = session
  have seated : Seated hash p.settings session sealed := by
    subst whole
    exact ⟨rfl, installed, backed, rfl, rfl, rfl, rfl,
      ⟨_, rfl, rfl, clock, rfl, rfl, rfl, rfl, rfl⟩, FvapiProof.Store.G4Step.dataGrows_refl _,
      (fun ticket inside => by
        rw [show (taken p _ wall).carried = p.session.carried from rfl, carried] at inside
        cases inside),
      ⟨rfl, by rw [show (taken p _ wall).carried = p.session.carried from rfl, carried]; rfl,
        List.nodup_nil, fun _ inside => by cases inside⟩⟩
  have model : session.state.model = some m := by subst whole; rfl
  have clean : session.state.poisoned = false := by subst whole; rfl
  have follows : w.trusted = true → Follows (adoptedAt w.record (toState sealed.state))
      (toState sealed.state) := fun trusted =>
    adopted_known (fun fresh => (base.sure.fresh fresh).1) (allowed trusted)
  refine ⟨⟨⟨base.sure.solid, fun trusted => ?_, fun fresh => by cases fresh⟩, ?_, ?_⟩, owns, ?_⟩
  · refine .stands sound (called.trans (congrArg _ owns.root)) (fun d inside => ?_) (by
      have stands := at'.holds
      rwa [eq_true (show w.trusted = true from trusted)] at stands)
    rw [List.mem_singleton.mp inside]
    exact fit_installed installed (follows trusted).allowed _
  · intro a inside
    rcases List.mem_cons.mp inside with rfl | inside
    · exact gained
    · exact base.gained a inside
  · intro over inside
    rcases List.mem_cons.mp inside with rfl | inside
    · exact ⟨fun ⟨call, inside, bad⟩ => (by rw [calm call inside] at bad; cases bad),
        fun failed => by cases failed⟩
    · exact base.past over inside
  · refine rests_clean (seated_rest seated) (rest_trim seated.rooted) installed ?_ ?_ steady sound
      called found at' desk medium rfl ?_ rfl follows
    · rw [rest_is seated.rooted]
      exact clean
    · rw [rest_is seated.rooted]
      show session.state.model.map _ = _
      rw [model]
      rfl
    · simp only [view, adoptedAt, List.getLast?_append, List.getLast?_singleton, Option.some_or]

end Rest

section Drained

variable {hash : Hash} {root : Fvapi.Sys.Files.RootPath} {parent : Nat}
  {w : FvapiSpec.StoreHistory.World} {p : Process} {sealed : SealedRoot} {m : MachineOf Held}
  {s : Site} {inode : Nat} {t : List Open} {top : Open} {tops : Space → Open}
  {settings : Engine.Settings} {session next : SessionOf Held} {response : Native.Response}
  {heard : List (FvapiSpec.StoreNative.Call × Reply)} {state : Native.State}
  {answers : List (String × Value)}

theorem Noted.told {before record : Acknowledgments} {next : Option FvapiSpec.Store.State}
    {picked : Bool} (noted : Noted before next picked record) :
    record.acknowledged = before.acknowledged ∧ record.initialized = before.initialized := by
  cases noted with
  | as _ is => subst is; exact ⟨rfl, rfl⟩
  | begun _ _ is => subst is; exact ⟨rfl, rfl⟩
  | durable _ _ is => subst is; exact ⟨rfl, rfl⟩

/-- Where a drain is over the session tells its answers + is at rest on the root that is left. -/
theorem drained_seated {h : Hand} {taken : List PendingTicket} {data : CandidateData}
    {outcomes : List Value} {queue : QueueState} {poisoned : Bool} {charge : String → Value → Nat}
    (is : h.state = session.state) (ready : Ready hash settings h)
    (seated : Seated hash settings session h.root) (installed : Installed hash sealed)
    (backed : Backed sealed) (founder : sealed.state.founder = h.root.state.founder)
    (reads : FvapiProof.Store.G4Step.DataGrows sealed.data data)
    (grows : FvapiProof.Store.G4Step.DataGrows h.state.staged data)
    (settles : settleTickets h.state.queue taken outcomes charge = .ok queue)
    (leaves : Leaves h sealed data queue poisoned m response.state) :
    ∃ next, SessionOf.publish { session with state := response.state } =
        .ok (next, (taken.map PendingTicket.id).zip outcomes) ∧
      Seated hash settings next sealed.resident ∧ Trim next sealed.resident ∧
      next.state.poisoned = poisoned ∧ next.state.model = some (down m) ∧
      Parted session next taken.length := by
  obtain ⟨config, configIs, configured⟩ := seated.configured
  rw [← is, ready.configured] at configIs
  cases configIs
  have before : Seated hash settings { ({ session with state := response.state } : SessionOf Held)
      with state := { response.state with queue := h.state.queue } } sealed :=
    ⟨leaves.root, installed, backed, leaves.pending, leaves.transfer, leaves.opened,
      leaves.founder.trans (ready.founder.trans founder.symm),
        ⟨h.config, leaves.config, configured⟩,
      by
        show FvapiProof.Store.G4Step.DataGrows sealed.data response.state.staged
        rw [leaves.staged]
        exact reads,
      fun ticket inside object brought => by
        show response.state.staged.observe object.1 = _
        rw [leaves.staged]
        exact grows.1 _ _ (by rw [is]; exact seated.held ticket inside object brought),
      by
        have queued := seated.queue
        rw [← is] at queued
        exact queued⟩
  obtain ⟨next, published, seated', trim, _, carried, waiting, same, model⟩ := publish_seated
    (session := { session with state := response.state }) (queue := h.state.queue)
    (selected := taken) (outcomes := outcomes) (charge := charge) before (by
      show settleTickets h.state.queue taken outcomes charge = .ok response.state.queue
      rw [leaves.queue]
      exact settles)
  refine ⟨next, published, seated', trim, same.trans leaves.poisoned, model.trans ?_, carried,
    is ▸ waiting⟩
  show response.state.model.map _ = _
  rw [leaves.model]
  rfl

/-- A drain without a failure is over + told. -/
theorem drained_holds (base : Base hash root parent w) (owns : Owns p.settings root)
    (over : response.state.pending = none)
    (published : SessionOf.publish { p.session with state := response.state } =
      .ok (next, answers))
    (seated : Seated hash p.settings next sealed.resident) (trim : Trim next sealed.resident)
    (installed : Installed hash sealed) (clean : next.state.poisoned = false)
    (model : next.state.model = some (down m))
    (steady : Steady p.settings.root m) (sound : s.Sound)
    (called : s.name = p.settings.root.name) (found : s.found = p.met.image)
    (at' : At (Stands (w.trusted = true) s
      [⟨inode, sealed.current.data.toList, closureOf sealed⟩]) m w.kernel t)
    (desk : Desk t s top tops) (medium : w.trusted = true → w.kernel.honest = true)
    (calm : ∀ call ∈ heard, fatal call.1 call.2 = false) {record : Acknowledgments}
    (is : acknowledged { w.record with lastDurableBarrier := some (toState sealed.state) } = record)
    (known : record.initialized = true)
    (last : record.acknowledged.getLast? = some (toState sealed.state))
    (idle : record.inFlight = none)
    (follows : w.trusted = true → Follows record (toState sealed.state)) :
    Holds hash root parent (w.goes p ⟨.drains, state, heard⟩ response) := by
  rw [goes_drains over published, told_clean clean seated.rooted, clean]
  have is : acknowledged { w.record with
      lastDurableBarrier := some (toState sealed.resident.state) } = record := is
  rw [is]
  refine ⟨⟨⟨base.sure.solid, fun trusted => ?_, fun fresh => ?_⟩, base.gained, ?_⟩, owns, ?_⟩
  · refine .stands sound (called.trans (congrArg _ owns.root)) (fun d inside => ?_) (by
      have stands := at'.holds
      rwa [eq_true (show w.trusted = true from trusted)] at stands)
    rw [List.mem_singleton.mp inside]
    exact fit_installed installed (follows trusted).allowed _
  · have fresh : record.initialized = false := fresh
    rw [known] at fresh
    cases fresh
  · intro ended inside
    rcases List.mem_cons.mp inside with rfl | inside
    · exact ⟨fun ⟨call, inside, bad⟩ => (by rw [calm call inside] at bad; cases bad),
        fun failed => by cases failed⟩
    · exact base.past ended inside
  · exact rests_clean seated trim installed clean model steady sound called found at' desk medium
      known
      last idle follows

/-- A drain that leaves the store poisoned is over + told. -/
theorem failed_holds {picks : List Choice} (base : Base hash root parent w)
    (owns : Owns p.settings root) (over : response.state.pending = none)
    (published : SessionOf.publish { p.session with state := response.state } =
      .ok (next, answers))
    (seated : Seated hash p.settings next sealed.resident) (trim : Trim next sealed.resident)
    (closed : next.state.poisoned = true) (model : next.state.model = some (down m))
    (steady : Steady p.settings.root m) (sound : s.Sound)
    (called : s.name = p.settings.root.name) (found : s.found = p.met.image)
    (at' : At (Stands (w.trusted = true) s picks) m w.kernel t)
    (latch : ∃ o ∈ t, o.latched = true ∧ o.inode = s.lock.id)
    (known : w.record.initialized = true)
    (last : w.record.acknowledged.getLast? = some (toState sealed.state))
    (excused : Excused heard) (halts : ∀ answer ∈ answers, Halts (stopped heard) answer.2) :
    Holds hash root parent (w.goes p ⟨.drains, state, heard⟩ response) := by
  rw [goes_drains over published, told_stopped closed seated.rooted (fun answer inside => by
    obtain ⟨error, is, _⟩ := halts answer inside
    rw [is]
    rfl), closed]
  refine ⟨⟨⟨base.sure.solid, fun trusted => ?_, fun fresh => ?_⟩, base.gained, ?_⟩, owns, ?_⟩
  · exact shape_record (record := w.record) rfl (fun state allowed => allowed_shown last allowed)
      (base.sure.shape trusted)
  · have fresh : w.record.initialized = false := fresh
    rw [known] at fresh
    cases fresh
  · intro ended inside
    rcases List.mem_cons.mp inside with rfl | inside
    · exact ⟨fun _ => rfl, fun _ => ⟨excused, halts⟩⟩
    · exact base.past ended inside
  · exact .closed closed ⟨seated, trim, model, down_steady steady, sound, called, found,
      down_at at',
      latch, known, last⟩

end Drained

section Over

variable {hash : Hash} {root : Fvapi.Sys.Files.RootPath} {parent : Nat}
  {w : FvapiSpec.StoreHistory.World} {p : Process} {response : Native.Response}
  {heard : List (FvapiSpec.StoreNative.Call × Reply)} {state : Native.State}

/-- A drain's run is over. -/
theorem drains_over {h : Hand} {taken : List PendingTicket} {goal : Option SealedRoot}
    {before : Acknowledgments} (base : Base hash root parent w) (owns : Owns p.settings root)
    (drains : Drains hash (view w) p.settings p.met p.session h taken goal before heard response)
    (over : response.state.pending.isSome = false) :
    Holds hash root parent (w.goes p ⟨.drains, state, heard⟩ response) := by
  have ready := drains.ready
  have noted := drains.noted
  have honest : h.honest = (w.trusted = true) := drains.honest
  cases drains.draining with
  | draws _ pending => rw [pending] at over; cases over
  | makes _ pending => rw [pending] at over; cases over
  | asks _ pending => rw [pending] at over; cases over
  | swaps _ pending => rw [pending] at over; cases over
  | done calm steady settles grows which _ _ rested leaves =>
    obtain ⟨inode, stands⟩ := rested.at'.holds
    rw [honest] at stands
    have at' := (⟨rested.at'.whole, stands, rested.at'.table⟩ : At (Stands (w.trusted = true)
      h.site [_]) _ w.kernel h.table)
    have medium : w.trusted = true → w.kernel.honest = true := fun trusted =>
      rested.medium.trans (ready.medium (by rw [honest]; exact trusted))
    rcases which with ⟨rfl, none', _⟩ | ⟨made, rfl, some', goalIs⟩
    · obtain ⟨next, published, seated, trim, clean, model, -⟩ := drained_seated drains.state ready
        drains.seated ready.installed ready.backed rfl
        (FvapiProof.Store.G4Step.dataGrows_trans ready.staged grows) grows settles leaves
      have record : w.record = before := by
        cases noted with
        | as _ is => exact is
        | begun some' => rw [none'] at some'; cases some'
        | durable some' => rw [none'] at some'; cases some'
      refine drained_holds base owns leaves.pending published seated trim ready.installed clean
        model
        steady ready.sound drains.called drains.found at' ready.desk medium calm
          (record := { before with lastDurableBarrier := some (toState h.root.state) }) ?_
            drains.known drains.last drains.idle
              (fun trusted => shown_follows (drains.follows trusted))
      rw [record]
      unfold acknowledged
      simp only [drains.idle]
    · obtain ⟨next, published, seated, trim, clean, model, -⟩ := drained_seated drains.state ready
        drains.seated made.installed made.backed made.founder
        (FvapiProof.Store.G4Step.dataGrows_refl _) grows settles leaves
      refine drained_holds base owns leaves.pending published seated trim made.installed clean model
        steady ready.sound drains.called drains.found at' ready.desk medium calm
          (record := acknowledged { begun before (toState _) with lastDurableBarrier := some _ }) ?_
            drains.known ?_ rfl
              (fun trusted => answered_follows (drains.follows trusted) made.follows)
      · cases noted with
        | as none' => rw [some'] at none'; cases none'
        | begun _ next' is =>
          rw [goalIs] at next'
          cases next'
          rw [show w.record = _ from is]
        | durable _ next' is =>
          rw [goalIs] at next'
          cases next'
          rw [show w.record = _ from is]
          rfl
      · simp only [acknowledged, begun, List.getLast?_append, List.getLast?_singleton,
          Option.some_or]
  | stops _ excused steady settles grows _ at' latch leaves =>
    obtain ⟨next, published, seated, trim, closed, model, -⟩ := drained_seated drains.state ready
      drains.seated ready.installed ready.backed rfl
      (FvapiProof.Store.G4Step.dataGrows_trans ready.staged grows) grows settles leaves
    rw [honest] at at'
    refine failed_holds base owns leaves.pending published seated trim closed model steady
      ready.sound
      drains.called drains.found at' latch ((Noted.told noted).2.trans drains.known) ?_ excused
        (fun answer inside => lost_halts _ _ (List.of_mem_zip inside).2)
    rw [show w.record.acknowledged = _ from (Noted.told noted).1]
    exact drains.last

theorem well_told (operation : String) (result : Value) :
    (member (DevRender.ok operation result) "error").isSome = false := by
  unfold DevRender.ok
  rw [FvapiProof.Store.StartupProject.member_object]
  rfl

/-- The process has given the store up, nothing is open. -/
theorem shut_holds {operation : Operation} (base : Base hash root parent w)
    (shut : Shut heard response w.kernel) : Holds hash root parent { w with
      process := none, past := ⟨operation, heard, true, []⟩ :: w.past } := by
  refine ⟨⟨base.sure, base.gained, fun ended inside => ?_⟩, shut.held, shut.free⟩
  rcases List.mem_cons.mp inside with rfl | inside
  · exact ⟨fun _ => rfl, fun _ => ⟨shut.excused, fun _ inside => by cases inside⟩⟩
  · exact base.past ended inside

/-- A response makes a world of its kind again. -/
theorem goes_holds {operation : Operation} (base : Base hash root parent w)
    (owns : Owns p.settings root)
    (phase : Phase hash parent (view w) p.settings p.met p.session operation heard response) :
    Holds hash root parent (w.goes p ⟨operation, state, heard⟩ response) := by
  cases over : response.state.pending.isSome with
  | true =>
    rw [goes_waits over]
    exact ⟨⟨base.sure, base.gained, base.past⟩, owns, response, rfl, over, phase⟩
  | false =>
  cases phase with
  | @opens wall k0 _ _ clock carried above image record shape trust opening =>
    cases opening with
    | waits pending => rw [pending] at over; cases over
    | shut shut =>
      rw [goes_fails (.inl rfl) shut.over shut.error]
      exact shut_holds base shut
    | @ready m sealed s inode t top tops n _ calm steady opened is =>
      rw [goes_adopts (sealed := sealed) (.inl rfl) (by rw [is]) (by rw [is]; exact well_told _ _)
        (by rw [is])]
      subst is
      have live : w.kernel.disk.live = k0.disk.live := opened.same
      refine adopts_holds base owns clock carried opened.installed opened.backed steady opened.sound
        opened.called (opened.found.trans image) ⟨opened.at'.whole, opened.at'.holds.2,
          opened.at'.table⟩ opened.desk (fun trusted => opened.barriers.trans (trust trusted).2)
        (fun trusted known => opened.allowed (shape (trust trusted).1) (.inl known)) ?_ calm
      refine ⟨⟨s.root.id, ?_, fun limits valid => ?_⟩, live.trans image, fun trusted known => ?_⟩
      · show w.kernel.disk.live.binding _ _ = _
        rw [live, ← above, ← owns.root]
        exact opened.named
      · show Opens _ _ _ w.kernel.disk.live _
        rw [live]
        exact opened.opens _ valid
      · show AllowedRecoveredState p.met.record _
        rw [record]
        refine opened.allowed (shape trusted) ?_
        rcases known with known | free
        · exact .inl (by rw [← record]; exact known)
        · refine .inr fun ⟨store, there⟩ => ?_
          have there : w.first.binding parent p.settings.root.name = some store := there
          rw [owns.root, free] at there
          cases there
  | @creates wall store founder sealed barriers _ _ clock carried storeValid founderValid made trust
      fresh there noted creating =>
    cases creating with
    | makes _ pending => rw [pending] at over; cases over
    | asks _ pending => rw [pending] at over; cases over
    | rises _ pending => rw [pending] at over; cases over
    | barred _ pending => rw [pending] at over; cases over
    | shut shut =>
      rw [goes_fails (.inr ⟨_, _, rfl⟩) shut.over shut.error]
      exact shut_holds base shut
    | @ready m s inode t top tops n _ named calm steady some' stood is =>
      have genesis := genesis_state made
      have own : sealed.state.founder = founder := congrArg FvapiSpec.Store.State.founder genesis
      have installed := FvapiProof.Store.WriterInstalled.genesis_installed made storeValid
        founderValid
      rw [goes_adopts (sealed := sealed) (.inr ⟨_, _, rfl⟩) (by rw [is]; rfl)
        (by rw [is]; exact well_told _ _) (by rw [is]; rfl)]
      subst is
      subst own
      have stands := stood.at'.holds.2
      refine adopts_holds base owns clock carried installed (genesis_backed made) steady stood.sound
        stood.called stood.found ⟨stood.at'.whole, stands, stood.at'.table⟩ stood.desk
          (fun trusted => stood.medium.trans (trust trusted).1) (fun trusted known => ?_) ?_ calm
      · rw [show w.record.initialized = _ from (Noted.told noted).2,
          (trust trusted).2 named] at known
        cases known
      · refine ⟨⟨s.root.id, ?_, fun limits valid => ?_⟩, by rw [← owns.root]; exact named,
          ⟨storeValid, genesis, founderValid⟩, rfl⟩
        · show w.kernel.disk.live.binding _ _ = _
          rw [← owns.root, ← stood.called, ← base.sure.solid.parent]
          exact stands.frame.parent ▸ stands.frame.named
        · obtain ⟨c, only, bound, file⟩ := stands.live
          obtain rfl := List.mem_singleton.mp only
          have := (CrashImage.held_opens (FvapiProof.Store.CrashAdopt.live_held stood.sound
            stands.frame bound file (stands.chosen _ only))
              (FvapiProof.Store.CrashClosure.installed_means (limits := toLimits limits) installed
                valid inode)).1
          rw [stands.frame.root] at this
          exact this
  | refused shut =>
    rw [goes_fails (.inr ⟨_, _, rfl⟩) shut.over shut.error]
    exact shut_holds base shut
  | drains drains => exact drains_over base owns drains over
  | closes leaving =>
    cases leaving with
    | waits pending => rw [pending] at over; cases over
    | shut shut =>
      rw [goes_closes shut.over, shut.error]
      exact shut_holds base shut
    | left calm pending well held free =>
      rw [goes_closes pending, well]
      refine ⟨⟨base.sure, base.gained, fun ended inside => ?_⟩, held, free⟩
      rcases List.mem_cons.mp inside with rfl | inside
      · exact ⟨fun ⟨call, inside, bad⟩ => (by rw [calm call inside] at bad; cases bad),
          fun failed => by cases failed⟩
      · exact base.past ended inside

end Over

end FvapiProof.Store.CrashHistory
