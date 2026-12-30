import FvapiProof.Store.CrashHistory

/-! U4B, B5: every step of a history keeps the invariant of `CrashHistory` (contract
`docs/contracts/U4B-native.md` § 4, O3–O6, O8). A run's call first: what it may ask for (`asking`),
the disk behind it, its answer heard or not (`called_shape`), + where the answer leads
(`phase_next`); then the steps, one after the other, + every reachable world (`reachable_holds`). -/
namespace FvapiProof.Store.CrashHistory

open Fvapi.Json Fvapi.Store Fvapi.Store.DevRuntime
open Fvapi.Sys
open Fvapi.Store.Session (SessionOf)
open Fvapi.Store.ModelIO (MachineOf Instruction)
open FvapiRef.Store.NativeCalls (callOf replyOf)
open FvapiSpec.Store (Acknowledgments AllowedRecoveredState GenesisState)
open FvapiSpec.StoreNative (Kernel Reply adoptedAt begun durable acknowledged after changes selects
  fatal Opens Legal Proper Mine)
open FvapiSpec.StoreModel (toLimits toState)
open FvapiSpec.Store.Formats
open FvapiSpec.StoreHistory
  (Operation Run Met Process Adoption Ended told Step Reachable booted Tree)
open FvapiProof.Store.WriterInstalled (Installed ceilings)
open FvapiProof.Store.CrashClosure (closureOf)
open FvapiProof.Store.CrashStands FvapiProof.Store.CrashStill FvapiProof.Store.CrashUnborn
  FvapiProof.Store.CrashShape FvapiProof.Store.CrashTurn FvapiProof.Store.CrashMoves
  FvapiProof.Store.CrashRecord FvapiProof.Store.CrashWorld FvapiProof.Store.CrashDriver
  FvapiProof.Store.CrashTable FvapiProof.Store.CrashReplace FvapiProof.Store.CrashClose
  FvapiProof.Store.CrashExcuse FvapiProof.Store.CrashEvaluate FvapiProof.Store.CrashRuns
  FvapiProof.Store.CrashSession FvapiProof.Store.CrashOpens FvapiProof.Store.CrashRest
  FvapiProof.Store.CrashDoors FvapiProof.Store.CrashDrains FvapiProof.Store.CrashSettle
  FvapiProof.Store.CrashInit FvapiProof.Store.CrashPublication FvapiProof.Store.CrashNotes

section Calls

variable {hash : Hash} {parent : Nat} {v : View} {settings : Engine.Settings} {met : Met}
  {session : SessionOf Held} {before response : Native.Response} {stopped : Native.State}
  {waiting : Native.Waiting} {reply : Files.Reply} {kernel : Kernel}

/-- What holds of the call that a run waits for. -/
structure Asking (v : View) (settings : Engine.Settings) (met : Met) (operation : Operation)
    (heard : List (FvapiSpec.StoreNative.Call × Reply)) (request : Files.Call) : Prop where
  legal : Legal v.kernel (callOf request)
  proper : Proper settings.root.name v.kernel (callOf request)
  mine : Mine met.image v.kernel (callOf request)
  path : ∀ path, request = .openParent path → path = settings.root.parent
  shut : (∃ call ∈ heard, fatal call.1 call.2 = true) → ∃ file, callOf request = .close file
  own : match operation with
    | .opens _ => changes (callOf request) = false
    | .closes => ∃ file, callOf request = .close file
    | _ => True

theorem still_mine {found : FvapiSpec.Store.Image} {k : Kernel}
    {call : FvapiSpec.StoreNative.Call} (still : changes call = false) : Mine found k call := by
  cases call <;> first | trivial | cases still

theorem drawn_still {k : Kernel} {call : FvapiSpec.StoreNative.Call} (drawn : Drawn k call) :
    changes call = false := by
  rcases drawn with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl

theorem closing_still {k : Kernel} {call : FvapiSpec.StoreNative.Call} (closing : Closing k call) :
    changes call = false := by
  obtain ⟨_, rfl⟩ := closing
  rfl

/-- A run waits for a call of its kind. -/
theorem asking {operation : Operation} {heard : List (FvapiSpec.StoreNative.Call × Reply)}
    (phase : Phase hash parent v settings met session operation heard before)
    (pending : before.state.pending.isSome = true) :
    ∃ stopped waiting, @Native.waiting (Held.world hash) before.state =
        .ok (some (stopped, waiting)) ∧
      Asking v settings met operation heard waiting.request := by
  cases phase with
  | opens _ _ _ _ _ _ _ opening =>
    cases opening with
    | waits _ paused =>
      obtain ⟨stopped, waiting, run⟩ := paused.total opens_shape
      obtain ⟨fine, path, shut⟩ := paused.fine opens_shape run
      exact ⟨stopped, waiting, run, fine.legal, fine.proper, still_mine fine.asked, path, shut,
        fine.asked⟩
    | ready _ _ _ is => rw [is] at pending; cases pending
    | shut shut => rw [shut.over] at pending; cases pending
  | creates _ _ _ _ _ _ _ _ _ creating =>
    cases creating with
    | makes _ _ _ paused =>
      obtain ⟨stopped, waiting, run⟩ := paused.total Nears.before
      obtain ⟨fine, path, shut⟩ := paused.fine Nears.before run
      exact ⟨stopped, waiting, run, fine.legal, fine.proper, fine.asked, path, shut, trivial⟩
    | asks _ _ _ asked =>
      obtain ⟨stopped, waiting, run⟩ := asked.total
      obtain ⟨_, legal, proper, mine, path⟩ := asked.fine run
      exact ⟨stopped, waiting, run, legal, proper, mine, path, fun ⟨call, inside, bad⟩ => (by
        rw [asked.calm call inside] at bad; cases bad), trivial⟩
    | rises _ _ _ paused =>
      obtain ⟨stopped, waiting, run⟩ := paused.total Stood.before
      obtain ⟨fine, path, shut⟩ := paused.fine Stood.before run
      exact ⟨stopped, waiting, run, fine.legal, fine.proper, fine.asked, path, shut, trivial⟩
    | barred _ _ _ paused =>
      obtain ⟨stopped, waiting, run⟩ := paused.total (fun is => is.elim)
      obtain ⟨fine, path, shut⟩ := paused.fine (fun is => is.elim) run
      exact ⟨stopped, waiting, run, fine.legal, fine.proper, fine.asked.1, path, shut, trivial⟩
    | ready _ _ _ _ _ is => rw [is] at pending; cases pending
    | shut shut => rw [shut.over] at pending; cases pending
  | refused shut => rw [shut.over] at pending; cases pending
  | drains drains =>
    have found := drains.found
    cases drains.draining with
    | draws _ _ _ _ _ _ _ _ _ _ paused =>
      obtain ⟨stopped, waiting, run⟩ := paused.total Drew.before
      obtain ⟨fine, path, shut⟩ := paused.fine Drew.before run
      exact ⟨stopped, waiting, run, fine.legal, fine.proper, still_mine (drawn_still fine.asked),
        path, shut, trivial⟩
    | makes _ _ _ _ _ _ _ paused =>
      obtain ⟨stopped, waiting, run⟩ := paused.total Nears.before
      obtain ⟨fine, path, shut⟩ := paused.fine Nears.before run
      exact ⟨stopped, waiting, run, fine.legal, fine.proper, found ▸ fine.asked, path, shut,
        trivial⟩
    | asks _ _ _ _ _ _ asked =>
      obtain ⟨stopped, waiting, run⟩ := asked.total
      obtain ⟨_, legal, proper, swaps, path⟩ := asked.fine run
      exact ⟨stopped, waiting, run, legal, proper, found ▸ swaps.1, path,
        fun ⟨call, inside, bad⟩ => (by rw [asked.calm call inside] at bad; cases bad), trivial⟩
    | swaps _ _ _ _ _ _ paused =>
      obtain ⟨stopped, waiting, run⟩ := paused.total Rested.before
      obtain ⟨fine, path, shut⟩ := paused.fine Rested.before run
      exact ⟨stopped, waiting, run, fine.legal, fine.proper, found ▸ fine.asked, path, shut,
        trivial⟩
    | done _ _ _ _ _ _ _ _ leaves => rw [leaves.pending] at pending; cases pending
    | stops _ _ _ _ _ _ _ _ leaves => rw [leaves.pending] at pending; cases pending
  | closes leaving =>
    cases leaving with
    | waits _ paused =>
      obtain ⟨stopped, waiting, run⟩ := paused.total leaving_shape
      obtain ⟨fine, path, shut⟩ := paused.fine leaving_shape run
      exact ⟨stopped, waiting, run, fine.legal, fine.proper, still_mine (closing_still fine.asked),
        path, shut, fine.asked⟩
    | left _ over => rw [over] at pending; cases pending
    | shut shut => rw [shut.over] at pending; cases pending

/-- The root that an init's run is to install. -/
theorem made_target {operation : Operation} {heard : List (FvapiSpec.StoreNative.Call × Reply)}
    {wall : Nat} {store founder : String} {sealed : SealedRoot} {state : Native.State}
    {m : MachineOf Held} (waits : Waits (born settings settings.limits wall)
      (initPending settings wall store founder sealed) m state) :
    Run.target ⟨operation, state, heard⟩ = some sealed := by
  unfold Run.target
  rw [waits.is]
  rfl

/-- The root that a batch's run is to install. -/
theorem batch_target {operation : Operation} {heard : List (FvapiSpec.StoreNative.Call × Reply)}
    {h : Hand} {taken : List PendingTicket} {next : SealedRoot} {data : CandidateData}
    {prepared : DemandBatch} {ev : Evaluated} {outcomes : List Value} {queue : QueueState}
    {state : Native.State} {m : MachineOf Held}
    (told : Told hash h taken next data prepared ev outcomes queue)
    (waits : Waits h.state (evaluated h taken ev) m state) :
    Run.target ⟨operation, state, heard⟩ = some next := by
  unfold Run.target
  rw [waits.is]
  show ev.target.root = _
  rw [told.target]
  rfl

end Calls

section Behind

variable {hash : Hash} {parent : Nat} {v : View} {settings : Engine.Settings} {met : Met}
  {session : SessionOf Held} {before response : Native.Response} {stopped : Native.State}
  {waiting : Native.Waiting} {reply : Files.Reply} {kernel : Kernel} {operation : Operation}
  {heard : List (FvapiSpec.StoreNative.Call × Reply)}

/-- Whatever a power loss leaves of the disk behind a run's call, its answer heard or not, is a
store that the record allows. -/
theorem called_shape (sure : Sure hash parent v settings.root.name)
    (phase : Phase hash parent v settings met session operation heard before)
    (pending : before.state.pending.isSome = true)
    (run : @Native.waiting (Held.world hash) before.state = .ok (some (stopped, waiting)))
    (inside : kernel ∈ after v.kernel (callOf waiting.request) (replyOf reply))
    (trusted : v.trusted = true) :
    Shape (Convert.hash hash) (Run.notes ⟨operation, before.state, heard⟩ (callOf waiting.request)
      kernel.disk v.record) settings.root.name (v.stood settings.root.name parent)
        kernel.disk := by
  have shape := sure.shape trusted
  have whole := sure.solid.whole
  cases phase with
  | opens _ _ _ _ _ _ _ opening =>
    cases opening with
    | waits _ paused =>
      rw [notes_silent rfl]
      exact quiet_shape whole (paused.fine opens_shape run).1.asked inside shape
    | ready _ _ _ is => rw [is] at pending; cases pending
    | shut shut => rw [shut.over] at pending; cases pending
  | @creates wall store founder sealed barriers _ _ _ _ storeValid founderValid made trust fresh
      there noted creating =>
    have installed :=
      FvapiProof.Store.WriterInstalled.genesis_installed made storeValid founderValid
    have genesis := genesis_state made
    have yes : (v.trusted = true) = True := eq_true trusted
    have first : ∀ named : met.image.binding parent settings.root.name = none,
        v.record.initialized = false := fun named =>
      (Noted.told noted).2.trans ((trust trusted).2 named)
    have founded : ∀ (named : met.image.binding parent settings.root.name = none),
        Founding (v.trusted = true) settings.root.name sealed.current (closureOf sealed)
          kernel.disk →
        Run.target ⟨.creates wall store founder, before.state, heard⟩ = some sealed →
        (selects (callOf waiting.request) = true ∨
          (heard.any fun call => selects call.1) = true) →
        Shape (Convert.hash hash) (Run.notes ⟨.creates wall store founder, before.state, heard⟩
          (callOf waiting.request) kernel.disk v.record) settings.root.name
            (v.stood settings.root.name parent) kernel.disk := fun named founding target here => by
      rw [notes_in rfl target here, first named, ← genesis]
      rw [yes] at founding
      obtain ⟨none', none''⟩ := sure.fresh (first named)
      exact founding_shape installed (first named) none' none'' founding
    cases creating with
    | makes named _ none' paused =>
      rw [notes_out (paused.fine Nears.before run).1.calm none']
      rcases paused.leaves Nears.before run inside with bare | ⟨_, near⟩
      · exact .unborn (first named) bare.2
      · obtain ⟨_, at'⟩ := near.here
        exact .unborn (first named) at'.holds.2
    | asks named _ _ asked =>
      refine founded named ?_ (made_target asked.waits) (.inl (asked.fine run).1)
      rcases asked.leaves run inside with founding | ⟨_, _, _, _, _, _, stood⟩
      · exact founding.2
      · exact .stands stood.sound stood.called stood.at'.holds.2
    | rises named _ some' paused =>
      refine founded named ?_ (made_target paused.waits) (.inr some')
      rcases paused.leaves Stood.before run inside with founding | ⟨_, _, _, _, _, _, stood⟩
      · exact founding.2
      · exact .stands stood.sound stood.called stood.at'.holds.2
    | barred taken _ none' paused =>
      have fine := (paused.fine (fun is => is.elim) run).1
      rw [notes_out fine.calm none']
      exact barred_shape whole (there taken) fine.asked.2 inside shape
    | ready _ _ _ _ _ is => rw [is] at pending; cases pending
    | shut shut => rw [shut.over] at pending; cases pending
  | refused shut => rw [shut.over] at pending; cases pending
  | @drains h _ _ before' _ _ drains =>
    have ready := drains.ready
    have yes : h.honest = True := drains.honest.trans (eq_true trusted)
    have known : v.record.initialized = true := (Noted.told drains.noted).2.trans drains.known
    have latest : Latest kernel.disk := by
      obtain ⟨_, _, run', asks⟩ := asking (parent := parent) (.drains drains) pending
      rw [run] at run'
      cases run'
      exact (sure.solid.after asks.proper inside).latest
    have published : ∀ {next : SealedRoot} {prepared : DemandBatch}, New hash h next prepared →
        Behind h next kernel.disk ∨ (∃ m, Rested h next m kernel) →
        Shape (Convert.hash hash)
          (if before'.initialized && FvapiSpec.StoreHistory.anchored kernel.disk next.current then
            durable (begun before' (toState next.state)) else begun before' (toState next.state))
              settings.root.name (v.stood settings.root.name parent) kernel.disk := by
      intro next prepared made behind
      have behind : Publishing True h.site [h.pick] next.current (closureOf next) kernel.disk := by
        rw [← yes]
        rcases behind with behind | ⟨_, rested⟩
        · exact behind
        · obtain ⟨_, stands⟩ := rested.at'.holds
          exact .new stands
      exact publishing_shape ready.sound drains.called ready.installed made.installed made.grows
        made.other (drains.follows trusted) made.follows latest behind
    cases drains.draining with
    | draws _ _ none' _ _ _ _ _ _ _ paused =>
      have fine := (paused.fine Drew.before run).1
      rw [notes_out fine.calm none']
      exact fine_shape known whole fine inside shape
    | makes _ _ none' _ _ _ _ paused =>
      have fine := (paused.fine Nears.before run).1
      rw [notes_out fine.calm none']
      exact fine_shape known whole fine inside shape
    | asks is _ none' made told _ asked =>
      have target := batch_target (operation := .drains) (heard := heard) told asked.waits
      have record : v.record = before' := by
        cases drains.noted with
        | as _ is => exact is
        | begun some' => rw [none'] at some'; cases some'
        | durable some' => rw [none'] at some'; cases some'
      rw [notes_in (by unfold Run.leaves; dsimp only; rw [target]; rfl) target
        (.inl (asked.fine run).1), record]
      exact published made (asked.leaves run inside)
    | @swaps _ _ next _ _ _ is _ some' made told _ paused =>
      have target := batch_target (operation := .drains) (heard := heard) told paused.waits
      rw [notes_in (by unfold Run.leaves; dsimp only; rw [target]; rfl) target (.inr some'), known,
        Bool.true_and]
      have last := published made (paused.leaves Rested.before run inside)
      rw [drains.known, Bool.true_and] at last
      have record : begun v.record (toState next.state) = v.record ∧
          durable (begun v.record (toState next.state)) =
            durable (begun before' (toState next.state)) := by
        cases drains.noted with
        | as none' => rw [some'] at none'; cases none'
        | begun _ same is' => rw [is] at same; cases same; rw [is']; exact ⟨rfl, rfl⟩
        | durable _ same is' => rw [is] at same; cases same; rw [is']; exact ⟨rfl, rfl⟩
      split
      · next anchored =>
        rw [anchored] at last
        rw [record.2]
        exact last
      · rw [record.1]
        exact fine_shape known whole (paused.fine Rested.before run).1 inside shape
    | done _ _ _ _ _ _ _ _ leaves => rw [leaves.pending] at pending; cases pending
    | stops _ _ _ _ _ _ _ _ leaves => rw [leaves.pending] at pending; cases pending
  | closes leaving =>
    cases leaving with
    | waits _ paused =>
      rw [notes_silent rfl]
      exact quiet_shape whole (closing_still (paused.fine leaving_shape run).1.asked) inside shape
    | left _ over => rw [over] at pending; cases pending
    | shut shut => rw [shut.over] at pending; cases pending

/-- Where the answer leads: a phase of the same operation, over the record as the call has left it.
-/
theorem phase_next (law : HashShape hash) (sure : Sure hash parent v settings.root.name)
    (phase : Phase hash parent v settings met session operation heard before)
    (pending : before.state.pending.isSome = true)
    (run : @Native.waiting (Held.world hash) before.state = .ok (some (stopped, waiting)))
    (inside : kernel ∈ after v.kernel (callOf waiting.request) (replyOf reply))
    (ran : @Native.answered (Held.world hash) (Engine.host settings)
      Engine.fixtures stopped waiting reply =
        .ok response) :
    Phase hash parent ⟨v.first, kernel, Run.notes ⟨operation, before.state, heard⟩
      (callOf waiting.request) kernel.disk v.record, v.trusted⟩ settings met session operation
        ((callOf waiting.request, replyOf reply) :: heard) response := by
  have alive := sure.solid.alive
  cases phase with
  | opens clock carried above image record shape trust opening =>
    cases opening with
    | waits _ paused =>
      rw [notes_silent rfl]
      exact .opens clock carried above image record shape trust
        (opening_next alive paused run inside ran)
    | ready _ _ _ is => rw [is] at pending; cases pending
    | shut shut => rw [shut.over] at pending; cases pending
  | @creates wall store founder sealed barriers _ _ clock carried storeValid founderValid made trust
      fresh there noted creating =>
    refine .creates clock carried storeValid founderValid made trust fresh ?_ ?_
      (creating_next alive creating pending run inside ran)
    · intro taken
      cases creating with
      | makes named => exact absurd named taken
      | asks named => exact absurd named taken
      | rises named => exact absurd named taken
      | barred _ _ _ paused =>
        exact barred_taken (there taken) (paused.fine (fun is => is.elim) run).1.asked.2 inside
      | ready named => exact absurd named taken
      | shut shut => rw [shut.over] at pending; cases pending
    · refine noted_step (run := ⟨.creates wall store founder, before.state, heard⟩) noted
        (fun _ => rfl) fun picked => ?_
      have found : Run.target ⟨.creates wall store founder, before.state, heard⟩ = some sealed →
          ∃ state root, some (toState sealed.state) = some state ∧
            Run.leaves ⟨.creates wall store founder, before.state, heard⟩ = some state ∧
              Run.target ⟨.creates wall store founder, before.state, heard⟩ = some root :=
        fun target => ⟨_, sealed, rfl, congrArg some (genesis_state made).symm, target⟩
      cases creating with
      | makes _ _ none' paused =>
        rw [(paused.fine Nears.before run).1.calm, none'] at picked
        cases picked
      | asks _ _ _ asked => exact found (made_target asked.waits)
      | rises _ _ _ paused => exact found (made_target paused.waits)
      | barred _ _ none' paused =>
        rw [(paused.fine (fun is => is.elim) run).1.calm, none'] at picked
        cases picked
      | ready _ _ _ _ _ is => rw [is] at pending; cases pending
      | shut shut => rw [shut.over] at pending; cases pending
  | refused shut => rw [shut.over] at pending; cases pending
  | @drains h taken goal before' _ _ drains =>
    obtain ⟨goal', keeps, draining⟩ := draining_next law drains.ready drains.some' drains.front
      drains.alive alive drains.draining pending run inside ran
    refine .drains ⟨drains.state, drains.honest, drains.called, drains.found, drains.ready,
      drains.seated, drains.trim, drains.alive, drains.some', drains.within, drains.known,
        drains.last,
      drains.idle, drains.follows, ?_, draining⟩
    refine noted_step (run := ⟨.drains, before.state, heard⟩) drains.noted (fun some' => ?_)
      fun picked => ?_
    · rw [keeps fun none' => some' (by rw [none']; rfl)]
    have found : ∀ {next : SealedRoot}, goal = some next →
        Run.target ⟨.drains, before.state, heard⟩ = some next →
        ∃ state root, goal.map (fun root => toState root.state) = some state ∧
          Run.leaves ⟨.drains, before.state, heard⟩ = some state ∧
            Run.target ⟨.drains, before.state, heard⟩ = some root := fun is target =>
      ⟨_, _, by rw [is]; rfl, by unfold Run.leaves; dsimp only; rw [target]; rfl, target⟩
    cases drains.draining with
    | draws _ _ none' _ _ _ _ _ _ _ paused =>
      rw [(paused.fine Drew.before run).1.calm, none'] at picked
      cases picked
    | makes _ _ none' _ _ _ _ paused =>
      rw [(paused.fine Nears.before run).1.calm, none'] at picked
      cases picked
    | asks is _ _ _ told _ asked => exact found is (batch_target told asked.waits)
    | swaps is _ _ _ told _ paused => exact found is (batch_target told paused.waits)
    | done _ _ _ _ _ _ _ _ leaves => rw [leaves.pending] at pending; cases pending
    | stops _ _ _ _ _ _ _ _ leaves => rw [leaves.pending] at pending; cases pending
  | closes leaving =>
    cases leaving with
    | waits _ paused => exact .closes (leaving_next alive paused run inside ran)
    | left _ over => rw [over] at pending; cases pending
    | shut shut => rw [shut.over] at pending; cases pending

end Behind

section Steps

variable {hash : Hash} {root : Files.RootPath} {parent : Nat} {w : FvapiSpec.StoreHistory.World}
  {p : Process} {response : Native.Response}

/-- The process is gone. -/
theorem dead_holds (base : Base hash root parent w) : Holds hash root parent w.dead :=
  ⟨⟨⟨base.sure.solid.ended, base.sure.shape, base.sure.fresh⟩, base.gained, base.past⟩, rfl, rfl⟩

/-- Where nothing has the store's name, no init has answered yet. -/
theorem free_fresh {law : FvapiSpec.Store.Hash} {record : Acknowledgments} {name : String}
    {met : Prop} {d : Disk} (shape : Shape law record name met d)
    (free : d.live.binding d.parent name = none) : record.initialized = false := by
  cases shape with
  | unborn fresh => exact fresh
  | young fresh => exact fresh
  | foreign fresh => exact fresh
  | stands _ called _ stands =>
    rw [stands.frame.parent, ← called, stands.frame.named] at free
    cases free

/-- A process takes the store in hand, or tries to. -/
theorem starts_holds (component : FvapiSpec.StoreNative.Component root.name)
    (holds : Holds hash root parent w) {settings : Engine.Settings} {operation : Operation}
    (free : w.process = none) (own : settings.root = root) (valid : settings.limits.Valid)
    (few : settings.limits.batchCommands ≤ 1024)
    (clock : operation.clock ≤ FvapiSpec.Store.maxNumber)
    (born : w.born settings operation = some p) (ran : p.does hash operation = .ok response) :
    Holds hash root parent (w.starts p operation response) := by
  have hand := holds.hand
  rw [free] at hand
  obtain ⟨held, unlocked⟩ := hand
  subst own
  have above : w.kernel.disk.parent = parent := holds.sure.solid.parent
  have trust : (w.trusted && w.kernel.honest) = true →
      w.trusted = true ∧ w.kernel.honest = true := (Bool.and_eq_true _ _).mp
  have base : Base hash settings.root parent
      { w with trusted := w.trusted && w.kernel.honest } :=
    ⟨⟨holds.sure.solid, fun yes => holds.sure.shape (trust yes).1, holds.sure.fresh⟩,
      holds.gained, holds.past⟩
  unfold FvapiSpec.StoreHistory.World.starts FvapiSpec.StoreHistory.World.begins
  cases operation with
  | drains => cases born
  | closes => cases born
  | opens wall =>
    cases born
    refine goes_holds base ⟨rfl, valid, few⟩ (.opens (k0 := w.kernel) clock rfl
      holds.sure.solid.parent rfl rfl holds.sure.shape trust ?_)
    exact opening_first holds.sure.solid held unlocked component rfl
      (fun yes => ⟨(trust yes).2, holds.sure.shape (trust yes).1⟩) ran
  | creates wall store founder =>
    cases born
    refine goes_holds base ⟨rfl, valid, few⟩ ?_
    rcases creating_first (honest := (w.trusted && w.kernel.honest) = true) holds.sure.solid held
      unlocked component (fun yes => (trust yes).2) ran with
        shut | ⟨sealed, storeValid, founderValid, made, creating⟩
    · exact .refused shut
    · rw [show (view w).kernel.disk.parent = parent from above] at creating
      refine .creates clock rfl storeValid founderValid made (fun yes => ⟨(trust yes).2,
        fun named => free_fresh (holds.sure.shape (trust yes).1) ?_⟩) holds.sure.fresh
          (fun taken => ?_) (.as rfl rfl) creating
      · show w.kernel.disk.live.binding w.kernel.disk.parent _ = none
        rw [above]
        exact named
      · show (w.kernel.disk.live.binding w.kernel.disk.parent _).isSome = true
        rw [above]
        exact Option.isSome_iff_ne_none.mpr taken

/-- A submission taken on: one more ticket waits. -/
theorem submits_holds (holds : Holds hash root parent w) (is : w.process = some p)
    (rest : p.run = none) {sources : List Session.Source} {command : Value}
    {session : SessionOf Held} (ran : p.submits hash sources command = .ok (.ok session)) :
    Holds hash root parent { w with process := some { p with session } } := by
  have hand := holds.hand
  rw [is] at hand
  obtain ⟨owns, hand⟩ := hand
  rw [rest] at hand
  refine ⟨⟨holds.sure, holds.gained, holds.past⟩, owns, ?_⟩
  dsimp only
  rw [rest]
  cases hand with
  | clean _ inHand desk medium idle follows =>
    obtain ⟨seated, _, clean, model, joins⟩ := submit_seated inHand.seated ran
    exact .clean clean ⟨seated, submit_trim inHand.trim joins, model.trans inHand.model,
      inHand.steady, inHand.sound,
      inHand.called, inHand.found, inHand.at', inHand.latch, inHand.known, inHand.last⟩ desk medium
        idle follows
  | closed closed inHand =>
    obtain ⟨_, clean, _⟩ := submit_seated inHand.seated ran
    rw [closed] at clean
    cases clean

theorem ticks_holds (holds : Holds hash root parent w) (is : w.process = some p)
    (rest : p.run = none) {wall monotonic : Nat} {session : SessionOf Held}
    (ran : p.ticks hash wall monotonic = .ok session) :
    Holds hash root parent { w with process := some { p with session } } := by
  have hand := holds.hand
  rw [is] at hand
  obtain ⟨owns, hand⟩ := hand
  rw [rest] at hand
  refine ⟨⟨holds.sure, holds.gained, holds.past⟩, owns, ?_⟩
  dsimp only
  rw [rest]
  cases hand with
  | clean clean inHand desk medium idle follows =>
    obtain ⟨seated, _, _, rfl⟩ := tick_seated inHand.seated ran
    exact .clean clean ⟨seated, ⟨inHand.trim.slim, inHand.trim.only⟩, inHand.model, inHand.steady,
      inHand.sound, inHand.called, inHand.found, inHand.at', inHand.latch, inHand.known,
        inHand.last⟩ desk medium idle follows
  | closed closed inHand =>
    obtain ⟨seated, _, _, rfl⟩ := tick_seated inHand.seated ran
    exact .closed closed ⟨seated, ⟨inHand.trim.slim, inHand.trim.only⟩, inHand.model, inHand.steady,
      inHand.sound, inHand.called, inHand.found, inHand.at', inHand.latch, inHand.known,
        inHand.last⟩

/-- A store at rest is one that a run can take in hand. -/
theorem ready_rest {v : View} {settings : Engine.Settings} {met : Met} {session : SessionOf Held}
    {sealed : SealedRoot} {m : MachineOf Held} {s : Site} {inode : Nat} {t : List Open} {top : Open}
    {tops : Space → Open} {config : DevConfig.Config} (clean : session.state.poisoned = false)
    (inHand : InHand hash v settings met session sealed m s
      [⟨inode, sealed.current.data.toList, closureOf sealed⟩] t) (desk : Desk t s top tops)
    (medium : v.trusted = true → v.kernel.honest = true)
    (configIs : session.state.config = some config) (configured : Configured settings config) :
    Ready hash settings
      ⟨session.state, config, sealed, m, s, inode, t, top, tops, v.kernel, v.trusted = true⟩ where
  transfer := inHand.seated.transfer
  pending := inHand.seated.pending
  configured := configIs
  own := ⟨configured.ids, configured.cursors, configured.temporaries, configured.instances⟩
  allow := configured.allow
  clock := configured.clock
  opened := inHand.seated.opened
  rooted := inHand.seated.rooted
  model := inHand.model
  clean
  founder := inHand.seated.founder
  staged := inHand.seated.staged
  installed := inHand.seated.installed
  backed := inHand.seated.backed
  steady := inHand.steady
  sound := inHand.sound
  desk
  at' := inHand.at'
  medium

/-- A run with nothing to do is over at once, it leaves the store as it was. -/
theorem nothing_seated {settings : Engine.Settings} {session : SessionOf Held} {h : Hand}
    (is : h.state = session.state) (ready : Ready hash settings h)
    (seated : Seated hash settings session h.root) :
    ∃ next, SessionOf.publish { session with state := h.state } = .ok (next, []) ∧
      Seated hash settings next h.root.resident ∧ Trim next h.root.resident ∧
      next.state.poisoned = false ∧ next.state.model = some (down h.machine) ∧
      Parted session next 0 :=
  drained_seated (response := ⟨h.state, .value (DevRender.ok "drain" (.object [("settled", .arr []),
      ("snapshot", DevRender.summary h.root.state)])) []⟩) (taken := []) (outcomes := [])
    (charge := fun _ _ => 0) (data := h.state.staged) (queue := h.state.queue)
      (poisoned := false) is
      ready seated ready.installed ready.backed rfl ready.staged
        (FvapiProof.Store.G4Step.dataGrows_refl _) (by simp [settleTickets])
          ⟨ready.rooted, rfl, rfl, ready.clean, ready.model, ready.configured, rfl, ready.opened,
            ready.pending, ready.transfer⟩

/-- What waits is run. -/
theorem drains_holds (shape : HashShape hash) (holds : Holds hash root parent w)
    (is : w.process = some p) (rest : p.run = none) (ran : p.does hash .drains = .ok response) :
    Holds hash root parent (w.begins p .drains response) := by
  have hand := holds.hand
  rw [is] at hand
  obtain ⟨owns, hand⟩ := hand
  rw [rest] at hand
  have base := holds.toBase
  unfold FvapiSpec.StoreHistory.World.begins
  cases hand with
  | @clean sealed m s inode t top tops clean inHand desk medium idle follows =>
    have seated := inHand.seated
    obtain ⟨config, configIs, configured⟩ := seated.configured
    let h : Hand := ⟨p.session.state, config, sealed, m, s, inode, t, top, tops, w.kernel,
      w.trusted = true⟩
    have ready : Ready hash p.settings h := ready_rest clean inHand desk medium configIs configured
    have alive : Alive h.kernel := holds.sure.solid.alive
    rcases draining_first shape ready alive ran with
      ⟨_, nothing⟩ | ⟨taken, goal, some', front, draining⟩
    · subst nothing
      obtain ⟨next, published, seated', trim, clean', model, -⟩ :=
        nothing_seated (session := p.session) rfl ready seated
      refine drained_holds base owns seated.pending published seated' trim seated.installed clean'
        model
        inHand.steady inHand.sound inHand.called inHand.found inHand.at' desk medium
          (fun _ inside => by cases inside)
            (record := { w.record with lastDurableBarrier := some (toState sealed.state) }) ?_
              inHand.known inHand.last idle (fun trusted => shown_follows (follows trusted))
      unfold acknowledged
      simp only [show w.record.inFlight = none from idle]
      rfl
    · refine goes_holds base owns (.drains (h := h) (goal := goal) (before := w.record)
        ⟨rfl, rfl, inHand.called, inHand.found, ready, seated, inHand.trim, alive, some', front,
          inHand.known, inHand.last, idle, follows, .as rfl rfl, draining⟩)
  | closed closed inHand =>
    obtain ⟨response', next, answers, ran', over, published, seated, trim, _, closed', model, _, _,
      errors⟩ :=
      closed_drain inHand.seated owns.valid closed
    have same : response = response' := Except.ok.inj (ran.symm.trans ran')
    subst same
    refine failed_holds base owns over published seated trim closed' (by
      rw [model, inHand.model]
      rfl) inHand.steady inHand.sound inHand.called inHand.found inHand.at' inHand.latch
        inHand.known
        inHand.last excused_nil fun answer inside => ?_
    refine ⟨_, errors answer inside ▸ unavailable_tells, fun tag => ?_⟩
    have tag : member (Value.object [("tag", .str "unavailable")]) "tag" =
      some (.str "stopped") := tag
    rw [FvapiProof.Store.StartupProject.member_object] at tag
    exact absurd (Value.str.inj (Option.some.inj tag)) (by decide)

/-- The owner closes the store, nothing waits. -/
theorem closes_holds (holds : Holds hash root parent w) (is : w.process = some p)
    (rest : p.run = none) (none' : p.session.carried = [])
    (ran : p.does hash .closes = .ok response) :
    Holds hash root parent (w.begins p .closes response) := by
  have hand := holds.hand
  rw [is] at hand
  obtain ⟨owns, hand⟩ := hand
  rw [rest] at hand
  have over : ∀ {sealed : SealedRoot} {m : MachineOf Held} {s : Site} {picks : List Choice}
      {t : List Open}, InHand hash (view w) p.settings p.met p.session sealed m s picks t →
        Leaving hash p.settings p.session.state w.kernel [] w.kernel response := by
    intro sealed m s picks t inHand
    have seated := inHand.seated
    obtain ⟨config, configIs, configured⟩ := seated.configured
    refine leaving_first seated.transfer seated.pending configIs
      ⟨configured.ids, configured.cursors, configured.temporaries, configured.instances⟩
        seated.opened inHand.model ?_ inHand.steady inHand.at' holds.sure.solid.alive ran
    have order := seated.queue.order
    rw [none'] at order
    exact List.map_eq_nil_iff.mp order
  refine goes_holds holds.toBase owns (.closes (k0 := w.kernel) ?_)
  cases hand with
  | clean _ inHand => exact over inHand
  | closed _ inHand => exact over inHand

section Heard

variable {under : Run} {stopped : Native.State} {waiting : Native.Waiting} {reply : Files.Reply}
  {kernel : Kernel}

/-- What holds behind a run's call, whoever hears its answer. -/
theorem called_holds (shape : HashShape hash) (holds : Holds hash root parent w)
    (is : w.process = some p)
    (runs : p.run = some under) (run : under.waits hash = .ok (some (stopped, waiting)))
    (inside : kernel ∈ after w.kernel (callOf waiting.request) (replyOf reply)) :
    Base hash root parent (w.called under (callOf waiting.request) kernel) ∧
      Owns p.settings root ∧ ∀ response, p.hears hash stopped waiting reply = .ok response →
        Phase hash parent (view (w.called under (callOf waiting.request) kernel)) p.settings p.met
          p.session under.operation ((callOf waiting.request, replyOf reply) :: under.heard)
            response := by
  have hand := holds.hand
  rw [is] at hand
  obtain ⟨owns, hand⟩ := hand
  rw [runs] at hand
  obtain ⟨operation, state, heard⟩ := under
  obtain ⟨before, same, pending, phase⟩ := hand
  dsimp only at same pending phase
  subst same
  obtain ⟨_, _, run', asks⟩ := asking phase pending
  have run : @Native.waiting (Held.world hash) before.state = .ok (some (stopped, waiting)) := run
  rw [run] at run'
  cases run'
  have own : root = p.settings.root := owns.root.symm
  subst own
  refine ⟨⟨⟨holds.sure.solid.after asks.proper inside, fun trusted =>
    called_shape holds.sure phase pending run inside trusted, notes_fresh holds.sure.fresh⟩,
      holds.gained, holds.past⟩, owns, fun response ran => ?_⟩
  exact phase_next shape holds.sure phase pending run inside ran

end Heard

theorem lost_holds (holds : Holds hash root parent w) {kernel : Kernel}
    (lost : FvapiSpec.StoreNative.PowerLoss w.kernel kernel) :
    Holds hash root parent { w with kernel, process := none } := by
  refine ⟨⟨⟨holds.sure.solid.lost lost, fun trusted => ?_, holds.sure.fresh⟩, holds.gained,
    holds.past⟩, ?_⟩
  · exact (shape_lost holds.sure.solid.whole holds.sure.solid.latest holds.sure.solid.ground
      (holds.sure.shape trusted) lost).2
  · obtain ⟨image, _, _, rfl⟩ := lost
    exact ⟨rfl, rfl⟩

/-- Every step keeps it. -/
theorem step_holds (shape : HashShape hash) (component : FvapiSpec.StoreNative.Component root.name)
    {next : FvapiSpec.StoreHistory.World} (holds : Holds hash root parent w)
    (step : Step hash root w next) : Holds hash root parent next := by
  cases step with
  | starts free own valid few clock born ran =>
    exact starts_holds component holds free own valid few clock born ran
  | submits is rest ran => exact submits_holds holds is rest ran
  | ticks is rest ran => exact ticks_holds holds is rest ran
  | drains is rest ran => exact drains_holds shape holds is rest ran
  | closes is rest none' ran => exact closes_holds holds is rest none' ran
  | hears is runs run inside ran =>
    obtain ⟨base, owns, phase⟩ := called_holds shape holds is runs run inside
    exact goes_holds base owns (phase _ ran)
  | dies => exact dead_holds holds.toBase
  | diesInside is runs run inside =>
    exact dead_holds (called_holds shape holds is runs run inside).1
  | powerLoss lost => exact lost_holds holds lost

/-- Any file system starts a history. -/
theorem first_holds {next : Nat} {image : FvapiSpec.Store.Image} (tree : Tree parent next image) :
    Holds hash root parent (booted root.name parent next image) := by
  obtain ⟨node, above, kind⟩ := tree.folder
  have id := (NativeKernel.inode_some above).2
  refine ⟨⟨⟨⟨?_, started_latest, ⟨⟨node, id, kind, started_safe (id ▸ above)⟩, fun directory name =>
    started_may fun inode is => ?_⟩, booted_rooted, ⟨?_, fun _ inside => by cases inside⟩, rfl⟩,
      fun _ => ?_, fun _ => ⟨rfl, rfl⟩⟩, (fun _ inside => by cases inside),
        fun _ inside => by cases inside⟩, rfl, rfl⟩
  · refine NativeKernel.started_whole _ _ tree.distinct (fun node inside => ?_)
      (fun one inside => ?_)
      fun one inside => ?_
    · exact Nat.lt_succ_of_lt (tree.inodes node inside)
    · exact Nat.lt_succ_of_lt (tree.names one inside)
    · obtain ⟨node, there, _⟩ := tree.within one inside
      have found := NativeKernel.inode_some there
      exact found.2 ▸ Nat.lt_succ_of_lt (tree.inodes node found.1)
  · obtain ⟨binding, there, _, rfl⟩ := NativeKernel.binding_some is
    exact tree.below binding there
  · show (image.inode parent).isSome = true
    rw [above]
    rfl
  · cases named : image.binding parent root.name with
    | none =>
      refine .unborn rfl (started_may fun inode is => ?_)
      rw [show image.binding parent root.name = some inode from is] at named
      cases named
    | some store => exact .foreign rfl ⟨store, named⟩ started_still named

/-- Every world that a history comes to. -/
theorem reachable_holds (shape : HashShape hash)
    (component : FvapiSpec.StoreNative.Component root.name)
    (reached : Reachable hash root w) : ∃ parent, Holds hash root parent w := by
  induction reached with
  | first tree => exact ⟨_, first_holds tree⟩
  | step _ step ih =>
    obtain ⟨parent, holds⟩ := ih
    exact ⟨parent, step_holds shape component holds step⟩

end Steps

end FvapiProof.Store.CrashHistory
