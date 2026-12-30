import FvapiProof.Store.CrashDoors
import FvapiProof.Store.CrashEvaluate
import FvapiProof.Store.CrashSettle
import FvapiProof.Store.CrashTape

open private Fvapi.Store.DevRuntime.ModelOps.spentConfig from Fvapi.Store.DevModel
open private Fvapi.Store.Session.framed from Fvapi.Store.Session
open private Fvapi.Store.ModelIO.action from Fvapi.Store.ModelIO
open private Fvapi.Store.DevRuntime.drain Fvapi.Store.DevRuntime.modelDrainPrefix
  Fvapi.Store.DevRuntime.batchEvaluation Fvapi.Store.DevRuntime.checked
  Fvapi.Store.DevRuntime.operationSchema Fvapi.Store.DevRuntime.success
  Fvapi.Store.DevRuntime.settleDrain Fvapi.Store.DevRuntime.renderOutcome
  Fvapi.Store.DevRuntime.stoppedOutcomes from Fvapi.Store.DevRuntime

/-! U4B, B5: a batch run (contract `docs/contracts/U4B-native.md` § 4, N3, O3–O5): what a drain
comes to, from its first draw over the call that replaces CURRENT to its answers, + what it has
decided, on the ids that these first calls have brought. -/
namespace FvapiProof.Store.CrashDrains

open Fvapi.Json Fvapi.Store Fvapi.Store.ModelIO Fvapi.Sys Fvapi.Store.DevRuntime
open FvapiSpec.Store.Formats
open FvapiSpec.StoreNative (Kernel Reply after fatal selects)
open FvapiSpec.StoreModel (toLimits toState toEntropy)
open FvapiSpec.StoreServe (draws)
open FvapiSpec.Store (HistoryPrefix)
open FvapiRef.Store.NativeCalls
open FvapiProof.Store.CrashTurn FvapiProof.Store.CrashAnswer FvapiProof.Store.CrashTable
  FvapiProof.Store.CrashMoves FvapiProof.Store.CrashStands FvapiProof.Store.CrashReplace
  FvapiProof.Store.CrashClose FvapiProof.Store.CrashDriver FvapiProof.Store.CrashExcuse
  FvapiProof.Store.CrashFlow FvapiProof.Store.CrashStage FvapiProof.Store.CrashWorld
  FvapiProof.Store.CrashSession FvapiProof.Store.CrashRuns FvapiProof.Store.CrashRest
  FvapiProof.Store.CrashClosure FvapiProof.Store.CrashPublication FvapiProof.Store.CrashTemp
  FvapiProof.Store.CrashPath FvapiProof.Store.CrashEvaluate FvapiProof.Store.CrashTape
open FvapiProof.Store.G4Step FvapiProof.Store.G4Driver FvapiProof.Store.G4Model
open FvapiProof.Store.WriterInstalled (Installed)
open FvapiProof.Store.SessionResident (Backed)

/-- A store in hand, as a drain finds it. -/
structure Hand where
  state : Native.State
  config : DevConfig.Config
  root : SealedRoot
  machine : MachineOf Held
  site : Site
  inode : Nat
  table : List Open
  top : Open
  tops : Space → Open
  kernel : Kernel
  /-- No barrier has failed on this medium. -/
  honest : Prop

/-- What its CURRENT leads to. -/
def Hand.pick (h : Hand) : Choice := ⟨h.inode, h.root.current.data.toList, closureOf h.root⟩

variable {hash : Hash} {settings : Engine.Settings} {h : Hand} {response : Native.Response}
  {taken : List PendingTicket}

/-- It is at rest, nothing has failed so far. -/
structure Ready (hash : Hash) (settings : Engine.Settings) (h : Hand) : Prop where
  transfer : h.state.transfer = none
  pending : h.state.pending = none
  configured : h.state.config = some h.config
  own : Spent h.config
  allow : h.config.allow = true
  clock : h.config.clock ≤ FvapiSpec.Store.maxNumber
  opened : h.state.opened = true
  rooted : h.state.root = some h.root
  model : h.state.model = some h.machine
  clean : h.state.poisoned = false
  founder : h.state.founder = h.root.state.founder
  staged : DataGrows h.root.data h.state.staged
  installed : Installed hash h.root
  backed : Backed h.root
  steady : Steady settings.root h.machine
  sound : h.site.Sound
  desk : Desk h.table h.site h.top h.tops
  at' : At (Stands h.honest h.site [h.pick]) h.machine h.kernel h.table
  medium : h.honest → h.kernel.honest = true

/-! Up to the evaluation. -/

def drainRequest : Value := .obj [("blobs", .arr []), ("op", .str "drain")]

/-- What the driver evaluates for these tickets. -/
def batch (hash : Hash) (h : Hand) (taken : List PendingTicket) :
    EntropyDemand (Except Trap Evaluated) :=
  @Fvapi.Store.DevRuntime.batchEvaluation Held (Held.world hash) h.state h.config h.root
    (taken.map PendingTicket.command) "drain" (taken.map PendingTicket.id)

def drainPending (h : Hand) (taken : List PendingTicket) (evaluation : Option Evaluation) :
    Deferred :=
  ⟨saveState h.state, DevRender.ok "drain" (.object []), drainRequest, taken.map PendingTicket.id,
    h.state.queue.waiting, evaluation, false⟩

/-- The tickets that a run may take: as many as the store's limits hold (E-A40, E-A60). -/
def Hand.selection (h : Hand) : List PendingTicket :=
  drainSelection h.config.limits h.root h.state.staged.objectCount h.state.queue

theorem selection_front (h : Hand) : h.selection <+: h.state.queue.waiting :=
  (List.take_prefix _ _).trans (CrashSettle.fitting_front _ _ _)

/-- The tickets that a run is tried with, fewer each time, until their answers have room. -/
theorem prefix_runs {state : Native.State} {config : DevConfig.Config} {root : SealedRoot}
    {request : Value} : ∀ (fuel : Nat) {selected : List PendingTicket},
    @Fvapi.Store.DevRuntime.modelDrainPrefix Held (Held.world hash) (Engine.host settings) fuel
      state config root request selected = .ok response →
    ∃ taken, taken ≠ [] ∧ taken <+: selected ∧
      @ModelOps.driveEvaluation Held (Held.world hash) (Engine.host settings) state
        (@Fvapi.Store.DevRuntime.batchEvaluation Held (Held.world hash) state config root
          (taken.map PendingTicket.command) "drain" (taken.map PendingTicket.id)) .ids request
            "drain" (taken.map PendingTicket.id) false = .ok response
  | 0, _, ran => by cases ran
  | fuel + 1, selected, ran => by
    unfold Fvapi.Store.DevRuntime.modelDrainPrefix at ran
    cases selected with
    | nil => cases ran
    | cons ticket rest =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at ran
      obtain ⟨forecast, normal, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
      cases normal
      dsimp only at ran
      split at ran
      · obtain ⟨taken, some', front, ran⟩ := prefix_runs fuel ran
        exact ⟨taken, some', front.trans (List.dropLast_prefix _), ran⟩
      · exact ⟨ticket :: rest, List.cons_ne_nil _ _, List.prefix_refl _, ran⟩

theorem driven_drains (ready : Ready hash settings h)
    (ran : driven hash settings h.state (Fvapi.Store.Session.framed "drain" []) = .ok response) :
    drainPrefix h.config.limits h.state.queue = [] ∧
        response = ⟨h.state, .value (DevRender.ok "drain" (.object [("settled", .arr []),
          ("snapshot", DevRender.summary h.root.state)])) []⟩ ∨
      ∃ taken, taken ≠ [] ∧ taken <+: h.selection ∧
        @ModelOps.resume Held (Held.world hash) (Engine.host settings) h.state
          (drainPending h taken (some { purpose := .ids, program := batch hash h taken }))
            (Fvapi.Store.ModelWriter.evaluation h.machine) = .ok response := by
  letI := Held.world hash
  letI := Engine.host settings
  rw [driven_drain ready.transfer ready.pending ready.configured ready.opened ready.rooted] at ran
  have checks : Fvapi.Store.DevRuntime.checked (Fvapi.Store.DevRuntime.operationSchema "drain" [])
      (.obj [("blobs", .arr []), ("op", .str "drain")]) = .ok true := rfl
  unfold Fvapi.Store.DevRuntime.drain at ran
  have on : h.state.model.isSome = true := by rw [ready.model]; rfl
  simp only [checks, bind, Except.bind, not_true_eq_false, ↓reduceIte, on, ready.clean,
    Bool.false_eq_true] at ran
  split at ran
  · next none' =>
    cases ran
    exact .inl ⟨List.isEmpty_iff.mp none', rfl⟩
  · obtain ⟨taken, some', front, ran⟩ := prefix_runs _ ran
    refine .inr ⟨taken, some', front, ?_⟩
    unfold ModelOps.driveEvaluation ModelOps.evaluationStart at ran
    simp only [ready.configured, ready.model, bind, Except.bind] at ran
    rw [← ran]
    show _ = ModelOps.resume h.state _ { Fvapi.Store.ModelWriter.evaluation h.machine with
      ids := h.config.ids
      cursors := h.config.cursors
      temporaries := h.config.temporaries
      instances := h.config.instances }
    rw [ready.own.ids, ready.own.cursors, ready.own.temporaries, ready.own.instances]
    obtain ⟨_, _, _, ids, cursors, temporaries, instances⟩ := ready.steady
    generalize h.machine = m at ids cursors temporaries instances ⊢
    cases m
    cases ids
    cases cursors
    cases temporaries
    cases instances
    rfl

/-! What the run has come to. -/

/-- A draw is over: all is as it was, but for the fact it has come to. -/
structure Drew (h : Hand) (m : MachineOf Held) (k : Kernel) : Prop where
  program : m.program = []
  free : Free m
  idle : m.installed = false
  same : k = h.kernel
  at' : At (Stands h.honest h.site [h.pick]) m k h.table
  fact : ∃ fact, m.lastFact = some fact ∧ FactValid fact

/-- The ids drawn so far lead from the whole program to this one. -/
structure Rolled (hash : Hash) (h : Hand) (taken : List PendingTicket) (tape : List Entropy)
    (program : EntropyDemand (Except Trap Evaluated)) : Prop where
  valid : TapeValid tape
  runs : ∀ more, (batch hash h taken).run (tape ++ more) = program.run more

theorem Rolled.one {tape : List Entropy} {command : Option Nat} {fact : Entropy}
    {resume : Entropy → EntropyDemand (Except Trap Evaluated)}
    (rolled : Rolled hash h taken tape (.next command resume)) (valid : FactValid fact) :
    Rolled hash h taken (tape ++ [fact]) (resume fact) where
  valid := fun event inside => by
    rcases List.mem_append.mp inside with inside | inside
    · exact rolled.valid event inside
    · rw [List.mem_singleton.mp inside]
      exact valid
  runs more := by
    rw [List.append_assoc]
    exact rolled.runs (fact :: more)

/-- What the run has decided, on the ids that its first calls have brought: none was missed, none is
left. -/
structure Cast (hash : Hash) (h : Hand) (taken : List PendingTicket)
    (heard : List (FvapiSpec.StoreNative.Call × Reply)) (prepared : DemandBatch) : Prop where
  drawn : ∃ tape, TapeValid tape ∧
    FvapiSpec.StoreServe.Drew 0 [] (draws heard.reverse) (tape.map toEntropy) ∧
      ∀ more, (decides hash h.state h.config h.root (taken.map PendingTicket.command)).run
        (tape ++ more) = (.ok prepared, more)

/-- No call from here on brings these commands an id: one was heard that draws none, or the next is
one. -/
def Apart (hash : Hash) (heard : List (FvapiSpec.StoreNative.Call × Reply)) (m : MachineOf Held) :
    Prop :=
  (∃ call ∈ heard, ∀ size, call.1 ≠ .random size) ∨
    ∀ libc, Asks hash m libc → ∀ size, callOf libc ≠ .random size

theorem Cast.more {heard : List (FvapiSpec.StoreNative.Call × Reply)} {prepared : DemandBatch}
    {call : FvapiSpec.StoreNative.Call} {reply : Reply} (cast : Cast hash h taken heard prepared)
    (behind : (∃ call ∈ heard, ∀ size, call.1 ≠ .random size) ∨ ∀ size, call ≠ .random size) :
    Cast hash h taken ((call, reply) :: heard) prepared := by
  obtain ⟨tape, valid, drew, runs⟩ := cast.drawn
  exact ⟨tape, valid, by rw [draws_more behind]; exact drew, runs⟩

/-- What a command is told whose run has failed: its own error, or that the store has stopped. -/
def lost (status : CommitStatus) : Except DecisionError Settled → Value
  | .error error => .object [("error", DevRender.runtimeError (RuntimeError.ofDecision error))]
  | .ok _ => .object [("error", DevRender.runtimeError (.stopped status))]

/-- How far a failed run had come with CURRENT. -/
def stopping (heard : List (FvapiSpec.StoreNative.Call × Reply)) : CommitStatus :=
  if heard.any fun call => selects call.1 then .indeterminate else .knownNotCommitted

/-- The run with its evaluation over. -/
def evaluated (h : Hand) (taken : List PendingTicket) (ev : Evaluated) : Deferred :=
  { drainPending h taken none with target := ev.target, header := ev.header }

/-- The answers of a batch that has come to `root`. -/
structure Told (hash : Hash) (h : Hand) (taken : List PendingTicket) (root : SealedRoot)
    (data : CandidateData) (prepared : DemandBatch) (ev : Evaluated) (outcomes : List Value)
    (queue : QueueState) : Prop where
  renders : prepared.outcomes.mapM (Fvapi.Store.DevRuntime.renderOutcome hash prepared.data) =
    .ok outcomes
  answers : Answers h.state root (taken.map PendingTicket.id) outcomes queue ev.header
  grows : DataGrows h.state.staged data
  target : ev.target = saveState { h.state with root := some root, staged := data, queue }

/-- The batch has changed nothing. -/
structure Same (h : Hand) (prepared : DemandBatch) (data : CandidateData) : Prop where
  operation : prepared.state.counters.operation = h.root.state.counters.operation
  data : data = prepared.data

/-- A root that it has made. -/
structure New (hash : Hash) (h : Hand) (next : SealedRoot) (prepared : DemandBatch) : Prop where
  state : next.state = prepared.state
  kept : DataGrows prepared.data next.data
  installed : Installed hash next
  backed : Backed next
  grows : DataGrows h.root.data next.data
  founder : next.state.founder = h.root.state.founder
  other : h.root.state.counters.operation ≠ next.state.counters.operation
  brings : next.fresh = (FvapiProof.Store.LivePin.frozenReads hash next).filter
    fun key => !h.root.live.contains key
  follows : HistoryPrefix (toState h.root.state) (toState next.state)
  fits : Fits h.config.limits next

/-- The run is over, the store stands on `root`. -/
structure Rested (h : Hand) (root : SealedRoot) (m : MachineOf Held) (k : Kernel) : Prop where
  program : m.program = []
  medium : k.honest = h.kernel.honest
  at' : At (fun p => ∃ inode,
    Stands h.honest h.site [⟨inode, root.current.data.toList, closureOf root⟩] p) m k h.table

/-- What a drain leaves behind: the store in hand as before, but for these. -/
structure Leaves (h : Hand) (root : SealedRoot) (data : CandidateData) (queue : QueueState)
    (poisoned : Bool) (m : MachineOf Held) (state : Native.State) : Prop where
  root : state.root = some root
  staged : state.staged = data
  queue : state.queue = queue
  poisoned : state.poisoned = poisoned
  model : state.model = some m
  config : state.config = some h.config
  founder : state.founder = h.state.founder
  opened : state.opened = true
  pending : state.pending = none
  transfer : state.transfer = none

/-- The disk until CURRENT is replaced. -/
abbrev Before (h : Hand) : Disk → Prop := Stands h.honest h.site [h.pick]

/-- From then on. -/
abbrev Behind (h : Hand) (next : SealedRoot) : Disk → Prop :=
  Publishing h.honest h.site [h.pick] next.current (closureOf next)

/-- The run behind that call. -/
abbrev Swapped (hash : Hash) (h : Hand) (next : SealedRoot) (m : MachineOf Held)
    (k : Kernel) : Prop :=
  Keeps hash True (Mine h.site.found) (Good (Behind h next)) (Rested h next) m k

/-- How a drain's stop is told where CURRENT was to be replaced, + where not. -/
def stopped (heard : List (FvapiSpec.StoreNative.Call × Reply)) : String :=
  if heard.any fun call => selects call.1 then "indeterminate" else "known_not_committed"

/-- What a drain of these tickets comes to; `goal` = the root that it has made, to be installed. One
that has changed nothing asks the kernel no more: it is over with its last id. -/
inductive Draining (hash : Hash) (settings : Engine.Settings) (h : Hand)
    (taken : List PendingTicket)
    (goal : Option SealedRoot) (heard : List (FvapiSpec.StoreNative.Call × Reply)) (k : Kernel)
    (response : Native.Response) : Prop
  /-- It draws an id. -/
  | draws {m : MachineOf Held} {evaluation : Evaluation} {command : Option Nat}
      {resume : Entropy → EntropyDemand (Except Trap Evaluated)} {tape : List Entropy}
      {tries : Nat} {got : FvapiSpec.Store.Bytes} : goal = none →
      response.state.pending.isSome = true → (heard.any fun call => selects call.1) = false →
      Excused heard → evaluation.program = .next command resume → evaluation.issued = true →
      evaluation.purpose = .ids → Rolled hash h taken tape evaluation.program →
      Sofar tries got heard (tape.map toEntropy) → Asking m tries got →
      Paused hash settings.root Drawn (Before h) (Drew h) (some h.site.lock.id) h.state
        (drainPending h taken (some evaluation)) heard k response.state m →
      Draining hash settings h taken goal heard k response
  /-- It writes the new root. -/
  | makes {m : MachineOf Held} {ev : Evaluated} {next : SealedRoot} {prepared : DemandBatch}
      {outcomes : List Value} {queue : QueueState} : goal = some next →
      response.state.pending.isSome = true →
      (heard.any fun call => selects call.1) = false → New hash h next prepared →
      Told hash h taken next next.data prepared ev outcomes queue →
      Cast hash h taken heard prepared → Apart hash heard m →
      Paused hash settings.root (Mine h.site.found) (Before h)
        (Nears (hash := hash) (sick := True) (ask := Swaps h.site.found) (Good (Before h))
          (Swapped hash h next))
          (some h.site.lock.id) h.state (evaluated h taken ev) heard k response.state m →
      Draining hash settings h taken goal heard k response
  /-- The next call replaces CURRENT. -/
  | asks {m : MachineOf Held} {ev : Evaluated} {next : SealedRoot} {prepared : DemandBatch}
      {outcomes : List Value} {queue : QueueState} : goal = some next →
      response.state.pending.isSome = true →
      (heard.any fun call => selects call.1) = false → New hash h next prepared →
      Told hash h taken next next.data prepared ev outcomes queue →
      Cast hash h taken heard prepared →
      Asked hash settings.root (Swaps h.site.found) (Before h) (Swapped hash h next)
        (some h.site.lock.id) h.state (evaluated h taken ev) heard k response.state m →
      Draining hash settings h taken goal heard k response
  /-- It has been asked to. -/
  | swaps {m : MachineOf Held} {ev : Evaluated} {next : SealedRoot} {prepared : DemandBatch}
      {outcomes : List Value} {queue : QueueState} : goal = some next →
      response.state.pending.isSome = true →
      (heard.any fun call => selects call.1) = true → New hash h next prepared →
      Told hash h taken next next.data prepared ev outcomes queue →
      Cast hash h taken heard prepared →
      Paused hash settings.root (Mine h.site.found) (Behind h next) (Rested h next)
        (some h.site.lock.id) h.state (evaluated h taken ev) heard k response.state m →
      Draining hash settings h taken goal heard k response
  | done {m : MachineOf Held} {root : SealedRoot} {data : CandidateData} {prepared : DemandBatch}
      {outcomes : List Value} {queue : QueueState} : (∀ call ∈ heard, fatal call.1 call.2 = false) →
      Steady settings.root m → settleTickets h.state.queue taken outcomes
        (DevReply.terminalCharge root.state) = .ok queue → DataGrows h.state.staged data →
      (root = h.root ∧ (heard.any fun call => selects call.1) = false ∧ Same h prepared data ∨
        New hash h root prepared ∧ data = root.data ∧
          (heard.any fun call => selects call.1) = true ∧ goal = some root) →
      Cast hash h taken heard prepared →
      prepared.outcomes.mapM (Fvapi.Store.DevRuntime.renderOutcome hash prepared.data) =
        .ok outcomes → Rested h root m k → Leaves h root data queue false m response.state →
      Draining hash settings h taken goal heard k response
  /-- It has failed, or refused to write: every answer tells an error. -/
  | stops {m : MachineOf Held} {data : CandidateData} {prepared : DemandBatch} {queue : QueueState}
      {picks : List Choice} {t : List Open} :
      ((heard.any fun call => selects call.1) = true →
        (goal.map fun root => toState root.state) = some (toState prepared.state)) →
      Excused heard → Steady settings.root m →
      settleTickets h.state.queue taken (prepared.outcomes.map (lost (stopping heard)))
        (DevReply.terminalCharge h.root.state) = .ok queue →
      DataGrows h.state.staged data → Cast hash h taken heard prepared →
      At (Stands h.honest h.site picks) m k t →
      (∃ o ∈ t, o.latched = true ∧ o.inode = h.site.lock.id) →
      Leaves h h.root data queue true m response.state →
      Draining hash settings h taken goal heard k response

/-! Small things. -/

/-- Behind a piece the program is over. -/
theorem Drew.before {m : MachineOf Held} {k : Kernel} {i : Instruction} {rest : List Instruction}
    (drew : Drew h m k) (head : m.program = i :: rest) : ∃ c, i = .before c := by
  rw [drew.program] at head
  cases head

theorem Rested.before {root : SealedRoot} {m : MachineOf Held} {k : Kernel} {i : Instruction}
    {rest : List Instruction} (rested : Rested h root m k) (head : m.program = i :: rest) :
    ∃ c, i = .before c := by
  rw [rested.program] at head
  cases head

theorem drained_op (result : Value) : textAt (DevRender.ok "drain" result) "op" = "drain" := by
  show textAt (Value.object _) "op" = _
  unfold textAt
  rw [FvapiProof.Store.StartupProject.member_object]
  rfl

theorem read_settled (items : List Value) (snapshot : Value) :
    arrayAt (field (DevRender.ok "drain" (.object [("settled", .arr items),
      ("snapshot", snapshot)])) "result") "settled" = items := by
  simp [DevRender.ok, field, arrayAt, FvapiProof.Store.StartupProject.member_object]

theorem read_nothing :
    arrayAt (field (DevRender.ok "drain" (.object [])) "result") "settled" = [] := by
  simp [DevRender.ok, field, arrayAt, FvapiProof.Store.StartupProject.member_object]

theorem taken_front (front : taken <+: h.state.queue.waiting) :
    h.state.queue.waiting.take (taken.map PendingTicket.id).length = taken := by
  rw [List.length_map]
  exact (List.prefix_iff_eq_take.mp front).symm

theorem settle_long {queue queue' : QueueState} {selected : List PendingTicket}
    {outcomes : List Value} {charge : String → Value → Nat}
    (settles : settleTickets queue selected outcomes charge = .ok queue') :
    selected.length = outcomes.length := by
  unfold settleTickets at settles
  split at settles
  · cases settles
  next fits =>
  rw [not_or, Decidable.not_not] at fits
  exact fits.1

section Runs

variable {heard : List (FvapiSpec.StoreNative.Call × Reply)} {k kernel : Kernel}
    {m : MachineOf Held}
  {state : Native.State} {out : ModelOps.SegmentOf Held} {root next : SealedRoot}
  {data : CandidateData} {prepared : DemandBatch} {ev : Evaluated} {outcomes : List Value}
  {queue : QueueState}

theorem Told.op (told : Told hash h taken root data prepared ev outcomes queue) :
    textAt (evaluated h taken ev).header "op" = "drain" := by
  show textAt ev.header "op" = _
  rw [told.answers.header, drained_op]

theorem Told.settles (told : Told hash h taken root data prepared ev outcomes queue)
    (front : taken <+: h.state.queue.waiting) :
    settleTickets h.state.queue taken outcomes (DevReply.terminalCharge root.state) = .ok queue :=
      by
  have settled := told.answers.settled
  rwa [taken_front front] at settled

theorem refused_lost (outcomes : List (Except DecisionError Settled)) :
    Fvapi.Store.DevRuntime.stoppedOutcomes outcomes = outcomes.map (lost .knownNotCommitted) :=
  List.map_congr_left fun outcome _ => by cases outcome <;> rfl

/-- A failed run's word for what it would have answered. -/
theorem rendered_lost {values : CandidateData} :
    ∀ {outcomes : List (Except DecisionError Settled)} {answers : List Value},
      outcomes.mapM (Fvapi.Store.DevRuntime.renderOutcome hash values) = .ok answers →
        answers.map (CrashRuns.halted m) = outcomes.map
          (lost (if m.currentAttempted then .indeterminate else .knownNotCommitted))
  | [], _, ran => by cases ran; rfl
  | outcome :: rest, _, ran => by
    rw [List.mapM_cons] at ran
    obtain ⟨value, one, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
    obtain ⟨others, more, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
    cases ran
    rw [List.map_cons, List.map_cons, rendered_lost more]
    refine congrArg (· :: _) ?_
    unfold Fvapi.Store.DevRuntime.renderOutcome DevRender.outcome at one
    cases outcome with
    | error e =>
      cases one
      unfold CrashRuns.halted
      exact ite_eq_left (by
        unfold present
        rw [FvapiProof.Store.StartupProject.member_object]
        rfl)
    | ok settled =>
      dsimp only at one
      split at one
      · next result is =>
        cases one
        obtain ⟨inner, _, rfl⟩ := FvapiProof.Store.TierB.map_eq_ok is
        unfold CrashRuns.halted
        exact ite_eq_right (by
          unfold present
          rw [FvapiProof.Store.StartupProject.member_object]
          simp)
      · cases one

/-- What the answers' items tell where the run has failed. -/
theorem Told.halted (told : Told hash h taken root data prepared ev outcomes queue)
    (front : taken <+: h.state.queue.waiting)
    (attempted : m.currentAttempted = heard.any fun call => selects call.1) :
    ((arrayAt (field ev.header "result") "settled").map fun item =>
      CrashRuns.halted m (field item "result")) = prepared.outcomes.map (lost (stopping heard)) :=
        by
  rw [told.answers.header, read_settled, List.map_map]
  have item : (fun item => CrashRuns.halted m (field item "result")) ∘
      (fun (ticket, outcome) => Value.object [("ticket", .str ticket), ("result", outcome)]) =
        CrashRuns.halted m ∘ Prod.snd := by
    funext ⟨ticket, outcome⟩
    show CrashRuns.halted m (field (Value.object _) "result") = _
    unfold field
    rw [FvapiProof.Store.StartupProject.member_object]
    rfl
  rw [item, ← List.map_map, List.map_snd_zip, rendered_lost told.renders, attempted]
  · rfl
  · rw [List.length_map, settle_long (told.settles front)]
    exact Nat.le_refl _

/-- Every one of these tells an error. -/
theorem lost_halts (outcomes : List (Except DecisionError Settled)) :
    ∀ outcome ∈ outcomes.map (lost (stopping heard)), Halts (stopped heard) outcome := by
  intro outcome inside
  obtain ⟨decided, _, rfl⟩ := List.mem_map.mp inside
  cases decided with
  | error e =>
    exact ⟨_, by unfold lost; rw [FvapiProof.Store.StartupProject.member_object]; rfl,
      fun tag => absurd tag (decision_own e)⟩
  | ok =>
    unfold stopped stopping
    split
    · exact stopped_halts .indeterminate
    · exact stopped_halts .knownNotCommitted

/-- A call that gives a file the name CURRENT brings no id. -/
theorem selects_other {call : FvapiSpec.StoreNative.Call} (is : selects call = true) (size : Nat) :
    call ≠ .random size := by
  rintro rfl
  cases is

theorem drain_alone {pending : Deferred} (is : pending.request = drainRequest) : Alone pending := by
  unfold Alone
  rw [is]
  exact ⟨by decide, fun is => absurd is.1 (by decide)⟩

/-- A batch's lock is the store's. -/
theorem latched_batch {I : Disk → Prop} {t : List Open} {inode : Nat} (at' : At I m k t)
    (latch : ∃ o ∈ t, o.latched = true ∧ o.inode = inode)
      (lets' : m.program.all CrashLock.lets = true)
    (attempted : m.currentAttempted = heard.any fun call => selects call.1) :
    Batch inode heard m k := by
  obtain ⟨o, inside, latched, is⟩ := latch
  exact ⟨lets', ⟨_, List.mem_of_find?_eq_some (at'.table.held o inside),
    (at'.table.latched inside latched).2, is⟩, attempted⟩

end Runs

/-! How a run goes on. -/

section Phases

variable {heard : List (FvapiSpec.StoreNative.Call × Reply)} {k kernel : Kernel}
    {m : MachineOf Held}
  {state : Native.State} {out : ModelOps.SegmentOf Held} {root next : SealedRoot}
  {data : CandidateData} {prepared : DemandBatch} {ev : Evaluated} {outcomes : List Value}
  {queue : QueueState} {evaluation : Evaluation} {program : EntropyDemand (Except Trap Evaluated)}

/-- The state that a run leaves as it ends. -/
theorem final_leaves {left : Native.State} {poisoned : Bool} (ready : Ready hash settings h)
    (steady : Steady settings.root m) (target : ev.target = saveState left)
    (rooted : left.root = some root) (config : left.config = some h.config)
    (founder : left.founder = h.state.founder) (opened : left.opened = true)
    (is : left.poisoned = poisoned) (n : Nat) (r : Option SealedRoot) :
    Leaves h root left.staged left.queue poisoned m
      { restoreState { ev.target with
          config := Fvapi.Store.DevRuntime.ModelOps.spentConfig ev.target m } (some m) with
            transferNext := n
            replaced := r } := by
  refine ⟨?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_, rfl, rfl⟩
  · show ev.target.root = _; rw [target]; exact rooted
  · show ev.target.staged = _; rw [target]; rfl
  · show ev.target.queue = _; rw [target]; rfl
  · show ev.target.poisoned = _; rw [target]; exact is
  · exact spent_same steady ready.own (by rw [target]; exact config)
  · show ev.target.founder = _; rw [target]; exact founder
  · show ev.target.opened = _; rw [target]; exact opened

/-- All is written, the answers are told. -/
theorem rested_done {goal : Option SealedRoot} (ready : Ready hash settings h)
    (front : taken <+: h.state.queue.waiting)
    (told : Told hash h taken root data prepared ev outcomes queue)
    (cast : Cast hash h taken heard prepared) (fair : Fair settings.root heard m)
    (calm : ∀ call ∈ heard, fatal call.1 call.2 = false)
    (which : root = h.root ∧ (heard.any fun call => selects call.1) = false ∧
        Same h prepared data ∨
      New hash h root prepared ∧ data = root.data ∧
        (heard.any fun call => selects call.1) = true ∧ goal = some root)
    (rested : Rested h root m k) (flow : Flow hash state (evaluated h taken ev) m out) :
    Draining hash settings h taken goal heard k (tells state out) := by
  have took := acquired_other (pending := evaluated h taken ev) (m := m)
    (by show textAt drainRequest "op" ∉ _; decide)
  have is := ends_flow fair.steady rested.program took rfl flow
  subst is
  exact .done calm fair.steady (told.settles front) told.grows which cast told.renders rested
    (final_leaves ready fair.steady told.target rfl ready.configured rfl ready.opened ready.clean _
      _)

/-- It fails with its answers known. -/
theorem failed_stops {goal : Option SealedRoot} (ready : Ready hash settings h)
    (front : taken <+: h.state.queue.waiting) (over : Over h.state state)
    (told : Told hash h taken root data prepared ev outcomes queue)
    (cast : Cast hash h taken heard prepared)
    (aims : (heard.any fun call => selects call.1) = true →
      (goal.map fun root => toState root.state) = some (toState prepared.state)) {I : Disk → Prop}
    (wide : ∀ p, I p → ∃ picks, Stands h.honest h.site picks p)
    (failed : Failed settings.root I (some h.site.lock.id) heard m k state (evaluated h taken ev)
      out) : Draining hash settings h taken goal heard k (tells state out) := by
  obtain ⟨steady, idle, excused, ⟨t, at', _, latch⟩, attempted, failure, response, failedIs, rfl⟩ :=
    failed
  obtain ⟨queue', settles, is⟩ := drain_told idle told.op (over.root.trans ready.rooted) failedIs
  have settles : settleTickets state.queue (state.queue.waiting.take
      (taken.map PendingTicket.id).length) ((arrayAt (field ev.header "result") "settled").map
        fun item => CrashRuns.halted m (field item "result"))
          (DevReply.terminalCharge h.root.state) = .ok queue' := settles
  rw [over.queue, taken_front front, told.halted front (attempted rfl)] at settles
  obtain ⟨picks, stands⟩ := wide _ at'.holds
  refine .stops aims excused steady settles told.grows cast ⟨at'.whole, stands, at'.table⟩
    (latch _ rfl) ?_
  show Leaves h h.root data queue' true m response.state
  rw [is]
  refine ⟨over.root.trans ready.rooted, ?_, rfl, rfl, rfl, ?_, over.founder,
    over.opened.trans ready.opened, rfl, over.transfer ready.transfer⟩
  · show ev.target.staged = _; rw [told.target]; rfl
  · exact spent_same steady ready.own (by
      show ev.target.config = _; rw [told.target]; exact ready.configured)

/-- What the evaluation goes on with: its program, or the one behind the fact just drawn. -/
inductive Reads (m : MachineOf Held) (evaluation : Evaluation) :
    EntropyDemand (Except Trap Evaluated) → Prop
  | first : evaluation.issued = false → Reads m evaluation evaluation.program
  | told {command : Option Nat} {resume : Entropy → EntropyDemand (Except Trap Evaluated)}
      {fact : Entropy} : evaluation.issued = true → evaluation.program = .next command resume →
      m.lastFact = some fact → Reads m evaluation (resume fact)

theorem reads_next {command : Option Nat} {resume : Entropy → EntropyDemand (Except Trap Evaluated)}
    (reads : Reads m evaluation (.next command resume)) :
    ModelOps.advanceEvaluation (drainPending h taken (some evaluation)) m =
      .ok (drainPending h taken (some { evaluation with
        program := .next command resume, issued := true, command }),
          { m with program := [.getRandom evaluation.purpose] }, true) := by
  generalize is : EntropyDemand.next command resume = program at reads
  unfold ModelOps.advanceEvaluation
  cases reads with
  | first fresh => simp only [drainPending, fresh, ← is]; rfl
  | told issued own fact =>
    simp only [drainPending, issued, own, fact]
    show (Except.bind (Except.ok _) _ : Except Trap _) = _
    simp only [Except.bind, ← is]
    rfl

theorem reads_done {result : Except Trap Evaluated} (reads : Reads m evaluation (.done result)) :
    ModelOps.advanceEvaluation (drainPending h taken (some evaluation)) m =
      result.bind fun ev => match ev.publication with
        | none => .ok (evaluated h taken ev, m, false)
        | some publication => match ev.target.root with
          | none => .error (.capability "model_demand_root")
          | some installed => .ok (evaluated h taken ev, Fvapi.Store.ModelWriter.publication m
              publication.mode publication.before installed publication.tickets publication.unkeyed,
                true) := by
  generalize is : EntropyDemand.done result = program at reads
  unfold ModelOps.advanceEvaluation
  cases reads with
  | first fresh =>
    simp only [drainPending, fresh, ← is]
    cases result with
    | error => rfl
    | ok ev =>
      obtain ⟨⟨_, root, _, _, _, _, _, _, _⟩, _, publication⟩ := ev
      cases publication with
      | none => rfl
      | some => cases root <;> rfl
  | told issued own fact =>
    simp only [drainPending, issued, own, fact]
    show (Except.bind (Except.ok _) _ : Except Trap _) = _
    simp only [Except.bind, ← is]
    cases result with
    | error => rfl
    | ok ev =>
      obtain ⟨⟨_, root, _, _, _, _, _, _, _⟩, _, publication⟩ := ev
      cases publication with
      | none => rfl
      | some => cases root <;> rfl

theorem makes_hears (ready : Ready hash settings h) (front : taken <+: h.state.queue.waiting)
    (over : Over h.state state) (made : New hash h next prepared)
    (told : Told hash h taken next next.data prepared ev outcomes queue)
    (cast : Cast hash h taken heard prepared)
    (apart : ∀ m, out = .paused (evaluated h taken ev) m → Apart hash heard m)
    (none' : (heard.any fun call => selects call.1) = false)
    (hears : Hears hash settings.root (Mine h.site.found) (Before h)
      (Nears (hash := hash) (sick := True) (ask := Swaps h.site.found) (Good (Before h))
        (Swapped hash h next))
        (some h.site.lock.id) heard m k state (evaluated h taken ev) out) :
    Draining hash settings h taken (some next) heard k (tells state out) := by
  cases hears with
  | waits head stage is =>
    have here := apart _ is
    subst is
    exact .makes rfl rfl none' made told cast here
      ⟨over.waits (stage.idle head) rfl, ⟨_, _, _, _, _, head⟩, stage⟩
  | reached inner fair calm batch near flow =>
    obtain ⟨m2, is, asked⟩ := near_asked over rfl fair calm batch near flow
    exact .asks rfl (by rw [is]; rfl) none' made told cast asked
  | failed failed =>
    exact failed_stops ready front over told cast (fun some' => by rw [none'] at some'; cases some')
      (fun _ stands => ⟨_, stands⟩) failed

theorem swaps_hears (ready : Ready hash settings h) (front : taken <+: h.state.queue.waiting)
    (over : Over h.state state) (made : New hash h next prepared)
    (told : Told hash h taken next next.data prepared ev outcomes queue)
    (cast : Cast hash h taken heard prepared)
    (some' : (heard.any fun call => selects call.1) = true)
    (hears : Hears hash settings.root (Mine h.site.found) (Behind h next) (Rested h next)
      (some h.site.lock.id) heard m k state (evaluated h taken ev) out) :
    Draining hash settings h taken (some next) heard k (tells state out) := by
  cases hears with
  | waits head stage is =>
    subst is
    exact .swaps rfl rfl some' made told cast
      ⟨over.waits (stage.idle head) rfl, ⟨_, _, _, _, _, head⟩, stage⟩
  | reached inner fair calm batch rested flow =>
    exact rested_done ready front told cast fair calm (.inr ⟨made, rfl, some', rfl⟩) rested flow
  | failed failed =>
    refine failed_stops ready front over told cast
      (fun _ => congrArg (fun state => some (toState state)) made.state) (fun _ behind => ?_) failed
    cases behind with
    | old stands => exact ⟨_, stands⟩
    | both stands => exact ⟨_, stands⟩
    | new stands => exact ⟨_, stands⟩

theorem publication_fair {mode : NamespaceMode} {before after : SealedRoot} {tickets : List String}
    {unkeyed : List Nat} {record : Fvapi.Store.Bytes}
    (stored : after.data.observe (objectKey (.record after.reference)) = .bytes record)
    (steady : Steady settings.root m) : Fair settings.root heard
      (Fvapi.Store.ModelWriter.publication m mode before after tickets unkeyed) where
  steady := ⟨steady.root, steady.unseen, rfl, steady.ids, steady.cursors, steady.temporaries,
    steady.instances, steady.untaped⟩
  first := rfl
  whole := rfl
  shapely := ⟨shaped_publication _ stored, fun is => by cases is⟩

/-- A run whose program is over: it draws again, publishes, or refuses. -/
theorem goes_on (shape : HashShape hash) (ready : Ready hash settings h) (some' : taken ≠ [])
    (front : taken <+: h.state.queue.waiting) (over : Over h.state state)
    (ids : evaluation.purpose = .ids) (reads : Reads m evaluation program) {tape : List Entropy}
    (rolled : Rolled hash h taken tape program) (sofar : Sofar 0 [] heard (tape.map toEntropy))
    (excused : Excused heard) (none' : (heard.any fun call => selects call.1) = false)
    (calm : ∀ call ∈ heard, fatal call.1 call.2 = false) (fair : Fair settings.root heard m)
    (batch : Batch h.site.lock.id heard m h.kernel) (ended : m.program = []) (free : Free m)
    (idle : m.installed = false) (fresh : m.retries = 0)
    (at' : At (Before h) m h.kernel h.table) (alive : Alive h.kernel)
    (flow : Flow hash state (drainPending h taken (some evaluation)) m out) :
    ∃ goal, Draining hash settings h taken goal heard h.kernel (tells state out) := by
  have took := acquired_other (pending := drainPending h taken (some evaluation)) (m := m)
    (by show textAt drainRequest "op" ∉ _; decide)
  rcases over_flow fair.steady ended flow with ⟨_, other, _⟩ | ⟨_, same, rest⟩
  · rw [took] at other
    cases other
  rw [took] at same
  cases same
  cases program with
  | next command resume =>
    have advanced := reads_next (h := h) (taken := taken) reads
    rcases rest with ⟨_, _, went, flow⟩ | ⟨_, _, went, _⟩
    · rw [advanced] at went
      cases went
      have keeps : Keeps hash True Drawn (Good (Before h)) (Drew h)
          { m with program := [.getRandom evaluation.purpose] } h.kernel :=
        CrashDemand.demand_keeps (t := h.table) (at'.same rfl)
          ⟨free.first, free.drawing, free.single⟩ (.inl trivial) rfl
          fun m' fact same free' _ over' at2 told known _ =>
            .reach ⟨over', free',
              (core_of same MachineOf.installed fun _ => rfl).trans idle, rfl, at2,
              fact, told, by
                cases fact with
                | candidate id => exact known id rfl
                | unavailable => trivial⟩
      have fair' : Fair settings.root heard
          { m with program := [.getRandom evaluation.purpose] } :=
        ⟨fair.steady.program _, fair.first, fair.whole, ⟨⟨trivial, fun is => is.elim, trivial⟩,
          fun on => absurd (idle.symm.trans on) (by decide)⟩⟩
      have batch' : Batch h.site.lock.id heard
          { m with program := [.getRandom evaluation.purpose] } h.kernel :=
        ⟨rfl, batch.lock, batch.attempted⟩
      obtain ⟨b, inner, asking⟩ := draft_start (hash := hash) fair'.steady (by rw [ids])
        free.first free.drawing fresh
      obtain ⟨id, n, role, head⟩ := asking.program
      have is := flow_waits inner head flow
      subst is
      have stage : Stage hash settings.root Drawn (Before h) (Drew h) (some h.site.lock.id) heard b
          h.kernel := .going (inner.fair fair') calm (fun inode is => by
            cases is
            exact batch'.inner fair'.steady inner) (keeps_inner Drew.program keeps inner)
      exact ⟨none, .draws (evaluation := { evaluation with
          program := .next command resume, issued := true, command }) rfl rfl none' excused rfl rfl
        ids rolled sofar asking ⟨over.waits (stage.idle head) rfl, ⟨_, _, _, _, _, head⟩, stage⟩⟩
    · rw [advanced] at went
      cases went
  | done result =>
    have advanced := reads_done (h := h) (taken := taken) reads
    cases result with
    | error trap =>
      rcases rest with ⟨_, _, went, _⟩ | ⟨_, _, went, _⟩ <;>
      · rw [advanced] at went
        cases went
    | ok ev =>
    simp only [Except.bind] at advanced
    obtain ⟨prepared, decided, leaf⟩ := evaluation_leaf shape ready.rooted ready.clean
      ready.installed ready.backed ready.founder ready.staged
        ⟨ready.clock, by rw [ready.own.ids]; exact tapeValid_nil⟩ (by simpa using some')
          ⟨ready.clock, rolled.valid⟩ rolled.runs
    have cast : Cast hash h taken heard prepared := ⟨tape, rolled.valid, sofar.over, decided⟩
    cases leaf with
    | refused answers target publication =>
      simp only [publication] at advanced
      rcases rest with ⟨_, _, went, _⟩ | ⟨_, _, went, is⟩
      · rw [advanced] at went
        cases went
      · rw [advanced] at went
        cases went
        subst is
        have settled := answers.settled
        rw [taken_front front, refused_lost,
          show CommitStatus.knownNotCommitted = stopping heard by unfold stopping; rw [none']; rfl]
            at settled
        exact ⟨none, .stops (data := h.state.staged)
          (fun some' => by rw [none'] at some'; cases some') excused fair.steady settled
            (dataGrows_refl _) cast at' ready.desk.latch (final_leaves ready fair.steady target
              ready.rooted ready.configured rfl ready.opened rfl _ _)⟩
    | @same outcomes queue released renders answers grows operation target publication =>
      have rooted : ev.target.root = some h.root := by rw [target]; rfl
      simp only [publication, rooted] at advanced
      rcases rest with ⟨_, _, went, flow⟩ | ⟨_, _, went, _⟩
      · rw [advanced] at went
        cases went
        obtain ⟨record, stored, _⟩ := generation_stored ready.installed.live
        have fair' := publication_fair (heard := heard) (mode := h.config.filesystem)
          (before := h.root) (tickets := released) (unkeyed := []) stored fair.steady
        obtain ⟨_, program, silent⟩ := publication_same (m := m) (mode := h.config.filesystem)
          (before := h.root) (after := h.root) (tickets := released) (unkeyed := []) rfl
        obtain ⟨b, inner, over'⟩ := silent_inner (hash := hash) fair'.steady silent program
        have last := keeps_over (keeps_inner (fun is => is.program) (answers_keeps
          (found := h.site.found) (mode := h.config.filesystem) (before := h.root)
            (tickets := released) (unkeyed := []) at' rfl (trivial : True)) inner) over'
        exact ⟨none, rested_done ready front ⟨renders, answers, grows, target⟩ cast
          (inner.fair fair') calm (.inl ⟨rfl, none', operation, rfl⟩) ⟨last.program, last.honest,
            last.at'.whole, ⟨h.inode, last.at'.holds⟩, last.at'.table⟩ (flow.inner inner)⟩
      · rw [advanced] at went
        cases went
    | @sealed outcomes queue installed released renders answers grows kept stateNew target
        publication inv backed rootGrows founder other brings follows fits =>
      have rooted : ev.target.root = some installed := by rw [target]; rfl
      simp only [publication, rooted] at advanced
      rcases rest with ⟨_, _, went, flow⟩ | ⟨_, _, went, _⟩
      · rw [advanced] at went
        cases went
        obtain ⟨record, stored, keyNamed⟩ := generation_stored inv.live
        have named : ∀ item ∈ installed.data.cacheFor (installed.fresh.filter fun key =>
            key != objectKey (.record installed.reference)), CrashObjects.Named item.key :=
          brought_named inv.live brings
        have fair' := publication_fair (heard := heard) (mode := h.config.filesystem)
          (before := h.root) (tickets := released) (unkeyed := []) stored fair.steady
        obtain ⟨b, c, id, n, role, rest, inner, program, calls⟩ := writes_first (hash := hash)
          fair'.steady named (publication_other (m := m) (mode := h.config.filesystem)
            (before := h.root) (tickets := released) (unkeyed := []) other stored)
        refine ⟨some installed, makes_hears ready front over
          ⟨stateNew, kept, inv, backed, rootGrows, founder, other, brings, follows, fits⟩
            ⟨renders, answers, grows, target⟩ cast (fun m1 is => ?_) none'
              (begins fair' calm (fun inode is => by
                cases is
                exact latched_batch (start_at at' _).1 ready.desk.latch
                  (CrashLock.lets_publication _ stored) none'.symm) alive ?_
                    (by
                      show List.contains _ (textAt ev.header "op") = _
                      rw [answers.header, drained_op]
                      rfl) flow)⟩
        · rw [flow_waits inner program flow] at is
          cases is
          exact .inr fun libc asks => asks_calm program calls asks
        · refine (publication_keeps ready.sound (fun other is => by
            rw [List.mem_singleton.mp is]
            exact closure_named ready.installed.live) (closure_named inv.live) ready.desk at'
              ready.medium other stored named keyNamed
                (published_covers ready.installed.live inv.live rootGrows.1 brings stored h.inode)
                  trivial).then ?_
          intro m2 k2 near
          refine .reach ⟨near.here, near.head, near.calm, fun m3 k3 turn => ?_⟩
          obtain ⟨same, renames⟩ := near.next m3 k3 turn
          refine ⟨same, renames.here, renames.head, renames.going, renames.asks, renames.served,
            fun m4 k4 turn => ?_⟩
          exact (renames.next m4 k4 turn).then fun m5 k5 ended =>
            .reach ⟨ended.program, ended.honest, ended.at'⟩
      · rw [advanced] at went
        cases went

/-- An answered draw is an excuse, a close leaves the one from before. -/
theorem drawn_excused {call : FvapiSpec.StoreNative.Call} {reply : Reply} (excused : Excused heard)
    (asked : Drawn k call) (inside : kernel ∈ after k call reply) :
    Excused ((call, reply) :: heard) := by
  rcases asked with ⟨size, rfl⟩ | ⟨file, rfl⟩
  · refine excused_refused _ ?_
    cases reply <;> first | rfl | cases inside
  · exact excused.close file reply

/-- The kernel has answered a draw's call: the next one, or the evaluation goes on with the fact. -/
theorem draws_on (shape : HashShape hash) (ready : Ready hash settings h) (some' : taken ≠ [])
    (front : taken <+: h.state.queue.waiting) (first : Alive h.kernel) (over : Over h.state state)
    {command : Option Nat} {resume : Entropy → EntropyDemand (Except Trap Evaluated)}
    {tape : List Entropy} {tries : Nat} {got : FvapiSpec.Store.Bytes} {libc : Files.Call}
    {reply : Files.Reply} {m' : MachineOf Held}
    (none' : (heard.any fun call => selects call.1) = false) (excused : Excused heard)
    (program : evaluation.program = .next command resume) (issued : evaluation.issued = true)
    (ids : evaluation.purpose = .ids) (rolled : Rolled hash h taken tape evaluation.program)
    (sofar : Sofar tries got heard (tape.map toEntropy)) (asking : Asking m tries got)
    (stage : Stage hash settings.root Drawn (Before h) (Drew h) (some h.site.lock.id) heard m k)
    (answer : Heard hash m k libc reply m' kernel)
    (flow : Flow hash state (drainPending h taken (some evaluation)) m' out) :
    ∃ goal, Draining hash settings h taken goal ((callOf libc, replyOf reply) :: heard) kernel
      (tells state out) := by
  obtain ⟨id, n, role, head⟩ := asking.program
  cases stage with
  | cleaning _ cleaning _ _ =>
    have failed := cleaning.first
    rw [asking.draft.first] at failed
    cases failed
  | going fair calm batch keeps =>
  have next := keeps.next fun is => by
    rw [is.program] at head
    cases head
  obtain ⟨t, at1⟩ := next.2.1
  have fine := next.2.2.1 libc answer.asks
  have keeps' := next.2.2.2.2 _ _ (answer.turn fair.steady.going (.inl trivial))
  have fair' := fair.answer answer
  have batch' := (batch _ rfl).hears fair at1 answer fun is => by
    rw [fine.calm] at is
    cases is
  obtain ⟨size, answered⟩ := asking_heard fair.steady asking answer
  have calm' : ∀ call ∈ (callOf libc, replyOf reply) :: heard, fatal call.1 call.2 = false := by
    intro call inside
    rcases List.mem_cons.mp inside with rfl | inside
    · rw [size]
      rfl
    · exact calm call inside
  have none'' : (((callOf libc, replyOf reply) :: heard).any fun call => selects call.1) =
      false := by
    rw [List.any_cons, none', fine.calm]
    rfl
  have excused' := drawn_excused excused fine.asked answer.inside
  cases answered.comes (hash := hash) fair'.steady with
  | waits inner asking' onward =>
    obtain ⟨id, n, role, head'⟩ := asking'.program
    have is := flow_waits inner head' flow
    subst is
    have stage : Stage hash settings.root Drawn (Before h) (Drew h) (some h.site.lock.id)
        ((callOf libc, replyOf reply) :: heard) _ kernel := .going (inner.fair fair') calm'
      (fun inode is => by
        cases is
        exact batch'.inner fair'.steady inner) (keeps_inner Drew.program keeps' inner)
    have sofar' := sofar.one onward
    rw [List.append_nil, ← size] at sofar'
    exact ⟨none, .draws rfl rfl none'' excused' program issued ids rolled sofar' asking'
      ⟨over.waits (stage.idle head') rfl, ⟨_, _, _, _, _, head'⟩, stage⟩⟩
  | @over b fact inner ended last retries onward =>
    obtain ⟨-, free, idle, same, at', _, told, valid⟩ :=
      keeps_over (keeps_inner Drew.program keeps' inner) ended
    rw [last] at told
    cases told
    subst same
    have sofar' := sofar.one onward
    rw [← size, show tape.map toEntropy ++ [toEntropy fact] = (tape ++ [fact]).map toEntropy by
      rw [List.map_append]; rfl] at sofar'
    rw [program] at rolled
    exact goes_on shape ready some' front over ids (.told issued program last) (rolled.one valid)
      sofar' excused' none'' calm' (inner.fair fair') (batch'.inner fair'.steady inner) ended free
        idle retries at' first (flow.inner inner)

/-- A drain's first response: nothing is taken on, or it is under way. -/
theorem draining_first (shape : HashShape hash) (ready : Ready hash settings h)
    (alive : Alive h.kernel)
    (ran : driven hash settings h.state (Fvapi.Store.Session.framed "drain" []) = .ok response) :
    drainPrefix h.config.limits h.state.queue = [] ∧
        response = ⟨h.state, .value (DevRender.ok "drain" (.object [("settled", .arr []),
          ("snapshot", DevRender.summary h.root.state)])) []⟩ ∨
      ∃ taken goal, taken ≠ [] ∧ taken <+: h.selection ∧
        Draining hash settings h taken goal [] h.kernel response := by
  rcases driven_drains ready ran with nothing | ⟨taken, some', within, ran⟩
  · exact .inl nothing
  obtain ⟨out, flow, is⟩ := resume_flow rfl ran
  subst is
  have started := start_at ready.at' []
  obtain ⟨goal, draining⟩ := goes_on (m := Fvapi.Store.ModelWriter.evaluation h.machine) shape ready
    some' (within.trans (selection_front h)) (over_refl _) rfl (.first rfl) (tape :=
      []) ⟨tapeValid_nil, fun _ => rfl⟩ sofar_nil
      excused_nil rfl (fun _ inside => by cases inside) ⟨⟨ready.steady.root, ready.steady.unseen,
        rfl, ready.steady.ids, ready.steady.cursors, ready.steady.temporaries,
          ready.steady.instances, ready.steady.untaped⟩, rfl, rfl, ⟨trivial, fun is => by cases is⟩⟩
            (latched_batch started.1 ready.desk.latch rfl rfl) rfl started.2 rfl rfl started.1
              alive flow
  exact .inr ⟨taken, goal, some', within, draining⟩

/-- Each later one. -/
theorem draining_next (shape : HashShape hash) {before : Native.Response} {stopped : Native.State}
    {w : Native.Waiting} {reply : Files.Reply} (ready : Ready hash settings h) (some' : taken ≠ [])
    (front : taken <+: h.state.queue.waiting) (first : Alive h.kernel) (alive : Alive k)
    {goal : Option SealedRoot} (draining : Draining hash settings h taken goal heard k before)
    (pending : before.state.pending.isSome = true)
    (run : @Native.waiting (Held.world hash) before.state = .ok (some (stopped, w)))
    (inside : kernel ∈ after k (callOf w.request) (replyOf reply))
    (ran : @Native.answered (Held.world hash) (Engine.host settings)
      Engine.fixtures stopped w reply =
        .ok response) :
    ∃ goal', (goal ≠ none → goal' = goal) ∧ Draining hash settings h taken goal'
      ((callOf w.request, replyOf reply) :: heard) kernel response := by
  cases draining with
  | draws none'' _ none' excused program issued ids rolled sofar asking paused =>
    obtain ⟨rfl, m', out, answer, flow, rfl⟩ := hears_flow paused.waits (drain_alone rfl) run inside
      ran
    obtain ⟨goal', draining⟩ := draws_on shape ready some' front first paused.waits.over none'
      excused program issued ids rolled sofar asking paused.stage answer flow
    exact ⟨goal', fun other => absurd none'' other, draining⟩
  | makes is _ none' made told cast apart paused =>
    have asks := (paused.asks run).2
    have behind : ∃ call ∈ (callOf w.request, replyOf reply) :: heard,
        ∀ size, call.1 ≠ .random size :=
      apart.elim (fun ⟨call, inside, other⟩ => ⟨call, List.mem_cons_of_mem _ inside, other⟩)
        fun calm => ⟨_, List.mem_cons_self, calm _ asks⟩
    obtain ⟨over, _, _, hears, rfl⟩ := paused.hears (drain_alone rfl) alive Nears.before
      (by rw [told.op]; rfl) run inside ran
    refine ⟨_, fun _ => is.symm, makes_hears ready front over made told
      (cast.more (apart.imp_right fun calm => calm _ asks)) (fun _ _ => .inl behind) ?_ hears⟩
    rw [List.any_cons, none', (paused.fine Nears.before run).1.calm]
    rfl
  | asks is _ _ made told cast asked =>
    obtain ⟨over, _, _, hears, rfl⟩ := asked.hears (drain_alone rfl) alive
      (fun _ _ _ swaps => swaps.2) Rested.before (by rw [told.op]; rfl) run inside ran
    refine ⟨_, fun _ => is.symm, swaps_hears ready front over made told
      (cast.more (.inr (selects_other (asked.fine run).1))) ?_ hears⟩
    rw [List.any_cons, (asked.fine run).1]
    rfl
  | swaps is _ some' made told cast paused =>
    obtain ⟨over, _, _, hears, rfl⟩ := paused.hears (drain_alone rfl) alive Rested.before
      (by rw [told.op]; rfl) run inside ran
    obtain ⟨call, inside', selects'⟩ := List.any_eq_true.mp some'
    refine ⟨_, fun _ => is.symm, swaps_hears ready front over made told
      (cast.more (.inl ⟨call, inside', selects_other selects'⟩)) ?_ hears⟩
    rw [List.any_cons, some', Bool.or_true]
  | done _ _ _ _ _ _ _ _ leaves => rw [leaves.pending] at pending; cases pending
  | stops _ _ _ _ _ _ _ _ leaves => rw [leaves.pending] at pending; cases pending

end Phases

end FvapiProof.Store.CrashDrains
