import FvapiProof.Store.CrashGenesis
import FvapiProof.Store.CrashSteps
import FvapiSelf.StoreNative

open private Fvapi.Store.ModelIO.action from Fvapi.Store.ModelIO
open private Fvapi.Store.DevRuntime.ModelOps.spentConfig from Fvapi.Store.DevModel
open private Fvapi.Store.Session.framed from Fvapi.Store.Session
open private Fvapi.Store.DevRuntime.validateTransport Fvapi.Store.DevRuntime.checked
  Fvapi.Store.DevRuntime.initSchema Fvapi.Store.DevRuntime.initStore from Fvapi.Store.DevRuntime

/-! U4B, B5: a run of the engine on a machine whose storage works (contract
`docs/contracts/U4B-native.md` § 4). `Gets`: whatever the kernel answers, its program comes to what
it is for; `gets_ends`: so the run is told an end, every answer on the way taken (`Ends`). -/
namespace FvapiProof.Store.CrashEnds

open Fvapi.Json Fvapi.Store Fvapi.Store.ModelIO Fvapi.Sys Fvapi.Store.DevRuntime
open FvapiSpec.StoreNative (Kernel Reply Healthy after)
open FvapiSpec.StoreHistory
open FvapiRef.Store.NativeCalls
open FvapiProof.Store.CrashTurn FvapiProof.Store.CrashAnswer FvapiProof.Store.CrashDriver
  FvapiProof.Store.CrashFlow FvapiProof.Store.CrashStage FvapiProof.Store.CrashRuns

/-! The program. -/

section Gets

variable (hash : Hash)

/-- It gets to `done`. Beside `Keeps` this asks nothing of the calls themselves ⇒ it reaches past
the one that gives CURRENT its name. -/
inductive Gets (done : MachineOf Held → Kernel → Prop) : MachineOf Held → Kernel → Prop
  | reach {m : MachineOf Held} {k : Kernel} : done m k → Gets done m k
  | on {m : MachineOf Held} {k : Kernel} : Going hash m → (∃ t, CrashTable.Table m k t) →
      Works hash False m k → (∀ m' k', Turn hash False m k m' k' → Gets done m' k') → Gets done m k

variable {hash} {ask : Kernel → FvapiSpec.StoreNative.Call → Prop} {I : CrashMoves.Disk → Prop}
  {done more behind : MachineOf Held → Kernel → Prop} {m : MachineOf Held} {k : Kernel}
  {root : Files.RootPath}

theorem keeps_gets (keeps : Keeps hash False ask (CrashMoves.Good I) done m k)
    (rest : ∀ m' k', done m' k' → Gets hash more m' k') : Gets hash more m k := by
  induction keeps with
  | reach reached => exact rest _ _ reached
  | on going here _ works _ ih =>
    obtain ⟨t, at'⟩ := here
    exact .on going ⟨t, at'.table⟩ works ih

/-- Over the call that gives CURRENT its name. -/
theorem nears_gets
    (near : Nears (hash := hash) (sick := False) (ask := ask) (CrashMoves.Good I) behind m k)
    (rest : ∀ m' k', behind m' k' → Gets hash done m' k') : Gets hash done m k := by
  obtain ⟨c, tail, head⟩ := near.head
  obtain ⟨t, at'⟩ := near.here
  refine .on (going hash head (by rintro ⟨⟩) (by rintro _ _ _ _ ⟨⟩)) ⟨t, at'.table⟩
    ⟨fun unseen i tail' e head' _ broke => ?_, fun libc asks => absurd asks (near.calm libc)⟩
    fun m1 k1 turn => ?_
  · rw [head] at head'
    cases head'
    obtain ⟨m', ran⟩ := records_run (hash := hash) (m := { m with program := tail })
      (.inr ⟨c, rfl⟩) unseen
    rw [ran] at broke
    cases broke
  · obtain ⟨rfl, renames⟩ := near.next m1 k1 turn
    obtain ⟨t1, at1⟩ := renames.here
    refine .on renames.going ⟨t1, at1.table⟩ ⟨fun _ i tail' e head' other _ => ?_, renames.served⟩
      fun m2 k2 turn => rest _ _ (renames.next _ _ turn)
    obtain ⟨c, id, n, role, tail', is⟩ := renames.head
    rw [is] at head'
    cases head'
    exact absurd rfl (other _ _ _ _)

/-- Between two calls it gets to the next one, or to its end. -/
theorem gets_comes (steady : Steady root m) (gets : Gets hash done m k) :
    ∃ m1, Inner hash m m1 ∧
      (done m1 k ∨ ∃ c id n role rest, m1.program = .execute c id n role :: rest) := by
  induction gets with
  | reach reached => exact ⟨_, .refl _, .inl reached⟩
  | on going table works next ih =>
    rename_i m k
    cases head : m.program with
    | nil => exact absurd head going.left
    | cons i rest =>
      by_cases call : ∃ c id n role, i = .execute c id n role
      · obtain ⟨c, id, n, role, rfl⟩ := call
        exact ⟨m, .refl m, .inr ⟨c, id, n, role, rest, head⟩⟩
      · have other : ∀ c id n role, i ≠ .execute c id n role :=
          fun c id n role is => call ⟨c, id, n, role, is⟩
        cases ran : @Fvapi.Store.ModelIO.action Held (Held.world hash) { m with program := rest }
            i with
        | error e => exact (works.runs steady.unseen i rest e head other ran).elim
        | ok m1 =>
          have turn : Turn hash False m k m1 k := .inner steady.going head other ran
          obtain ⟨m2, inner, comes⟩ := ih m1 k turn (steady.turn turn)
          exact ⟨m2, .step steady.going head other ran inner, comes⟩

end Gets

/-! The driver around it: no trap. -/

section Total

variable {hash : Hash} {settings : Engine.Settings} {root : Files.RootPath}
  {done : MachineOf Held → Kernel → Prop} {m : MachineOf Held} {k : Kernel}
  {state stopped : Native.State} {pending last : Deferred} {out : ModelOps.SegmentOf Held}

/-- Nothing is left to run nor to evaluate. -/
structure Final (pending : Deferred) (m : MachineOf Held) (last : Deferred) : Prop where
  over : m.program = []
  took : ModelOps.acquiredTarget pending m = .ok last
  plain : last.evaluation = none

/-- How the end of the run is told. -/
def final (state : Native.State) (last : Deferred) (m : MachineOf Held) : Native.Response :=
  ⟨{ restoreState { last.target with
      config := Fvapi.Store.DevRuntime.ModelOps.spentConfig last.target m } (some m) with
        transferNext := state.transferNext
        replaced := if m.installed then none else state.replaced }, .value last.header []⟩

theorem normal_same (normal : pending.noNormalHeader = false) :
    { pending with noNormalHeader := false } = pending := by
  cases pending
  cases normal
  rfl

/-- One leg of the run is told, whatever is left of the driver's budget. -/
theorem resume_total (steady : Steady root m) (normal : pending.noNormalHeader = false)
    (plain : ∀ m k, done m k → ∃ last, Final pending m last) (gets : Gets hash done m k) :
    ∃ response, @ModelOps.resume Held (Held.world hash) (Engine.host settings) state pending m =
      .ok response := by
  letI := Held.world hash
  letI := Engine.host settings
  obtain ⟨m1, inner, comes⟩ := gets_comes steady gets
  have steady1 := (inner.told steady).1
  have ran : ∃ out, ModelOps.segment state pending m = .ok out := by
    unfold ModelOps.segment ModelOps.segmentFuel
    rw [normal_same normal, ModelOps.runSegment.eq_2, inner.run]
    rcases comes with reached | ⟨c, id, n, role, rest, head⟩
    · obtain ⟨last, over, took, plain⟩ := plain _ _ reached
      obtain ⟨idle, ran⟩ := run_over (hash := hash) over
      have advanced : ModelOps.advanceEvaluation last m1 = .ok (last, m1, false) := by
        unfold ModelOps.advanceEvaluation
        rw [plain]
        rfl
      rw [ran]
      dsimp only
      rw [idle, took]
      dsimp only
      rw [steady1.going, advanced]
      exact ⟨_, rfl⟩
    · obtain ⟨waiting, ran⟩ := run_waits (hash := hash) head
      rw [ran]
      dsimp only
      rw [waiting]
      exact ⟨_, rfl⟩
  obtain ⟨out, ran⟩ := ran
  unfold ModelOps.resume
  rw [ran]
  cases out with
  | paused pending' m' => exact ⟨_, rfl⟩
  | final r =>
    dsimp only
    rw [normal]
    exact ⟨_, rfl⟩

theorem answered_total (alone : Alone pending) {w : Native.Waiting} {reply : Files.Reply}
    {result : Except RuntimeError (MachineOf Held × Nat)} {first : Native.Response}
    (own : w.pending = pending) (took : Held.take w.machine w.call reply = some result)
    (resumed : @ModelOps.resume Held (Held.world hash) (Engine.host settings) stopped pending
      (@settle Held (Held.world hash) w.machine w.call w.callId w.count w.role result) =
        .ok first) :
    @Native.answered (Held.world hash) (Engine.host settings)
      Engine.fixtures stopped w reply = .ok first :=
        by
  letI := Held.world hash
  letI := Engine.host settings
  letI := Engine.fixtures
  unfold Native.answered
  rw [took, own]
  dsimp only
  rw [resumed]
  show (if first.state.pending.isSome = true then
    (.ok first : Except Trap Native.Response) else finishRun id pending first) = .ok first
  split
  · rfl
  · unfold finishRun
    rw [ite_eq_right alone.2, ite_eq_right alone.1]
    rfl

/-- At a call the leg waits. -/
theorem flow_waits {c : ModelIO.Call} {id n : Nat} {role : String} {rest : List Instruction}
    (head : m.program = .execute c id n role :: rest) (flow : Flow hash state pending m out) :
    out = .paused pending m := by
  obtain ⟨waiting, ran⟩ := run_waits (hash := hash) head
  cases flow with
  | waits went _ =>
    rw [ran] at went
    cases went
    rfl
  | told went _ _ => rw [ran] at went; cases went
  | cleans went _ _ => rw [ran] at went; cases went
  | refused went idle _ _ => rw [ran] at went; cases went; rw [waiting] at idle; cases idle
  | stopped went idle _ _ => rw [ran] at went; cases went; rw [waiting] at idle; cases idle
  | advanced went idle _ _ _ => rw [ran] at went; cases went; rw [waiting] at idle; cases idle
  | over went idle _ _ => rw [ran] at went; cases went; rw [waiting] at idle; cases idle

end Total

/-! The world around the run. -/

section Ends

variable {hash : Hash} {good : FvapiSpec.StoreHistory.World → Prop} {operation : Operation}
    {p : Process}
  {done : MachineOf Held → Kernel → Prop} {m : MachineOf Held} {k : Kernel} {pending : Deferred}

theorem gets_ends (alone : Alone pending) (normal : pending.noNormalHeader = false)
    (plain : ∀ m k, done m k → ∃ last, Final pending m last)
    (ends : ∀ (w : FvapiSpec.StoreHistory.World) (run : Run) (state : Native.State)
      (m : MachineOf Held) (last : Deferred), run.operation = operation → Steady p.settings.root m →
        done m w.kernel → Final pending m last →
        good (w.goes p run (final state last m)))
    (gets : Gets hash done m k) : ∀ {w : FvapiSpec.StoreHistory.World} {run : Run}
      {state : Native.State} {out : ModelOps.SegmentOf Held},
        w.kernel = k → run.operation = operation →
        Fair p.settings.root run.heard m → Flow hash state pending m out →
          Ends hash good (w.goes p run (tells state out)) := by
  letI := Held.world hash
  letI := Engine.host p.settings
  letI := Engine.fixtures
  induction gets with
  | reach reached =>
    intro w run state out kernel own fair flow
    subst kernel
    obtain ⟨last, is⟩ := plain _ _ reached
    obtain rfl := ends_flow fair.steady is.over is.took is.plain flow
    exact .over (ends _ _ _ _ _ own fair.steady reached is)
  | on going table works next ih =>
    rename_i m k
    intro w run state out kernel own fair flow
    subst kernel
    cases head : m.program with
    | nil => exact absurd head going.left
    | cons i rest =>
      by_cases call : ∃ c id n role, i = .execute c id n role
      · obtain ⟨c, id, n, role, rfl⟩ := call
        obtain rfl := flow_waits head flow
        have idle : m.installed = false := Bool.eq_false_iff.mpr fun installed =>
          fair.shapely.last installed (.execute c id n role)
            (by rw [head]; exact List.mem_cons_self)
        have waits := (over_refl state).waits idle normal
        rw [CrashHistory.goes_waits (by rfl)]
        obtain ⟨waiting, run', own'⟩ := waiting_total (hash := hash) (pd := pending) (m := m)
          (s := (tells state (.paused pending m)).state) (by rw [waits.is]; rfl)
            (by rw [waits.is]; rfl) fair.steady going head
        obtain ⟨m0, rest', fault, _, model, _, head', issued, asks⟩ := waiting_run run'
        rw [waits.is] at model
        obtain rfl : m = m0 := Option.some.inj model
        have asked : Asks hash m waiting.request := ⟨_, _, _, _, _, _, _, head', issued, asks⟩
        refine .call rfl rfl run' ((works.served _ asked).resolve_left not_false)
          (fun reply kernel inside healthy => ?_)
          fun reply kernel inside healthy response heard => ?_
        · obtain ⟨t, table⟩ := table
          have table' : CrashTable.Table { m with program := rest' } w.kernel t :=
            table.keeps rfl rfl rfl rfl table.buffers rfl rfl
          obtain ⟨result, took⟩ := take_total (issue_table table' issued) asks inside
          have answer : Heard hash m w.kernel waiting.request reply _ kernel :=
            ⟨⟨_, _, _, _, _, _, _, _, head', issued, asks, took, rfl⟩, inside⟩
          obtain ⟨first, resumed⟩ := resume_total (settings := p.settings)
            (state := { (tells state (.paused pending m)).state with model := none })
            (fair.answer answer).steady normal plain
              (next _ _ (answer.turn fair.steady.going (.inr healthy)))
          exact ⟨first, answered_total alone own' took resumed⟩
        · obtain ⟨is, m', out', answer, flow', rfl⟩ := hears_flow waits alone run' inside heard
          exact ih m' kernel (answer.turn fair.steady.going (.inr healthy)) rfl own
            (fair.answer answer) flow'
      · have other : ∀ c id n role, i ≠ .execute c id n role :=
          fun c id n role is => call ⟨c, id, n, role, is⟩
        cases ran : @Fvapi.Store.ModelIO.action Held (Held.world hash) { m with program := rest }
            i with
        | error e => exact (works.runs fair.steady.unseen i rest e head other ran).elim
        | ok m1 =>
          have inner : Inner hash m m1 := .step fair.steady.going head other ran (.refl m1)
          exact ih m1 w.kernel (.inner fair.steady.going head other ran) rfl own (inner.fair fair)
            (flow.inner inner)

/-- A process's first operation: it is taken on + the run gets to its end. -/
theorem gets_starts (alone : Alone pending) (normal : pending.noNormalHeader = false)
    (plain : ∀ m k, done m k → ∃ last, Final pending m last)
    (ends : ∀ (w : FvapiSpec.StoreHistory.World) (run : Run) (state : Native.State)
      (m : MachineOf Held) (last : Deferred), run.operation = operation → Steady p.settings.root m →
        done m w.kernel → Final pending m last →
        good (w.goes p run (final state last m)))
    {w : FvapiSpec.StoreHistory.World} {state : Native.State} (does : p.does hash operation =
      @ModelOps.resume Held (Held.world hash) (Engine.host p.settings) state pending m)
    (fair : Fair p.settings.root [] m) (gets : Gets hash done m w.kernel) :
    ∃ response, p.does hash operation = .ok response ∧
      Ends hash good (w.starts p operation response) := by
  obtain ⟨response, resumed⟩ := resume_total (settings := p.settings) (state := state) fair.steady
    normal plain gets
  obtain ⟨out, flow, rfl⟩ := resume_flow normal resumed
  exact ⟨_, does.trans resumed, gets_ends alone normal plain ends gets rfl rfl fair flow⟩

end Ends

/-! An open. -/

section Opens

open FvapiSpec.Store.Formats
open FvapiSpec.StoreModel (toLimits toState)
open FvapiSpec.StoreNative (Opens content furnished offered)
open FvapiProof.Store.WriterInstalled (ceilings)
open FvapiProof.Store.CrashOpens FvapiProof.Store.CrashDoors FvapiProof.Store.CrashSuspended
  FvapiProof.Store.CrashShape
open FvapiSpec.StoreHistory (Rests Takes)

variable {hash : Hash}

/-- The reviewed opening has one outcome. -/
theorem opens_once {law : FvapiSpec.Store.Hash} {limits : FvapiSpec.Store.Limits} {root : Nat}
    {image : FvapiSpec.Store.Image} {a b : Except FvapiSpec.Store.ReadError FvapiSpec.Store.State}
    (valid : limits.Valid) (one : Opens law limits root image a)
      (two : Opens law limits root image b) :
    a = b := by
  obtain ⟨_, told⟩ := opens_function law valid root
  exact ((told _ _).mp one).symm.trans ((told _ _).mp two)

/-- What the reviewed opening accepts, the shipped one opens. -/
theorem opens_openable {limits : Limits} {image : FvapiSpec.Store.Image} {root : Nat}
    {state : FvapiSpec.Store.State} (valid : (toLimits limits).Valid)
    (opens : Opens (Convert.hash hash) (toLimits limits) root image (.ok state)) :
    ∃ current, CrashOpening.Openable hash limits image root current := by
  obtain ⟨events, outcome⟩ := opens
  have ran := (FvapiProof.Store.Startup.run_exact
    FvapiProof.Store.StartupExact.reconstruction_exact _ _ _ _ _ valid).mpr outcome
  unfold FvapiProof.Store.Startup.run at ran
  simp only [FvapiProof.Store.Startup.C.hashBack, FvapiProof.Store.Formats.hash_roundtrip_prod,
    FvapiSpec.StoreModel.limitsRoundTrip, Prod.mk.injEq] at ran
  have ran := ran.1
  cases is : startupObserved hash limits
    (FvapiProof.Store.Startup.C.observations (offered root image)) with
  | mk result trace =>
  rw [is] at ran
  cases result with
  | error e => cases ran
  | ok sealed =>
  unfold startupObserved at is
  split at is
  · cases is
  next before =>
  split at is
  · cases is
  next value decoded =>
  have whole : furnished image root = true := by
    cases is' : furnished image root with
    | true => rfl
    | false =>
      simp [FvapiProof.Store.Startup.C.observations, offered, is', Except.mapError] at before
  have decoded : startupCurrent (Convert.sourceBack (content image root ["CURRENT"])) = .ok value :=
    decoded
  cases says : content image root ["CURRENT"] with
  | missing => rw [says] at decoded; cases decoded
  | wrongNode => rw [says] at decoded; cases decoded
  | io => rw [says] at decoded; cases decoded
  | bytes file =>
  rw [says] at decoded
  refine ⟨FvapiSpec.StoreModel.fromBytes file, whole, says, sealed, ?_⟩
  rcases after : Startup.afterCurrent hash limits value (seen image root) with
    ⟨result, visited, checked⟩
  have after' : Startup.afterCurrent hash limits value
    (FvapiProof.Store.Startup.C.observations (offered root image)).objects =
      (result, visited, checked) := after
  rw [after'] at is
  dsimp only at is
  cases result with
  | error e => cases is
  | ok root' =>
    cases is
    refine ⟨visited, ?_⟩
    unfold startup
    have decoded : decodeCurrent (FvapiSpec.StoreModel.fromBytes file) = .ok value := decoded
    rw [decoded]
    dsimp only
    rw [after]

theorem open_alone {settings : Engine.Settings} {limits : Limits} {wall : Nat} :
    Alone (openPending settings limits wall) := by
  show textAt (.obj _) "op" ≠ _ ∧ ¬ (textAt (.obj _) "op" = _ ∧ _)
  constructor
  · decide
  · exact fun is => absurd is.1 (by decide)

/-- A store that the reviewed opening accepts opens with that very state. -/
theorem accepts : FvapiSelf.StoreNative.Accepts := by
  intro hash settings wall w state shape component valid _ _ reached free store named opens
  obtain ⟨parent, holds⟩ := CrashHistory.reachable_holds shape component reached
  have hand := holds.hand
  rw [free] at hand
  obtain ⟨held, unlocked⟩ := hand
  have solid := holds.sure.solid
  have every : (ceilings (toLimits settings.limits)).Valid := ceilings_valid valid
  let limits : Limits :=
    { settings.limits with tailOperations := maxNumber, tailBytes := maxNumber }
  obtain ⟨current, openable⟩ := opens_openable (limits := limits) every opens
  have own := (solid.rooted.live _ named).1
  subst own
  have gets : Gets hash (Finds hash settings.root.name False w.record False w.kernel)
      (openMachine settings.root limits) w.kernel :=
    keeps_gets (opens_keeps solid held unlocked component rfl (fun no => no.elim)
      (.inr ⟨named, current, openable⟩)) fun _ _ found => .reach found
  have took : ∀ {m k}, (found : Finds hash settings.root.name False w.record False w.kernel m k) →
      ∃ last, Final (openPending settings limits wall) m last := by
    rintro m k ⟨sealed, s, inode, t, root, top, opened⟩
    exact ⟨_, opened.program, acquired_opened (by show textAt (.obj _) "op" ∈ _; decide)
      opened.opened rfl, rfl⟩
  let p : Process :=
    { settings
      met := ⟨w.kernel.disk.live, w.record, w.trusted⟩
      session := { state := { config := some (Engine.config settings limits wall) } } }
  suffices ends : ∀ (w' : FvapiSpec.StoreHistory.World) (run : Run) (state' : Native.State)
      (m : MachineOf Held) (last : Deferred), run.operation = .opens wall →
        Steady p.settings.root m →
          Finds hash settings.root.name False w.record False w.kernel m w'.kernel →
            Final (openPending settings limits wall) m last →
              Rests (· = state) (w'.goes p run (final state' last m)) by
    have does : p.does hash (.opens wall) = @ModelOps.resume Held (Held.world hash)
        (Engine.host settings) (born settings limits wall) (openPending settings limits wall)
          (openMachine settings.root limits) := driven_opens hash settings limits wall
    obtain ⟨response, does, ends⟩ := gets_starts open_alone rfl (fun _ _ => took) ends does
      (open_fair _ _) gets
    exact ⟨p, response, rfl, does, ends⟩
  rintro w' ⟨_, before, heard⟩ state' m last rfl steady
    ⟨sealed, s, inode, t, root, top, opened⟩ is
  obtain rfl := Except.ok.inj (is.took.symm.trans (acquired_opened
    (by show textAt (.obj _) "op" ∈ _; decide) opened.opened rfl))
  rw [CrashHistory.goes_adopts (sealed := sealed) (.inl rfl) (by rfl)
    (by exact CrashHistory.well_told _ _) (by rfl)]
  refine ⟨_, sealed.resident, rfl, rfl, congrArg (fun session => session.state.root)
    (CrashRest.rest_is (sealed := sealed) rfl), ?_⟩
  have found := opened.opens (toLimits settings.limits) valid
  rw [← Option.some.inj (named.symm.trans opened.named)] at found
  exact Except.ok.inj (opens_once every found opens)

theorem ends_wider {good good' : FvapiSpec.StoreHistory.World → Prop}
    (wider : ∀ w, good w → good' w) {w : FvapiSpec.StoreHistory.World} (ends : Ends hash good w) :
    Ends hash good' w := by
  induction ends with
  | over here => exact .over (wider _ here)
  | call is run waits served total _ ih => exact .call is run waits served total ih

/-- A store that ever answered an init or an open opens again, with all that was told. -/
theorem reopens : FvapiSelf.StoreNative.Reopens := by
  intro hash settings wall w shape component valid few clock reached free trusted known
  obtain ⟨parent, holds⟩ := CrashHistory.reachable_holds shape component reached
  have known : (CrashHistory.view w).record.initialized = true := known
  cases holds.sure.shape trusted with
  | unborn fresh => rw [known] at fresh; cases fresh
  | young fresh => rw [known] at fresh; cases fresh
  | foreign fresh => rw [known] at fresh; cases fresh
  | stands sound called fits stands =>
    obtain ⟨c, picked, bound, file⟩ := stands.live
    obtain ⟨state, allowed, means⟩ := (fits c picked).means
    have opens := (CrashImage.held_opens (CrashAdopt.live_held sound stands.frame bound file
      (stands.chosen c picked)) (means (toLimits settings.limits) valid)).1
    have named : w.kernel.disk.live.binding w.kernel.disk.parent settings.root.name =
        some w.kernel.disk.root := by
      rw [show w.kernel.disk.parent = _ from stands.frame.parent,
        show w.kernel.disk.root = _ from stands.frame.root, ← called]
      exact stands.frame.named
    obtain ⟨p, response, born, does, ends⟩ := accepts hash settings wall w state shape component
      valid few clock reached free _ named opens
    refine ⟨p, response, born, does, ends_wider ?_ ends⟩
    rintro _ ⟨p, sealed, is, rest, rooted, rfl⟩
    exact ⟨p, sealed, is, rest, rooted, allowed⟩

end Opens

/-! An init. -/

section Creates

open FvapiProof.Store.CrashDoors FvapiProof.Store.CrashOpens FvapiProof.Store.CrashSession

variable {hash : Hash} {settings : Engine.Settings} {wall : Nat} {store founder : String}
  {sealed : SealedRoot}

theorem framed_init : (initFrame store founder).header =
    .obj [("blobs", .arr []), ("founder", .str founder), ("op", .str "init"),
      ("store_id", .str store)] := by
  unfold initFrame Fvapi.Store.Session.framed
  have one : ¬ ("op" : String) ≤ "blobs" := by decide
  have two : ¬ ("store_id" : String) ≤ "founder" := by decide
  have three : ("blobs" : String) ≤ "founder" := by decide
  have four : ¬ ("op" : String) ≤ "founder" := by decide
  have five : ("op" : String) ≤ "store_id" := by decide
  simp [Value.object, Value.sortMembers, one, two, three, four, five, List.mergeSort]

/-- A request that names a store + a founder passes the driver's checks. -/
theorem init_checked (storeValid : Denotes (.scalar .id128) (.str store))
    (founderValid : Denotes (.scalar .token) (.str founder)) :
    Fvapi.Store.DevRuntime.validateTransport (initFrame store founder) =
        .ok Fvapi.Store.DevRuntime.initSchema ∧
      Fvapi.Store.DevRuntime.checked Fvapi.Store.DevRuntime.initSchema
        (initFrame store founder).header = .ok true := by
  have frame : initFrame store founder = ⟨.obj [("blobs", .arr []), ("founder", .str founder),
      ("op", .str "init"), ("store_id", .str store)], []⟩ :=
    congrArg (fun header => (⟨header, []⟩ : DevProtocol.Frame)) framed_init
  constructor
  · rw [frame]
    rfl
  · rw [frame]
    have shape : DevCommand.transportShape Fvapi.Store.DevRuntime.initSchema
        (.obj [("blobs", .arr []), ("founder", .str founder), ("op", .str "init"),
          ("store_id", .str store)]) = true := rfl
    unfold Fvapi.Store.DevRuntime.checked
    dsimp only
    rw [ite_eq_right (not_not_intro shape), ite_eq_left]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
    · show (["blobs", "founder", "op", "store_id"] : List String).Nodup
      decide
    · intro kv inside
      simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
      rcases inside with rfl | rfl | rfl | rfl <;> exact List.mem_of_elem_eq_true rfl
    · show Denotes _ (.str "init")
      decide
    · exact storeValid
    · exact founderValid
    · show Denotes _ (.arr [])
      decide

/-- Its first root sealed, the run begins. -/
theorem driven_made (storeValid : Denotes (.scalar .id128) (.str store))
    (founderValid : Denotes (.scalar .token) (.str founder))
    (made : sealGenesisLive founder hash store wall = .ok sealed) :
    driven hash settings (born settings settings.limits wall) (initFrame store founder) =
      @ModelOps.resume Held (Held.world hash) (Engine.host settings)
        (born settings settings.limits wall) (initPending settings wall store founder sealed)
          (initMachine settings sealed) := by
  letI := Held.world hash
  letI := Engine.host settings
  obtain ⟨valid, checks⟩ := init_checked storeValid founderValid
  have storeIs := init_field (store := store) (founder := founder) "store_id" store (by simp)
  have founderIs := init_field (store := store) (founder := founder) "founder" founder (by simp)
  have op : textAt (initFrame store founder).header "op" ∈ ["init", "open", "recover"] := by
    unfold initFrame
    rw [framed_op]
    decide
  have ran : driven hash settings (born settings settings.limits wall) (initFrame store founder) =
      (Fvapi.Store.DevRuntime.validateTransport (initFrame store founder)).bind fun _ =>
        Fvapi.Store.DevRuntime.initStore (.native settings.root)
          (born settings settings.limits wall)
          (Engine.config settings settings.limits wall) (initFrame store founder).header :=
    driven_init rfl rfl rfl
  rw [ran, valid]
  dsimp only [Except.bind]
  unfold Fvapi.Store.DevRuntime.initStore
  rw [checks]
  simp only [bind, Except.bind, not_true_eq_false, ↓reduceIte]
  split
  · next taken => exact absurd taken (by simp [born])
  rw [founderIs, storeIs, show sealGenesisLive founder (ModelIO.World.hash Held) store
    (Engine.config settings settings.limits wall).clock = .ok sealed from made]
  dsimp only
  unfold ModelOps.drive
  simp only [op, ↓reduceIte]
  rfl

/-- An init on a place without a store ends with one: the empty one it was asked for. -/
theorem creates : FvapiSelf.StoreNative.Creates := by
  intro hash settings wall store founder w shape component valid _ clock storeIs founderIs reached
    free named
  have storeValid : FvapiSpec.Store.Hex 32 store := storeIs
  have founderValid : FvapiSpec.Store.ScalarDenotes .token (.str founder) := founderIs
  have storeOwn := (FvapiProof.Store.Formats.scalar_exact .id128 (.str store)).mpr storeValid
  have founderOwn := (FvapiProof.Store.Formats.scalar_exact .token (.str founder)).mpr founderValid
  obtain ⟨parent, holds⟩ := CrashHistory.reachable_holds shape component reached
  have hand := holds.hand
  rw [free] at hand
  obtain ⟨held, unlocked⟩ := hand
  obtain ⟨sealed, made⟩ := CrashGenesis.genesis_total shape storeOwn founderOwn clock
  have installed := FvapiProof.Store.WriterInstalled.genesis_installed made storeValid founderValid
  have gets : Gets hash (fun m k => ∃ s inode t root top, Stood False settings.root.name
      w.kernel.disk.live sealed w.kernel.honest m k s inode t root top)
        (initMachine settings sealed)
        w.kernel :=
    keeps_gets (creates_keeps (sick := False) (honest := False) holds.sure.solid held unlocked
      component (fun no => no.elim) named installed made) fun _ _ near =>
        nears_gets near fun _ _ rises => keeps_gets rises fun _ _ stood => .reach stood
  have request : textAt (initPending settings wall store founder sealed).request "op" ∈
      ["init", "open", "recover"] := by
    rw [init_request]
    decide
  let p : Process :=
    { settings
      met := ⟨w.kernel.disk.live, w.record, w.trusted⟩
      session := { state := { config := some (Engine.config settings settings.limits wall) } } }
  suffices ends : ∀ (w' : FvapiSpec.StoreHistory.World) (run : Run) (state' : Native.State)
      (m : MachineOf Held) (last : Deferred), run.operation = .creates wall store founder →
        Steady p.settings.root m → (∃ s inode t root top, Stood False settings.root.name
          w.kernel.disk.live sealed w.kernel.honest m w'.kernel s inode t root top) →
            Final (initPending settings wall store founder sealed) m last →
              FvapiSpec.StoreHistory.Rests (fun state => state =
                { store, generation := 0, counters := {}, founder })
                  (w'.goes p run (final state' last m)) by
    have does : p.does hash (.creates wall store founder) =
        @ModelOps.resume Held (Held.world hash) (Engine.host settings)
          (born settings settings.limits wall) (initPending settings wall store founder sealed)
            (initMachine settings sealed) :=
      driven_made storeOwn founderOwn made
    obtain ⟨response, does, ends⟩ := gets_starts init_alone rfl (fun m k => by
      rintro ⟨s, inode, t, root, top, stood⟩
      exact ⟨_, stood.program, acquired_made request stood.opened, rfl⟩) ends does
        (init_fair installed) gets
    exact ⟨p, response, rfl, does, ends⟩
  rintro w' ⟨_, before, heard⟩ state' m last rfl steady ⟨s, inode, t, root, top, stood⟩ is
  obtain rfl := Except.ok.inj (is.took.symm.trans (acquired_made request stood.opened))
  rw [CrashHistory.goes_adopts (sealed := sealed) (.inr ⟨_, _, rfl⟩) (by rfl)
    (by exact CrashHistory.well_told _ _) (by rfl)]
  exact ⟨_, sealed.resident, rfl, rfl, congrArg (fun session => session.state.root)
    (CrashRest.rest_is (sealed := sealed) rfl),
      show FvapiSpec.StoreModel.toState sealed.state = _ from CrashNotes.genesis_state made⟩

end Creates

end FvapiProof.Store.CrashEnds
