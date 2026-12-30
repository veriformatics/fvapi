import FvapiProof.Store.CrashExcuse
import FvapiProof.Store.CrashInit
import FvapiSpec.StoreHistory

open private Fvapi.Store.ModelIO.action Fvapi.Store.ModelIO.emit from Fvapi.Store.ModelIO
open private Fvapi.Store.DevRuntime.ModelOps.spentConfig from Fvapi.Store.DevModel
open private Fvapi.Store.Held.opened from Fvapi.Store.Held

/-! U4B, B5: a run of the engine from one answer to the next (contract
`docs/contracts/U4B-native.md` § 4, N2, O5). `Heard`: a call that a run waited for with its answer;
whatever the kernel text admits is taken (`take_total`). `Fair`: a run that goes on, `Shuts`: one
that has failed: it closes what it had open + tells the failure. -/
namespace FvapiProof.Store.CrashFlow

open Fvapi.Store Fvapi.Store.ModelIO Fvapi.Sys Fvapi.Store.DevRuntime
open FvapiSpec.StoreNative (Kernel Reply Healthy served fatal after)
open FvapiRef.Store.NativeCalls
open FvapiProof.Store.CrashTurn FvapiProof.Store.CrashAnswer FvapiProof.Store.CrashTable
  FvapiProof.Store.CrashMoves FvapiProof.Store.CrashClose FvapiProof.Store.CrashDriver
  FvapiProof.Store.CrashExcuse

section Answers

variable {hash : Hash} {m m' : MachineOf Held} {k k' : Kernel} {t : List CrashTable.Open}

/-- A descriptor that the kernel gives is none that the machine knows. -/
theorem opened_total {path slot role : String} {file inode : Nat} {k0 : Kernel}
    (table : Table m k0 t) (held : k.held = k0.held)
    (inside : k' ∈ FvapiSpec.StoreNative.opened k file inode) :
    ∃ s, Fvapi.Store.Held.opened m path slot role file = some (s, file) := by
  unfold FvapiSpec.StoreNative.opened at inside
  split at inside
  · cases inside
  · next free =>
    unfold Fvapi.Store.Held.opened
    split
    · next known =>
      obtain ⟨d, member, is⟩ := List.any_eq_true.mp known
      simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, beq_iff_eq] at is
      have : view d ∈ t.map Open.view := by
        rw [← table.same]
        exact List.mem_map_of_mem member
      obtain ⟨o, own, seen⟩ := List.mem_map.mp this
      simp only [view, Open.view, Prod.mk.injEq] at seen
      have : k.descriptor file = some ⟨o.file, o.inode, o.position⟩ := by
        unfold FvapiSpec.StoreNative.Kernel.descriptor
        rw [held, ← is.2, ← seen.2.1]
        exact table.held o own
      rw [this] at free
      exact absurd rfl free
    · exact ⟨_, rfl⟩

set_option hygiene false in
/-- No kernel answers this call that way. -/
local macro "none_here" : tactic => `(tactic| first
  | (cases asks; cases inside; done)
  | (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp asks; cases inside; done)
  | (simp only [Held.request] at asks
     split at asks
     · cases asks; cases inside
     · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp asks; cases inside
     done)
  | (simp only [Held.request, Option.bind_eq_bind, Option.bind_eq_some_iff] at asks
     obtain ⟨_, _, _, _, asks⟩ := asks
     split at asks
     · cases asks
     · cases asks; first | (cases inside; done) | (split at inside <;> cases inside)))

/-- Every answer that the kernel text admits is taken. -/
theorem take_total {c : ModelIO.Call} {libc : Files.Call} {reply : Files.Reply}
    (table : Table m k t)
    (asks : Held.request m c = some libc)
    (inside : k' ∈ after k (callOf libc) (replyOf reply)) :
    ∃ result, Held.take m c reply = some result := by
  cases reply with
  | errno code =>
    cases code with
    | zero =>
      exfalso
      generalize callOf libc = call at inside
      cases call <;> cases inside
    | succ code => cases c <;> exact ⟨_, rfl⟩
  | opened file =>
    have one : ∀ {path slot role : String} {directory : Nat} {name : String}
        {mode : FvapiSpec.StoreNative.OpenMode},
        k' ∈ after k (.openAt directory name mode) (.opened file) →
        ∃ s, Fvapi.Store.Held.opened m path slot role file = some (s, file) := by
      intro path slot role directory name mode inside
      simp only [after] at inside
      split at inside
      · split at inside
        · exact opened_total table rfl inside
        · cases inside
      · cases inside
    cases c
    case openDirectory path slot role =>
      simp only [Held.request] at asks
      split at asks
      · cases asks
        obtain ⟨s, is⟩ := opened_total (path := path) (slot := slot) (role := role) table rfl inside
        exact ⟨.ok (s, file), by simp only [Held.take, is, Option.map_some]⟩
      · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp asks
        obtain ⟨s, is⟩ := one (path := path) (slot := slot) (role := role) inside
        exact ⟨.ok (s, file), by simp only [Held.take, is, Option.map_some]⟩
    case openRead path slot role =>
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp asks
      obtain ⟨s, is⟩ := one (path := path) (slot := slot) (role := role) inside
      exact ⟨.ok (s, file), by simp only [Held.take, is, Option.map_some]⟩
    case create path slot role =>
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp asks
      simp only [after, callOf, replyOf] at inside
      split at inside
      · next next changed =>
        obtain ⟨s, is⟩ := opened_total (path := path) (slot := slot) (role := role) table
          (renamed_held changed).1 inside
        exact ⟨_, congrArg (Option.map _) is⟩
      · cases inside
    all_goals none_here
  | done =>
    cases c
    case mkdir => exact ⟨_, rfl⟩
    case syncFile => exact ⟨_, rfl⟩
    case publish => exact ⟨_, rfl⟩
    case unlink => exact ⟨_, rfl⟩
    case replaceCurrent => exact ⟨_, rfl⟩
    case syncDirectory => exact ⟨_, rfl⟩
    case close slot =>
      obtain ⟨d, found, rfl⟩ := Option.map_eq_some_iff.mp asks
      exact ⟨_, congrArg (Option.map _) found⟩
    case lock =>
      obtain ⟨d, found, rfl⟩ := Option.map_eq_some_iff.mp asks
      exact ⟨_, congrArg (Option.map _) found⟩
    all_goals none_here
  | facts facts =>
    cases c
    case stat slot kind =>
      obtain ⟨d, found, rfl⟩ := Option.map_eq_some_iff.mp asks
      exact ⟨_, congrArg (Option.map _) found⟩
    all_goals none_here
  | wrote count =>
    cases c
    case write slot bytes =>
      obtain ⟨d, found, rfl⟩ := Option.map_eq_some_iff.mp asks
      simp only [after, callOf, replyOf] at inside
      split at inside
      · cases inside
      · next fits =>
        have fits : ¬ min bytes.size 1073741824 < count := by
          intro less
          refine fits (.inr ?_)
          rw [CrashWrite.run_toList, List.length_take]
          exact Nat.lt_of_le_of_lt (Nat.le_of_eq (Nat.min_comm _ _)) less
        exact ⟨_, by
          show Option.bind _ _ = _
          rw [found]
          show (if _ then none else _) = _
          rw [ite_eq_right fits]⟩
    all_goals none_here
  | bytes bytes =>
    cases c
    case read slot =>
      obtain ⟨d, found, rfl⟩ := Option.map_eq_some_iff.mp asks
      simp only [after, callOf, replyOf] at inside
      split at inside
      · split at inside
        · next fits =>
          have fits : ¬ Held.width m d < bytes.size := Nat.not_lt.mpr fits.2.1
          exact ⟨_, by
            show Option.bind _ _ = _
            rw [found]
            show (if _ then none else _) = _
            rw [ite_eq_right fits]⟩
        · cases inside
      · cases inside
    case entropy event =>
      cases asks
      simp only [after, callOf, replyOf] at inside
      split at inside
      · next fits =>
        have fits : ¬ 16 - m.entropyOffset < bytes.size := Nat.not_lt.mpr fits
        exact ⟨_, by show (if _ then none else _) = _; rw [ite_eq_right fits]⟩
      · cases inside
    case random purpose =>
      cases asks
      simp only [after, callOf, replyOf] at inside
      split at inside
      · next fits =>
        have fits : ¬ 16 - m.entropyOffset < bytes.size := Nat.not_lt.mpr fits
        exact ⟨_, by show (if _ then none else _) = _; rw [ite_eq_right fits]⟩
      · cases inside
    all_goals none_here

end Answers

/-! The driver's side of a call. -/

section Driver

variable {hash : Hash} {settings : Engine.Settings} {m m' : MachineOf Held} {k k' : Kernel}
  {root : Files.RootPath}

/-- A call that a run waited for + its answer: the machine before + after it. -/
structure Heard (hash : Hash) (m : MachineOf Held) (k : Kernel) (libc : Files.Call)
    (reply : Files.Reply) (m' : MachineOf Held) (k' : Kernel) : Prop where
  is : ∃ c id n role rest s fault result, m.program = .execute c id n role :: rest ∧
    @issue Held (Held.world hash) { m with program := rest } c role = .ok (s, fault) ∧
    Held.request s c = some libc ∧ Held.take s c reply = some result ∧
    m' = @settle Held (Held.world hash) s c id n role result
  inside : k' ∈ after k (callOf libc) (replyOf reply)

theorem Heard.turn {sick : Prop} {libc : Files.Call} {reply : Files.Reply}
    (heard : Heard hash m k libc reply m' k') (going : m.stopped = none)
    (well : sick ∨ Healthy k (callOf libc) (replyOf reply)) : Turn hash sick m k m' k' := by
  obtain ⟨⟨c, id, n, role, rest, s, fault, result, head, issued, asks, took, rfl⟩, inside⟩ := heard
  exact .call going head issued asks inside well took

theorem Heard.asks {libc : Files.Call} {reply : Files.Reply}
    (heard : Heard hash m k libc reply m' k') : Asks hash m libc := by
  obtain ⟨⟨c, id, n, role, rest, s, fault, result, head, issued, asks, _⟩, _⟩ := heard
  exact ⟨c, id, n, role, rest, s, fault, head, issued, asks⟩

/-- What a stopped run waits for. -/
theorem waiting_run {s stopped : Native.State} {w : Native.Waiting}
    (waits : @Native.waiting (Held.world hash) s = .ok (some (stopped, w))) :
    ∃ m rest fault, s.pending = some w.pending ∧ s.model = some m ∧
      stopped = { s with model := none } ∧
      m.program = .execute w.call w.callId w.count w.role :: rest ∧
      @issue Held (Held.world hash) { m with program := rest } w.call w.role =
        .ok (w.machine, fault) ∧ Held.request w.machine w.call = some w.request := by
  letI := Held.world hash
  unfold Native.waiting at waits
  cases pending : s.pending with
  | none => rw [pending] at waits; cases waits
  | some pd =>
  cases model : s.model with
  | none => rw [pending, model] at waits; cases waits
  | some m =>
  rw [pending, model] at waits
  dsimp only at waits
  split at waits
  · next c id n role rest head =>
    cases issued : @issue Held (Held.world hash) { m with program := rest } c role with
    | error e =>
      rw [issued] at waits
      cases e <;> cases waits
    | ok pair =>
      obtain ⟨machine, fault⟩ := pair
      rw [issued] at waits
      cases asks : Held.request machine c with
      | none =>
        simp only [pure_bind, asks] at waits
        cases waits
      | some libc =>
        simp only [pure_bind, asks] at waits
        cases waits
        exact ⟨m, rest, fault, rfl, rfl, rfl, head, issued, asks⟩
  · cases waits

/-- A run that waits always tells for what. -/
theorem waiting_total {s : Native.State} {pd : Deferred} {c : ModelIO.Call} {id n : Nat}
    {role : String} {rest : List Instruction} (pending : s.pending = some pd)
    (model : s.model = some m) (steady : Steady root m) (going : Going hash m)
    (head : m.program = .execute c id n role :: rest) :
    ∃ w, @Native.waiting (Held.world hash) s = .ok (some ({ s with model := none }, w)) ∧
      w.pending = pd := by
  letI := Held.world hash
  obtain ⟨libc, c', id', n', role', rest', machine, fault, head', issued, asks⟩ :=
    going.asks steady.unseen c id n role rest head
  rw [head] at head'
  cases head'
  refine ⟨{ pending := pd, machine, call := c, callId := id, count := n, role, request := libc },
    ?_, rfl⟩
  unfold Native.waiting
  rw [pending, model]
  dsimp only
  rw [head]
  dsimp only
  rw [issued]
  simp only [pure_bind, asks]
  rfl

theorem answered_run {stopped : Native.State} {w : Native.Waiting} {reply : Files.Reply}
    {response : Native.Response}
    (answered : @Native.answered (Held.world hash) (Engine.host settings)
      Engine.fixtures stopped w reply =
        .ok response) :
    ∃ result first, Held.take w.machine w.call reply = some result ∧
      @ModelOps.resume Held (Held.world hash) (Engine.host settings) stopped w.pending
        (@settle Held (Held.world hash) w.machine w.call w.callId w.count w.role result) =
          .ok first ∧
      (first.state.pending.isSome = true ∧ response = first ∨
        first.state.pending.isSome = false ∧
          @finishRun Held (Held.world hash) (Engine.host settings)
            Engine.fixtures id w.pending first =
              .ok response) := by
  letI := Held.world hash
  letI := Engine.host settings
  letI := Engine.fixtures
  unfold Native.answered at answered
  cases took : Held.take w.machine w.call reply with
  | none => rw [took] at answered; cases answered
  | some result =>
    rw [took] at answered
    dsimp only at answered
    cases resumed : ModelOps.resume stopped w.pending
        (settle w.machine w.call w.callId w.count w.role result) with
    | error trap => rw [resumed] at answered; cases answered
    | ok first =>
      rw [resumed] at answered
      refine ⟨result, first, rfl, resumed, ?_⟩
      by_cases more : first.state.pending.isSome = true
      · have answered : (if first.state.pending.isSome = true then
            (.ok first : Except Trap Native.Response) else finishRun id w.pending first) =
              .ok response := answered
        rw [ite_eq_left more] at answered
        cases answered
        exact .inl ⟨more, rfl⟩
      · have answered : (if first.state.pending.isSome = true then
            (.ok first : Except Trap Native.Response) else finishRun id w.pending first) =
              .ok response := answered
        rw [ite_eq_right more] at answered
        exact .inr ⟨Bool.not_eq_true _ ▸ more, answered⟩

/-- How a segment is told: a run that waits leaves its state behind. -/
def tells (state : Native.State) : ModelOps.SegmentOf Held → Native.Response
  | .paused pending m => ⟨ModelOps.pausedState state { pending with noNormalHeader := false } m,
      .value .null []⟩
  | .final response => response

theorem resume_flow {state : Native.State} {pending : Deferred} {response : Native.Response}
    (normal : pending.noNormalHeader = false)
    (resumed : @ModelOps.resume Held (Held.world hash) (Engine.host settings) state pending m =
      .ok response) :
    ∃ out, Flow hash state pending m out ∧ response = tells state out := by
  letI := Held.world hash
  letI := Engine.host settings
  have same : { pending with noNormalHeader := false } = pending := by
    cases pending
    cases normal
    rfl
  unfold ModelOps.resume at resumed
  cases ran : ModelOps.segment state pending m with
  | error trap => rw [ran] at resumed; cases resumed
  | ok out =>
    have flow := segment_flow ran
    rw [same] at flow
    refine ⟨out, flow, ?_⟩
    rw [ran] at resumed
    cases out with
    | paused pending' m' =>
      rw [normal] at resumed
      cases resumed
      rfl
    | final r =>
      rw [normal] at resumed
      cases resumed
      rfl

end Driver

/-! A run that has failed. -/

section Phases

variable {hash : Hash} {sick : Prop} {ask : Kernel → FvapiSpec.StoreNative.Call → Prop}
  {I : Disk → Prop} {done : MachineOf Held → Kernel → Prop} {m m' : MachineOf Held} {k k' : Kernel}
  {root : Files.RootPath} {state : Native.State} {pending : Deferred}
  {out : ModelOps.SegmentOf Held} {heard : List (FvapiSpec.StoreNative.Call × Reply)}

/-- It waits at a close, or the failure is told: what stays open is as `Cleaned` says. -/
inductive Shuts (hash : Hash) (sick : Prop) (ask : Kernel → FvapiSpec.StoreNative.Call → Prop)
    (I : Disk → Prop) (e : RuntimeError) (all : Bool) (t0 : List CrashTable.Open) (k0 k : Kernel)
      (root : Files.RootPath)
    (attempted : Bool) (state : Native.State) (pending : Deferred)
    (out : ModelOps.SegmentOf Held) : Prop
  | waits {m : MachineOf Held} {c : ModelIO.Call} {id n : Nat} {role : String}
      {rest : List Instruction} : Cleaning root m → m.currentAttempted = attempted →
      m.program = .execute c id n role :: rest →
      Keeps hash sick ask (Good I) (Cleaned I e all t0 k0) m k → out = .paused pending m →
      Shuts hash sick ask I e all t0 k0 k root attempted state pending out
  | told {m : MachineOf Held} {failure : RuntimeError} {t : List CrashTable.Open}
      {response : Native.Response} : Steady root m → m.installed = false →
      m.currentAttempted = attempted → At I m k t → (all = true → t = []) →
      (all = false → ∀ o ∈ t0, o.latched = true → o ∈ t) → k.honest = k0.honest →
      k.disk = k0.disk → k.next = k0.next →
      ModelOps.failedReply state pending m failure = .ok response → out = .final response →
      Shuts hash sick ask I e all t0 k0 k root attempted state pending out

theorem _root_.FvapiProof.Store.CrashDriver.Inner.cleaning (inner : Inner hash m m')
    (cleaning : Cleaning root m) : Cleaning root m' ∧ m'.currentAttempted = m.currentAttempted := by
  induction inner with
  | refl => exact ⟨cleaning, rfl⟩
  | step going head other ran _ ih =>
    have turned := cleaning.turn (sick := True) (k := FvapiSpec.StoreNative.started 0 0 0 ⟨[], []⟩)
      (.inner going head other ran)
    have rest := ih turned.1
    exact ⟨rest.1, rest.2.trans turned.2⟩

theorem keeps_shuts {e : RuntimeError} {all : Bool} {t0 : List CrashTable.Open} {k0 : Kernel}
    (cleaning : Cleaning root m)
    (keeps : Keeps hash sick ask (Good I) (Cleaned I e all t0 k0) m k)
    (flow : Flow hash state pending m out) :
    Shuts hash sick ask I e all t0 k0 k root m.currentAttempted state pending out := by
  rcases comes cleaning.steady keeps with ⟨inner, is⟩ | ⟨inner, head, going, rest⟩ |
    ⟨-, inner, head, other, broke, not, on, here⟩
  · rename_i m1
    obtain ⟨cleaning1, attempted⟩ := inner.cleaning cleaning
    letI := Held.world hash
    obtain ⟨failure, m2, broke⟩ : ∃ failure m2, Fvapi.Store.ModelIO.action
        { m1 with program := [] } .cleanupEnd = .error (.operation failure m2) := by
      unfold Fvapi.Store.ModelIO.action
      simp only [is.primary]
      exact ⟨_, _, rfl⟩
    have same := (action_breaks (by exact cleaning1.steady.unseen) (by simp) broke).resolve_left
      fun h => h.2 rfl
    have ran := run_breaks (hash := hash) cleaning1.steady is.program (by simp) broke
    obtain ⟨t, at', closed, kept⟩ := is.at'
    cases flow.inner inner with
    | waits went _ => rw [ran] at went; cases went
    | refused went _ => rw [ran] at went; cases went
    | stopped went _ => rw [ran] at went; cases went
    | advanced went _ => rw [ran] at went; cases went
    | over went _ => rw [ran] at went; cases went
    | cleans went cleaned _ =>
      rw [ran] at went
      cases went
      rw [same.2] at cleaned
      cases cleaned
    | told went _ told =>
      rw [ran] at went
      cases went
      have steady := cleaning1.steady
      exact .told (by rw [same.2]; exact ⟨steady.root, steady.unseen, steady.going, steady.ids,
        steady.cursors, steady.temporaries, steady.instances, steady.untaped⟩)
        (by rw [same.2]; exact cleaning1.idle)
        (by rw [same.2]; exact attempted) (at'.broken (.inr same.2)) closed kept is.honest is.disk
        is.next told rfl
  · obtain ⟨cleaning1, attempted⟩ := inner.cleaning cleaning
    obtain ⟨waiting, ran⟩ := run_waits (hash := hash) head
    cases flow.inner inner with
    | waits went _ =>
      rw [ran] at went
      cases went
      exact .waits cleaning1 attempted head rest rfl
    | told went => rw [ran] at went; cases went
    | cleans went => rw [ran] at went; cases went
    | refused went idle => rw [ran] at went; cases went; rw [waiting] at idle; cases idle
    | stopped went idle => rw [ran] at went; cases went; rw [waiting] at idle; cases idle
    | advanced went idle => rw [ran] at went; cases went; rw [waiting] at idle; cases idle
    | over went idle => rw [ran] at went; cases went; rw [waiting] at idle; cases idle
  · obtain ⟨cleaning1, -⟩ := inner.cleaning cleaning
    have left := cleaning1.left
    have fine := on.on
    rw [head] at left fine
    rename_i m1 i rest e'
    have quiet : ∀ (s : MachineOf Held) (hook role : String) (event : Unit → Fvapi.Json.Value),
        s.persistence.observed = false →
        @Fvapi.Store.ModelIO.emit Held (Held.world hash) s hook role event ≠ .error e' := by
      intro s hook role event unseen
      rw [emit_unseen unseen]
      exact fun h => by cases h
    cases i
    case execute => exact absurd rfl (other _ _ _ _)
    case before call =>
      unfold Fvapi.Store.ModelIO.action at broke
      exact absurd broke (quiet _ _ _ _ (by exact cleaning1.steady.unseen))
    case after =>
      unfold Fvapi.Store.ModelIO.action at broke
      exact absurd broke (quiet _ _ _ _ (by exact cleaning1.steady.unseen))
    case afterError =>
      unfold Fvapi.Store.ModelIO.action at broke
      exact absurd broke (quiet _ _ _ _ (by exact cleaning1.steady.unseen))
    case cleanupEnd =>
      cases rest with
      | nil => exact absurd rfl fine
      | cons => exact left.elim
    all_goals exact left.elim

/-! A run that goes on. -/

/-- Nothing has failed so far; what may fail has its excuse. -/
structure Fair (root : Files.RootPath) (heard : List (FvapiSpec.StoreNative.Call × Reply))
    (m : MachineOf Held) : Prop where
  steady : Steady root m
  first : m.primaryError = none
  whole : m.cleanupCompleted = false
  shapely : Shapely (Excused heard) m

theorem _root_.FvapiProof.Store.CrashDriver.Inner.fair (inner : Inner hash m m')
    (fair : Fair root heard m) : Fair root heard m' :=
  have told := inner.told fair.steady
  ⟨told.1, told.2.1.trans fair.first, told.2.2.1.trans fair.whole,
    inner.shapely fair.steady fair.shapely⟩

/-- One answer on. -/
theorem Fair.answer {libc : Files.Call} {reply : Files.Reply} (fair : Fair root heard m)
    (answer : Heard hash m k libc reply m' k') :
    Fair root ((callOf libc, replyOf reply) :: heard) m' := by
  have turn := answer.turn (sick := True) fair.steady.going (.inl trivial)
  have same := (turn_lasting fair.steady turn).1
  simp only [lasting, Prod.mk.injEq, and_true] at same
  refine ⟨fair.steady.turn turn, same.2.2.1.trans fair.first, same.2.2.2.trans fair.whole, ?_⟩
  obtain ⟨⟨c, id, n, role, rest, s, fault, result, head, issued, asks, took, rfl⟩, inside⟩ := answer
  refine call_shapely fair.steady fair.first head fair.shapely issued asks took
    (fun refused => excused_refused _ refused) ?_
  rintro ⟨file, is⟩ excused
  rw [is]
  exact excused.close file _

/-- An answer that it does not survive. -/
theorem Fair.ends {libc : Files.Call} {reply : Files.Reply} (fair : Fair root heard m)
    (answer : Heard hash m k libc reply m' k')
    (legal : FvapiSpec.StoreNative.Legal k (callOf libc))
    (fatal' : fatal (callOf libc) (replyOf reply) = true) : ∃ e, Then m' [.abort e] := by
  obtain ⟨⟨c, id, n, role, rest, s, fault, result, head, issued, asks, took, rfl⟩, inside⟩ := answer
  obtain ⟨same, -⟩ := issue_lasting (fair.steady.program _) issued
  simp only [lasting, Prod.mk.injEq] at same
  exact fatal_ends (same.2.2.1.trans fair.first) asks legal took fatal'

/-- What an answer makes of it; a sick machine's alone fails. -/
inductive Steps (hash : Hash) (sick : Prop) (ask : Kernel → FvapiSpec.StoreNative.Call → Prop)
    (I : Disk → Prop) (done : MachineOf Held → Kernel → Prop) (root : Files.RootPath)
    (heard : List (FvapiSpec.StoreNative.Call × Reply)) (first : MachineOf Held) (k : Kernel)
    (state : Native.State) (pending : Deferred) (out : ModelOps.SegmentOf Held) : Prop
  | reached {m : MachineOf Held} : Inner hash first m → Fair root heard m → done m k →
      Flow hash state pending m out →
      Steps hash sick ask I done root heard first k state pending out
  | waits {m : MachineOf Held} {c : ModelIO.Call} {id n : Nat} {role : String}
      {rest : List Instruction} : Inner hash first m → Fair root heard m →
      m.program = .execute c id n role :: rest → Keeps hash sick ask (Good I) done m k →
      out = .paused pending m → Steps hash sick ask I done root heard first k state pending out
  | fails {e : RuntimeError} {all : Bool} {t : List CrashTable.Open}
    {m1 m : MachineOf Held} : sick →
      all = ["init", "open", "recover", "close"].contains (textAt pending.header "op") →
      Excused heard → Inner hash first m1 → At I m1 k t → At I m k t →
      Shuts hash sick Closing I e all t k k root first.currentAttempted state pending out →
      Steps hash sick ask I done root heard first k state pending out

/-- A run that nothing has ended yet. -/
theorem Fair.steps (fair : Fair root heard m) (alive : Alive k)
    (keeps : Keeps hash sick ask (Good I) done m k) (flow : Flow hash state pending m out) :
    Steps hash sick ask I done root heard m k state pending out := by
  rcases goes fair.steady fair.first fair.whole keeps flow with ⟨inner, is, flow⟩ |
    ⟨inner, head, keeps, is⟩ | ⟨ill, inner, head, other, broke, at1, at', same, flow⟩
  · exact .reached inner (inner.fair fair) is flow
  · exact .waits inner (inner.fair fair) head keeps is
  · have fair1 := inner.fair fair
    have attempted := (inner.told fair.steady).2.2.2
    obtain ⟨excused, idle⟩ := breaks_excused (by exact fair1.steady.unseen) other head fair1.shapely
      broke
    rename_i m1 m2 i rest e t
    have steady2 : Steady root m2 := by
      rcases same with rfl | rfl
      · exact fair1.steady.program _
      · exact ⟨fair1.steady.root, fair1.steady.unseen, fair1.steady.going, fair1.steady.ids,
          fair1.steady.cursors, fair1.steady.temporaries, fair1.steady.instances,
            fair1.steady.untaped⟩
    have idle2 : m2.installed = false := by rcases same with rfl | rfl <;> exact idle
    have attempted2 : m2.currentAttempted = m.currentAttempted := by
      rcases same with rfl | rfl <;> exact attempted
    have shuts := keeps_shuts (cleanup_cleaning steady2 idle2 e _)
      (cleanup_keeps (hash := hash) (sick := sick) (ask := Closing) at' alive e _) flow
    refine .fails (e := e) ill rfl excused inner at1 at' ?_
    rw [← attempted2]
    exact shuts

/-- Behind an answer that the run does not survive there is the failure alone. -/
theorem ended_inner {e : RuntimeError} (after' : Then m [.abort e]) (inner : Inner hash m m') :
    ∃ i rest, m'.program = i :: rest ∧ (∀ c, i ≠ .before c) ∧
      ∀ c id n role, i ≠ .execute c id n role := by
  obtain ⟨i, hook, head⟩ := after'
  have last : ∀ {m m' : MachineOf Held}, m.program = [.abort e] → Inner hash m m' → m' = m := by
    intro m m' head inner
    cases inner with
    | refl => rfl
    | step _ program _ ran _ =>
      rw [head] at program
      cases program
      cases ran
  cases inner with
  | refl => exact ⟨i, _, head, by cases hook <;> simp, by cases hook <;> simp⟩
  | step _ program _ ran inner =>
    rw [head] at program
    cases program
    have := (hook_ran hook ran).2.1
    rw [last this inner]
    exact ⟨_, _, this, by simp, by simp⟩

theorem Steps.ends {e : RuntimeError}
    (steps : Steps hash sick ask I done root heard m k state pending out)
    (after' : Then m [.abort e]) (shape : ∀ {m k i rest}, done m k → m.program = i :: rest →
      ∃ c, i = .before c) : ∃ e all t m1 m2,
      all = ["init", "open", "recover", "close"].contains (textAt pending.header "op") ∧
      Excused heard ∧ Inner hash m m1 ∧ At I m1 k t ∧ At I m2 k t ∧
      Shuts hash sick Closing I e all t k k root m.currentAttempted state pending out := by
  cases steps with
  | reached inner _ is _ =>
    obtain ⟨i, rest, head, other, _⟩ := ended_inner after' inner
    obtain ⟨c, same⟩ := shape is head
    exact absurd same (other c)
  | waits inner _ head _ _ =>
    obtain ⟨i, rest, head', _, other⟩ := ended_inner after' inner
    rw [head] at head'
    cases head'
    exact absurd rfl (other _ _ _ _)
  | fails _ is excused inner at1 at2 shuts =>
    exact ⟨_, _, _, _, _, is, excused, inner, at1, at2, shuts⟩

/-- The rename is the next call. -/
theorem near_flow {ahead behind : MachineOf Held → Kernel → Prop} (steady : Steady root m)
    (near : Nears (hash := hash) (sick := sick) (ask := ask) ahead behind m k)
    (flow : Flow hash state pending m out) :
    ∃ m1 c id n role rest, Inner hash m m1 ∧ m1.program = .execute c id n role :: rest ∧
      Renames (hash := hash) (sick := sick) (ask := ask) ahead behind m1 k ∧
        out = .paused pending m1 := by
  letI := Held.world hash
  obtain ⟨c, rest, head⟩ := near.head
  obtain ⟨m1, ran⟩ : ∃ m1, Fvapi.Store.ModelIO.action { m with program := rest } (.before c) =
      .ok m1 := by
    unfold Fvapi.Store.ModelIO.action
    exact ⟨_, emit_unseen (by exact steady.unseen) _ _ _⟩
  have next := (near.next m1 k (.inner steady.going head (by simp) ran)).2
  obtain ⟨c', id, n, role, rest', head'⟩ := next.head
  have inner : Inner hash m m1 := .step steady.going head (by simp) ran (.refl m1)
  refine ⟨m1, c', id, n, role, rest', inner, head', next, ?_⟩
  obtain ⟨waiting, went'⟩ := run_waits (hash := hash) head'
  cases flow.inner inner with
  | waits went _ =>
    rw [went'] at went
    cases went
    rfl
  | told went => rw [went'] at went; cases went
  | cleans went => rw [went'] at went; cases went
  | refused went idle => rw [went'] at went; cases went; rw [waiting] at idle; cases idle
  | stopped went idle => rw [went'] at went; cases went; rw [waiting] at idle; cases idle
  | advanced went idle => rw [went'] at went; cases went; rw [waiting] at idle; cases idle
  | over went idle => rw [went'] at went; cases went; rw [waiting] at idle; cases idle

/-- The program is at its end: the driver installs, evaluates on or tells what it was for. -/
theorem over_flow (steady : Steady root m) (over : m.program = [])
    (flow : Flow hash state pending m out) :
    (∃ failure, ModelOps.acquiredTarget pending m = .error failure ∧
      Flow hash state pending (cleanup m failure true) out) ∨
    ∃ pending', ModelOps.acquiredTarget pending m = .ok pending' ∧
      ((∃ next m', ModelOps.advanceEvaluation pending' m = .ok (next, m', true) ∧
          Flow hash state next m' out) ∨
        ∃ last m', ModelOps.advanceEvaluation pending' m = .ok (last, m', false) ∧
          out = .final ⟨{ restoreState { last.target with
            config := Fvapi.Store.DevRuntime.ModelOps.spentConfig last.target m' } (some m') with
              transferNext := state.transferNext
              replaced := if m'.installed then none else state.replaced },
            .value last.header []⟩) := by
  obtain ⟨idle, ran⟩ := run_over (hash := hash) over
  cases flow with
  | waits went waiting => rw [ran] at went; cases went; rw [idle] at waiting; cases waiting
  | told went => rw [ran] at went; cases went
  | cleans went => rw [ran] at went; cases went
  | refused went _ took rest => rw [ran] at went; cases went; exact .inl ⟨_, took, rest⟩
  | stopped went _ _ stopped =>
    rw [ran] at went
    cases went
    rw [steady.going] at stopped
    cases stopped
  | advanced went _ took advanced rest =>
    rw [ran] at went
    cases went
    exact .inr ⟨_, took, .inl ⟨_, _, advanced, rest⟩⟩
  | over went _ took advanced =>
    rw [ran] at went
    cases went
    exact .inr ⟨_, took, .inr ⟨_, _, advanced, rfl⟩⟩

end Phases

end FvapiProof.Store.CrashFlow
