import Fvapi.Store.Engine
import FvapiProof.Store.CrashClose
import FvapiProof.Store.CrashDemand

open private Fvapi.Store.ModelIO.action Fvapi.Store.ModelIO.emit Fvapi.Store.ModelIO.updateCount
  Fvapi.Store.ModelIO.executeStart Fvapi.Store.ModelIO.consumeSource
  Fvapi.Store.ModelIO.randomPurpose Fvapi.Store.ModelIO.callFailure
  Fvapi.Store.ModelIO.callProgress Fvapi.Store.ModelIO.closeFailed from Fvapi.Store.ModelIO
open private Fvapi.Store.Held.opened Fvapi.Store.Held.draw Fvapi.Store.Held.reused
  from Fvapi.Store.Held
open private Fvapi.Store.DevRuntime.ModelOps.spentConfig from Fvapi.Store.DevModel

/-! U4B, B5: the store's driver between two calls (contract `docs/contracts/U4B-native.md` § 4, N2).
What `CrashTurn.Keeps` says of single turns, read as what a run of the machine comes to: the next
call, what the run was for, or, on a sick machine, an instruction that fails. -/
namespace FvapiProof.Store.CrashDriver

open Fvapi.Store Fvapi.Store.ModelIO Fvapi.Sys Fvapi.Store.DevRuntime
open FvapiSpec.StoreNative (Kernel)
open FvapiRef.Store.NativeCalls
open FvapiProof.Store.NativeRun FvapiProof.Store.CrashTurn

/-- Goal-directed split of an interpreter do-block into its exits. -/
local macro "exits" : tactic => `(tactic| (
  repeat' (first
    | (with_reducible apply yields_throw)
    | (with_reducible apply yields_error)
    | (with_reducible apply yields_pure)
    | (with_reducible apply yields_ok)
    | (with_reducible apply yields_bind; intro _ _)
    | split
    | (dsimp only))))

section Steady

variable {hash : Hash} {m m' : MachineOf Held} {root : Files.RootPath}

/-- What a run of the engine is told as it starts + keeps: where it works, that nobody looks on,
that no cut stops it, that the kernel draws its ids + that these are the bytes it gives. -/
structure Steady (root : Files.RootPath) (m : MachineOf Held) : Prop where
  root : m.persistence.root = root
  unseen : m.persistence.observed = false
  going : m.stopped = none
  ids : m.ids = []
  cursors : m.cursors = []
  temporaries : m.temporaries = []
  instances : m.instances = []
  untaped : m.persistence.taped = false

/-- What no answer changes. -/
def lasting (m : MachineOf Held) : (Files.RootPath × Bool × Option (Nat × PausePoint) × Bool) ×
    (List Entropy × List Entropy × List Entropy × List Entropy) × Option RuntimeError × Bool × Bool
      ×
      Bool :=
  ((m.persistence.root, m.persistence.observed, m.stopped, m.persistence.taped), (m.ids, m.cursors,
    m.temporaries, m.instances), m.primaryError, m.cleanupCompleted, m.currentAttempted,
      m.installed)

theorem Steady.with {attempted attempted' installed installed' : Bool} (steady : Steady root m)
    (same : lasting { m' with currentAttempted := attempted, installed := installed } =
      lasting { m with currentAttempted := attempted', installed := installed' }) :
    Steady root m' := by
  simp only [lasting, Prod.mk.injEq] at same
  obtain ⟨⟨root', unseen, going, untaped⟩, ⟨ids, cursors, temporaries, instances⟩, -⟩ := same
  exact ⟨root'.trans steady.root, unseen.trans steady.unseen, going.trans steady.going,
    ids.trans steady.ids, cursors.trans steady.cursors, temporaries.trans steady.temporaries,
    instances.trans steady.instances, untaped.trans steady.untaped⟩

theorem Steady.program (steady : Steady root m) (program : List Instruction) :
    Steady root { m with program } :=
  ⟨steady.root, steady.unseen, steady.going, steady.ids, steady.cursors, steady.temporaries,
    steady.instances, steady.untaped⟩

/-- An instruction before the next call changes no more than whether the run has installed what it
was for. -/
theorem action_lasting {i : Instruction} (unseen : m.persistence.observed = false)
    (other : ∀ c id n role, i ≠ .execute c id n role)
    (ran : @Fvapi.Store.ModelIO.action Held (Held.world hash) m i = .ok m') :
    lasting { m' with installed := false } = lasting { m with installed := false } := by
  letI := Held.world hash
  refine yields_of (post := fun m' => lasting { m' with installed := false } =
    lasting { m with installed := false }) ?_ ran
  have quiet : ∀ (s : MachineOf Held) (hook role : String) (event : Unit → Fvapi.Json.Value),
      s.persistence.observed = false →
      lasting { s with installed := false } = lasting { m with installed := false } →
      Yields (fun m' => lasting { m' with installed := false } =
        lasting { m with installed := false })
        (@Fvapi.Store.ModelIO.emit Held (Held.world hash) s hook role event) := by
    intro s hook role event unseen same
    rw [emit_unseen unseen]
    exact same
  cases i
  case execute c id n role => exact absurd rfl (other c id n role)
  case «initialize» => exact (rfl : _ = _)
  case adopt => exact (rfl : _ = _)
  case sealRoot => exact (rfl : _ = _)
  all_goals
    unfold Fvapi.Store.ModelIO.action
    dsimp only
    exits
  all_goals first
    | (exact (rfl : _ = _))
    | (exact quiet _ _ _ _ unseen rfl)

/-- A failure's exits. -/
local macro "breaks" : tactic => `(tactic| (
  repeat' (first
    | (with_reducible apply fails_throw; intro _ _ same; cases same)
    | (with_reducible apply fails_pure)
    | (with_reducible apply fails_bind)
    | (intro _ _)
    | split
    | (dsimp only))))

theorem reused_breaks {path : String} {e : RuntimeError}
    (ran : Fvapi.Store.Held.reused m path = .error (.operation e m')) : m' = m := by
  suffices all : Fails (fun f => ∀ e m', f = .operation e m' → m' = m)
      (Fvapi.Store.Held.reused m path) by
    rw [ran] at all
    exact all _ _ rfl
  unfold Fvapi.Store.Held.reused
  breaks
  all_goals rfl

/-- An instruction that fails leaves the machine as it was: a startup its acquisition apart, the end
of a teardown the word that it is one. -/
theorem action_breaks {i : Instruction} {e : RuntimeError} (unseen : m.persistence.observed = false)
    (other : ∀ c id n role, i ≠ .execute c id n role)
    (ran : @Fvapi.Store.ModelIO.action Held (Held.world hash) m i = .error (.operation e m')) :
    (m' = m ∨ m' = { m with acquisition := none }) ∧ i ≠ .cleanupEnd ∨
      i = .cleanupEnd ∧ m' = { m with cleanupCompleted := true } := by
  letI := Held.world hash
  suffices all : Fails (fun f => ∀ e m', f = .operation e m' →
      (m' = m ∨ m' = { m with acquisition := none }) ∧ i ≠ .cleanupEnd ∨
        i = .cleanupEnd ∧ m' = { m with cleanupCompleted := true })
      (@Fvapi.Store.ModelIO.action Held (Held.world hash) m i) by
    rw [ran] at all
    exact all _ _ rfl
  have quiet : ∀ (post : FailureOf Held → Prop) (s : MachineOf Held) (hook role : String)
      (event : Unit → Fvapi.Json.Value), s.persistence.observed = false →
      Fails post (@Fvapi.Store.ModelIO.emit Held (Held.world hash) s hook role event) := by
    intro post s hook role event unseen
    rw [emit_unseen unseen]
    trivial
  cases i
  case execute c id n role => exact absurd rfl (other c id n role)
  case «initialize» => exact (trivial : True)
  case adopt => exact (trivial : True)
  case sealRoot => exact (trivial : True)
  case cleanupEnd =>
    unfold Fvapi.Store.ModelIO.action
    dsimp only
    breaks
    all_goals exact .inr ⟨rfl, rfl⟩
  case equalBytes path bytes =>
    unfold Fvapi.Store.ModelIO.action
    dsimp only
    refine fails_bind ?_ fun _ _ => ?_
    · change Fails _ (Fvapi.Store.Held.reused m path)
      cases read : Fvapi.Store.Held.reused m path with
      | ok _ => trivial
      | error f =>
        intro e m' same
        cases same
        exact .inl ⟨.inl (reused_breaks read), by simp⟩
    · breaks
      all_goals exact .inl ⟨.inl rfl, by simp⟩
  all_goals
    unfold Fvapi.Store.ModelIO.action
    dsimp only
    breaks
  all_goals first
    | (exact quiet _ _ _ _ _ unseen)
    | (exact .inl ⟨.inl rfl, by simp⟩)
    | (exact .inl ⟨.inr rfl, by simp⟩)

/-- A call's issue marks a replacement of CURRENT, + takes nothing from a source that is empty. -/
theorem issue_lasting {c : ModelIO.Call} {role : String} {fault : Option ModelFaults.Result}
    (steady : Steady root m)
    (ran : @issue Held (Held.world hash) m c role = .ok (m', fault)) :
    lasting { m' with currentAttempted := false } = lasting { m with currentAttempted := false } ∧
      m'.program = m.program ∧ (m'.currentAttempted = true ↔ m.currentAttempted = true ∨
        ∃ source generation number, c = .replaceCurrent source generation number) := by
  letI := Held.world hash
  unfold issue at ran
  rw [count_unseen steady.unseen] at ran
  have started : ∀ s, Fvapi.Store.ModelIO.executeStart m c = .ok s →
      lasting { s with currentAttempted := false } = lasting { m with currentAttempted := false } ∧
      s.program = m.program ∧ (s.currentAttempted = true ↔ m.currentAttempted = true ∨
        ∃ source generation number, c = .replaceCurrent source generation number) := by
    intro s start
    refine yields_of (post := fun s => lasting { s with currentAttempted := false } =
      lasting { m with currentAttempted := false } ∧ s.program = m.program ∧
        (s.currentAttempted = true ↔ m.currentAttempted = true ∨
          ∃ source generation number, c = .replaceCurrent source generation number)) ?_ start
    have dry : ∀ purpose, lasting { Fvapi.Store.ModelIO.consumeSource m purpose with
        currentAttempted := false } = lasting { m with currentAttempted := false } := by
      intro purpose
      cases purpose <;> simp [Fvapi.Store.ModelIO.consumeSource, lasting, steady.ids,
        steady.cursors, steady.temporaries, steady.instances]
    have plain' : ∀ purpose, (Fvapi.Store.ModelIO.consumeSource m purpose).program = m.program ∧
        (Fvapi.Store.ModelIO.consumeSource m purpose).currentAttempted = m.currentAttempted := by
      intro purpose
      cases purpose <;> exact ⟨rfl, rfl⟩
    cases c
    case replaceCurrent source generation number =>
      exact ⟨rfl, rfl, by simp⟩
    all_goals
      unfold Fvapi.Store.ModelIO.executeStart Fvapi.Store.ModelIO.randomPurpose
      dsimp only
      exits
    all_goals first
      | (exact ⟨rfl, rfl, by simp⟩)
      | (exact ⟨dry _, (plain' _).1, by simp [(plain' _).2]⟩)
  cases start : Fvapi.Store.ModelIO.executeStart m c with
  | error e => rw [start] at ran; cases ran
  | ok s =>
    have facts := started s start
    rw [start] at ran
    have unseen : @World.observed Held (Held.world hash) s = false := by
      have := facts.1
      simp only [lasting, Prod.mk.injEq] at this
      exact this.1.2.1.trans steady.unseen
    have ran : (if !@World.observed Held (Held.world hash) s then
        (.ok (s, none) : Except (FailureOf Held) (MachineOf Held × Option ModelFaults.Result))
          else _) = .ok (m', fault) := ran
    rw [unseen] at ran
    cases ran
    exact facts

theorem draw_lasting {bytes : Bytes} {value : Nat}
    (took : Fvapi.Store.Held.draw m bytes = .ok (m', value)) :
    lasting m' = lasting m ∧ m'.program = m.program := by
  unfold Fvapi.Store.Held.draw at took
  by_cases taped : m.persistence.taped = true
  · rw [ite_eq_left taped] at took
    split at took
    · split at took
      · cases took
        exact ⟨rfl, rfl⟩
      · cases took
    · cases took
  · rw [ite_eq_right taped] at took
    dsimp only at took
    generalize (if m.entropyOffset = 0 then bytes else joined m.persistence.drawn bytes) = drawn
      at took
    by_cases small : drawn.size < 16
    · rw [ite_eq_left small] at took
      cases took
      exact ⟨rfl, rfl⟩
    · rw [ite_eq_right small] at took
      cases took
      exact ⟨rfl, rfl⟩

theorem take_lasting {c : ModelIO.Call} {reply : Files.Reply} {value : Nat}
    (took : Held.take m c reply = some (.ok (m', value))) :
    lasting m' = lasting m ∧ m'.program = m.program := by
  have opens : ∀ {path slot role : String} {file : Nat} {s : MachineOf Held} {v : Nat},
      Fvapi.Store.Held.opened m path slot role file = some (s, v) →
      lasting s = lasting m ∧ s.program = m.program := by
    intro path slot role file s v is
    unfold Fvapi.Store.Held.opened at is
    split at is
    · cases is
    · cases is
      exact ⟨rfl, rfl⟩
  unfold Held.take at took
  dsimp only at took
  split at took
  case h_1 => cases took
  case h_2 => cases took
  case h_3 | h_4 =>
    obtain ⟨⟨s, v⟩, is, same⟩ := Option.map_eq_some_iff.mp took
    cases same
    exact opens is
  case h_5 =>
    obtain ⟨⟨s, v⟩, is, same⟩ := Option.map_eq_some_iff.mp took
    cases same
    have := opens is
    split <;> exact this
  case h_6 =>
    obtain ⟨found, is, same⟩ := Option.map_eq_some_iff.mp took
    cases same
    exact ⟨rfl, rfl⟩
  case h_7 =>
    obtain ⟨found, is, same⟩ := Option.bind_eq_some_iff.mp took
    split at same
    · cases same
    · cases same
      exact ⟨rfl, rfl⟩
  case h_8 =>
    obtain ⟨found, is, same⟩ := Option.bind_eq_some_iff.mp took
    split at same
    · cases same
    · cases same
      exact ⟨rfl, rfl⟩
  case h_9 =>
    obtain ⟨found, is, same⟩ := Option.map_eq_some_iff.mp took
    cases same
    exact ⟨rfl, rfl⟩
  case h_10 =>
    obtain ⟨found, is, same⟩ := Option.map_eq_some_iff.mp took
    cases same
    exact ⟨rfl, rfl⟩
  all_goals first | (cases took; done) | skip
  all_goals first
    | (cases took; exact ⟨rfl, rfl⟩)
    | (split at took
       · cases took
       · exact draw_lasting (Option.some.inj took))

theorem settle_lasting {c : ModelIO.Call} {id count : Nat} {role : String}
    {result : Except RuntimeError (MachineOf Held × Nat)} (steady : Steady root m)
    (kept : ∀ s value, result = .ok (s, value) → lasting s = lasting m) :
    lasting (@settle Held (Held.world hash) m c id count role result) = lasting m := by
  letI := Held.world hash
  cases result with
  | error failure =>
    have closed : lasting (Fvapi.Store.ModelIO.closeFailed m c) = lasting m := by
      unfold Fvapi.Store.ModelIO.closeFailed
      split
      · split <;> rfl
      · rfl
    show lasting (Fvapi.Store.ModelIO.callFailure m c id count role failure) = _
    unfold Fvapi.Store.ModelIO.callFailure
    simp only [count_unseen steady.unseen, Id.run, pure]
    generalize Fvapi.Store.ModelIO.closeFailed m c = s at closed
    rw [← closed]
    repeat' split
    all_goals rfl
  | ok pair =>
    obtain ⟨s, value⟩ := pair
    have same := kept s value rfl
    have unseen : s.persistence.observed = false := by
      simp only [lasting, Prod.mk.injEq] at same
      exact same.1.2.1.trans steady.unseen
    show lasting (Fvapi.Store.ModelIO.callProgress (@Fvapi.Store.ModelIO.updateCount Held
      (Held.world hash) s (callName c) role (some true)) c id count role value) = _
    rw [count_unseen unseen, ← same]
    unfold Fvapi.Store.ModelIO.callProgress
    simp only [Id.run, pure]
    repeat' split
    all_goals rfl

/-- One turn: no more changes than whether the run has installed what it was for + whether CURRENT's
replacement was asked for. -/
theorem turn_lasting {sick : Prop} {k k' : Kernel} (steady : Steady root m)
    (turn : Turn hash sick m k m' k') :
    lasting { m' with currentAttempted := false, installed := false } =
      lasting { m with currentAttempted := false, installed := false } ∧
    (m'.currentAttempted = true ↔ m.currentAttempted = true ∨
      ∃ source generation number id n role rest, m.program =
        .execute (.replaceCurrent source generation number) id n role :: rest) := by
  cases turn with
  | inner _ head other ran =>
    have same := action_lasting (by exact steady.unseen) other ran
    simp only [lasting, Prod.mk.injEq, and_true] at same ⊢
    refine ⟨⟨same.1, same.2.1, same.2.2.1, same.2.2.2.1⟩, ?_⟩
    rw [same.2.2.2.2]
    refine ⟨.inl, fun is => is.resolve_right ?_⟩
    rintro ⟨source, generation, number, id, n, role, rest', head'⟩
    rw [head] at head'
    cases head'
    exact other _ _ _ _ rfl
  | call _ head issued asks inside _ took =>
    rename_i s c id n role rest fault libc reply result _ _
    obtain ⟨same, _, attempted⟩ := issue_lasting (steady.program _) issued
    have steady1 := (steady.program _).with same
    have settled := settle_lasting (hash := hash) (c := c) (id := id) (count := n) (role := role)
      steady1 fun s value is => (take_lasting (took.trans (congrArg some is))).1
    simp only [lasting, Prod.mk.injEq, and_true, true_and] at settled same ⊢
    refine ⟨⟨⟨settled.1.1.trans same.1.1, settled.1.2.1.trans same.1.2.1,
      settled.1.2.2.1.trans same.1.2.2.1, settled.1.2.2.2.trans same.1.2.2.2⟩,
      ⟨settled.2.1.1.trans same.2.1.1,
      settled.2.1.2.1.trans same.2.1.2.1, settled.2.1.2.2.1.trans same.2.1.2.2.1,
      settled.2.1.2.2.2.trans same.2.1.2.2.2⟩, settled.2.2.1.trans same.2.2.1,
      settled.2.2.2.1.trans same.2.2.2.1⟩, ?_⟩
    rw [settled.2.2.2.2.1, attempted, head]
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨source, generation, number, rfl⟩
      exact ⟨source, generation, number, _, _, _, _, rfl⟩
    · rintro ⟨source, generation, number, _, _, _, _, is⟩
      cases is
      exact ⟨source, generation, number, rfl⟩

theorem Steady.turn {sick : Prop} {k k' : Kernel} (steady : Steady root m)
    (turn : Turn hash sick m k m' k') : Steady root m' := steady.with (turn_lasting steady turn).1

end Steady

/-! A run up to its next call. -/

section Runs

variable (hash : Hash)

/-- Instructions alone, no call, lead from one machine to the other. -/
inductive Inner : MachineOf Held → MachineOf Held → Prop
  | refl (m : MachineOf Held) : Inner m m
  | step {m m1 m2 : MachineOf Held} {i : Instruction} {rest : List Instruction} :
      m.stopped = none → m.program = i :: rest → (∀ c id n role, i ≠ .execute c id n role) →
      @Fvapi.Store.ModelIO.action Held (Held.world hash) { m with program := rest } i = .ok m1 →
      Inner m1 m2 → Inner m m2

variable {hash} {sick : Prop} {ask : Kernel → FvapiSpec.StoreNative.Call → Prop}
  {good done : MachineOf Held → Kernel → Prop} {m m' : MachineOf Held} {k : Kernel}
  {root : Files.RootPath}

theorem Inner.turns {P : MachineOf Held → Prop}
    (kept : ∀ {m m' : MachineOf Held}, P m → Turn hash sick m k m' k → P m')
    (inner : Inner hash m m')
    (here : P m) : P m' := by
  induction inner with
  | refl => exact here
  | step going head other ran _ ih => exact ih (kept here (.inner going head other ran))

theorem Inner.told (inner : Inner hash m m') (steady : Steady root m) : Steady root m' ∧
    m'.primaryError = m.primaryError ∧ m'.cleanupCompleted = m.cleanupCompleted ∧
      m'.currentAttempted = m.currentAttempted := by
  induction inner with
  | refl => exact ⟨steady, rfl, rfl, rfl⟩
  | step going head other ran _ ih =>
    have same := action_lasting (by exact steady.unseen) other ran
    have now := ih ((steady.program _).with same)
    simp only [lasting, Prod.mk.injEq, and_true] at same
    exact ⟨now.1, now.2.1.trans same.2.2.1, now.2.2.1.trans same.2.2.2.1,
      now.2.2.2.trans same.2.2.2.2⟩

theorem Inner.trans {m1 m2 : MachineOf Held} (one : Inner hash m m1) (two : Inner hash m1 m2) :
    Inner hash m m2 := by
  induction one with
  | refl => exact two
  | step going head other ran _ ih => exact .step going head other ran (ih two)

theorem Inner.run (inner : Inner hash m m') :
    @ModelIO.run Held (Held.world hash) m = @ModelIO.run Held (Held.world hash) m' := by
  letI := Held.world hash
  induction inner with
  | refl => rfl
  | @step m m1 m2 i rest going head other ran _ ih =>
    have idle : waits m = false := by
      unfold waits
      rw [head]
      cases i <;> first | rfl | exact absurd rfl (other _ _ _ _)
    rw [run_step rfl going idle head, ran]
    exact ih

variable (hash sick ask good done)

/-- What a run comes to: what it was for, its next call, or, on a sick machine, an instruction that
fails. -/
inductive Comes (m : MachineOf Held) (k : Kernel) : Prop
  | reached {m1 : MachineOf Held} : Inner hash m m1 → done m1 k → Comes m k
  | waits {m1 : MachineOf Held} {c : ModelIO.Call} {id n : Nat} {role : String}
      {rest : List Instruction} : Inner hash m m1 → m1.program = .execute c id n role :: rest →
      ¬ done m1 k → Keeps hash sick ask good done m1 k → Comes m k
  | breaks {m1 : MachineOf Held} {i : Instruction} {rest : List Instruction}
      {e : FailureOf Held} : sick → Inner hash m m1 → m1.program = i :: rest →
      (∀ c id n role, i ≠ .execute c id n role) →
      @Fvapi.Store.ModelIO.action Held (Held.world hash) { m1 with program := rest } i = .error e →
      ¬ done m1 k → Going hash m1 → good m1 k → Comes m k

variable {hash sick ask good done}

theorem comes (steady : Steady root m) (keeps : Keeps hash sick ask good done m k) :
    Comes hash sick ask good done m k := by
  induction keeps with
  | reach reached => exact .reached (.refl _) reached
  | on going here fine works next ih =>
    rename_i m k
    by_cases reached : done m k
    · exact .reached (.refl m) reached
    cases head : m.program with
    | nil => exact absurd head going.left
    | cons i rest =>
      by_cases call : ∃ c id n role, i = .execute c id n role
      · obtain ⟨c, id, n, role, rfl⟩ := call
        exact .waits (.refl m) head reached (.on going here fine works next)
      · have other : ∀ c id n role, i ≠ .execute c id n role :=
          fun c id n role is => call ⟨c, id, n, role, is⟩
        cases ran : @Fvapi.Store.ModelIO.action Held (Held.world hash) { m with program := rest }
            i with
        | error e =>
          exact .breaks (works.runs steady.unseen i rest e head other ran) (.refl m) head other ran
            reached going here
        | ok m1 =>
          have turn : Turn hash sick m k m1 k := .inner steady.going head other ran
          rcases ih m1 k turn (steady.turn turn) with
            ⟨inner, is⟩ | ⟨inner, is, not, rest'⟩ | ⟨ill, inner, is, not, broke, still, on, here⟩
          · exact .reached (.step steady.going head other ran inner) is
          · exact .waits (.step steady.going head other ran inner) is not rest'
          · exact .breaks ill (.step steady.going head other ran inner) is not broke still on here

end Runs

/-! The driver's segment: the runs between two calls. -/

section Segment

variable (hash : Hash)

/-- What it comes to, read off its runs; its budget plays no part. -/
inductive Flow (state : Native.State) : Deferred → MachineOf Held → ModelOps.SegmentOf Held → Prop
  | waits {pending : Deferred} {m m' : MachineOf Held} :
      @ModelIO.run Held (Held.world hash) m = .ok m' → @waits Held (Held.world hash) m' = true →
      Flow state pending m (.paused pending m')
  | told {pending : Deferred} {m m' : MachineOf Held} {failure : RuntimeError}
      {response : Native.Response} :
      @ModelIO.run Held (Held.world hash) m = .error (.operation failure m') →
      m'.cleanupCompleted = true →
      ModelOps.failedReply state pending m' failure = .ok response →
      Flow state pending m (.final response)
  | cleans {pending : Deferred} {m m' : MachineOf Held} {failure : RuntimeError}
      {out : ModelOps.SegmentOf Held} :
      @ModelIO.run Held (Held.world hash) m = .error (.operation failure m') →
      m'.cleanupCompleted = false →
      Flow state pending (cleanup m' failure
        (["init", "open", "recover", "close"].contains (textAt pending.header "op"))) out →
      Flow state pending m out
  | refused {pending : Deferred} {m m' : MachineOf Held} {failure : RuntimeError}
      {out : ModelOps.SegmentOf Held} :
      @ModelIO.run Held (Held.world hash) m = .ok m' → @waits Held (Held.world hash) m' = false →
      ModelOps.acquiredTarget pending m' = .error failure →
      Flow state pending (cleanup m' failure true) out → Flow state pending m out
  | stopped {pending pending' : Deferred} {m m' : MachineOf Held} :
      @ModelIO.run Held (Held.world hash) m = .ok m' → @waits Held (Held.world hash) m' = false →
      ModelOps.acquiredTarget pending m' = .ok pending' → m'.stopped.isSome = true →
      Flow state pending m (.paused pending' m')
  | advanced {pending pending' next : Deferred} {m m' m'' : MachineOf Held}
      {out : ModelOps.SegmentOf Held} :
      @ModelIO.run Held (Held.world hash) m = .ok m' → @waits Held (Held.world hash) m' = false →
      ModelOps.acquiredTarget pending m' = .ok pending' →
      ModelOps.advanceEvaluation pending' m' = .ok (next, m'', true) →
      Flow state next m'' out → Flow state pending m out
  | over {pending pending' last : Deferred} {m m' m'' : MachineOf Held} :
      @ModelIO.run Held (Held.world hash) m = .ok m' → @waits Held (Held.world hash) m' = false →
      ModelOps.acquiredTarget pending m' = .ok pending' →
      ModelOps.advanceEvaluation pending' m' = .ok (last, m'', false) →
      Flow state pending m (.final ⟨{ restoreState { last.target with
        config := Fvapi.Store.DevRuntime.ModelOps.spentConfig last.target m'' } (some m'') with
          transferNext := state.transferNext
          replaced := if m''.installed then none else state.replaced }, .value last.header []⟩)

variable {hash}

theorem segment_flow {state : Native.State} {pending : Deferred} {m : MachineOf Held}
    {out : ModelOps.SegmentOf Held}
    (ran : @ModelOps.segment Held (Held.world hash) state pending m = .ok out) :
    Flow hash state { pending with noNormalHeader := false } m out := by
  letI := Held.world hash
  suffices all : ∀ (fuel : Nat) (pending : Deferred) (m : MachineOf Held),
      ModelOps.runSegment fuel state pending m = .ok out → Flow hash state pending m out from
    all _ _ _ ran
  clear ran
  intro fuel
  induction fuel with
  | zero => intro pending m ran; cases ran
  | succ fuel ih =>
    intro pending m ran
    rw [ModelOps.runSegment.eq_2] at ran
    cases went : ModelIO.run m with
    | error e =>
      rw [went] at ran
      cases e with
      | operation failure m' =>
        dsimp only at ran
        by_cases cleaned : m'.cleanupCompleted = true
        · rw [ite_eq_left cleaned] at ran
          cases told : ModelOps.failedReply state pending m' failure with
          | error trap => rw [told] at ran; cases ran
          | ok response =>
            rw [told] at ran
            cases ran
            exact .told went cleaned told
        · rw [ite_eq_right cleaned] at ran
          exact .cleans went (Bool.not_eq_true _ ▸ cleaned) (ih _ _ ran)
      | diagnostic name m' => cases ran
      | usage m' => cases ran
    | ok m' =>
      rw [went] at ran
      dsimp only at ran
      by_cases waiting : waits m' = true
      · rw [ite_eq_left waiting] at ran
        cases ran
        exact .waits went waiting
      · rw [ite_eq_right waiting] at ran
        have waiting := Bool.not_eq_true _ ▸ waiting
        cases took : ModelOps.acquiredTarget pending m' with
        | error failure =>
          rw [took] at ran
          exact .refused went waiting took (ih _ _ ran)
        | ok pending' =>
          rw [took] at ran
          dsimp only at ran
          by_cases stopped : m'.stopped.isSome = true
          · rw [ite_eq_left stopped] at ran
            cases ran
            exact .stopped went waiting took stopped
          · rw [ite_eq_right stopped] at ran
            cases advanced : ModelOps.advanceEvaluation pending' m' with
            | error trap => rw [advanced] at ran; cases ran
            | ok next =>
              obtain ⟨next, m'', more⟩ := next
              rw [advanced] at ran
              cases more with
              | true => exact .advanced went waiting took advanced (ih _ _ ran)
              | false =>
                cases ran
                exact .over went waiting took advanced

/-- What a flow goes on from is what counts. -/
theorem Flow.inner {state : Native.State} {pending : Deferred} {m m' : MachineOf Held}
    {out : ModelOps.SegmentOf Held} (inner : Inner hash m m')
    (flow : Flow hash state pending m out) : Flow hash state pending m' out := by
  have same := inner.run
  cases flow with
  | waits went waiting => exact .waits (same ▸ went) waiting
  | told went cleaned told => exact .told (same ▸ went) cleaned told
  | cleans went cleaned rest => exact .cleans (same ▸ went) cleaned rest
  | refused went waiting took rest => exact .refused (same ▸ went) waiting took rest
  | stopped went waiting took stopped => exact .stopped (same ▸ went) waiting took stopped
  | advanced went waiting took advanced rest =>
    exact .advanced (same ▸ went) waiting took advanced rest
  | over went waiting took advanced => exact .over (same ▸ went) waiting took advanced

end Segment

/-! What a run that goes on may come to. -/

section Going

open FvapiProof.Store.CrashMoves FvapiProof.Store.CrashClose FvapiProof.Store.CrashTable

variable {hash : Hash} {sick : Prop} {ask : Kernel → FvapiSpec.StoreNative.Call → Prop}
  {I : Disk → Prop} {done : MachineOf Held → Kernel → Prop} {m m' : MachineOf Held} {k : Kernel}
  {root : Files.RootPath} {state : Native.State} {pending : Deferred}
  {out : ModelOps.SegmentOf Held}

theorem run_waits {c : ModelIO.Call} {id n : Nat} {role : String} {rest : List Instruction}
    (head : m.program = .execute c id n role :: rest) :
    @waits Held (Held.world hash) m = true ∧ @ModelIO.run Held (Held.world hash) m = .ok m := by
  letI := Held.world hash
  have waiting := execute_waits (σ := Held) rfl head
  refine ⟨waiting, ?_⟩
  rw [run_eq rfl]
  simp only [waiting, Bool.or_true, ↓reduceIte]

theorem run_over (over : m.program = []) :
    @waits Held (Held.world hash) m = false ∧ @ModelIO.run Held (Held.world hash) m = .ok m := by
  letI := Held.world hash
  have idle : waits m = false := by
    unfold waits
    rw [over]
    rfl
  refine ⟨idle, ?_⟩
  rw [run_eq rfl, over]
  simp only [ite_self]

theorem run_breaks {i : Instruction} {rest : List Instruction} {e : FailureOf Held}
    (steady : Steady root m) (head : m.program = i :: rest)
    (other : ∀ c id n role, i ≠ .execute c id n role)
    (broke : @Fvapi.Store.ModelIO.action Held (Held.world hash) { m with program := rest } i =
      .error e) : @ModelIO.run Held (Held.world hash) m = .error e := by
  letI := Held.world hash
  have idle : waits m = false := by
    unfold waits
    rw [head]
    cases i <;> first | rfl | exact absurd rfl (other _ _ _ _)
  rw [run_step rfl steady.going idle head, broke]
  rfl

/-- A machine that fails still has open what it had. -/
theorem _root_.FvapiProof.Store.CrashMoves.At.broken {t : List Open} {rest : List Instruction}
    (at' : At I m k t) (same : (m' = { m with program := rest } ∨
      m' = { { m with program := rest } with acquisition := none }) ∨
        m' = { { m with program := rest } with cleanupCompleted := true }) : At I m' k t := by
  refine ⟨at'.whole, at'.holds, ?_⟩
  rcases same with (rfl | rfl) | rfl <;>
    exact at'.table.keeps rfl rfl rfl rfl at'.table.buffers rfl rfl

/-- What a run that has not failed yet comes to: what it was for, its next call, or a failure behind
which the driver closes what the run had opened. -/
inductive Goes (hash : Hash) (sick : Prop) (ask : Kernel → FvapiSpec.StoreNative.Call → Prop)
    (I : Disk → Prop) (done : MachineOf Held → Kernel → Prop) (state : Native.State)
    (pending : Deferred) (m : MachineOf Held) (k : Kernel) (out : ModelOps.SegmentOf Held) : Prop
  | reached {m1 : MachineOf Held} : Inner hash m m1 → done m1 k → Flow hash state pending m1 out →
      Goes hash sick ask I done state pending m k out
  | waits {m1 : MachineOf Held} {c : ModelIO.Call} {id n : Nat} {role : String}
      {rest : List Instruction} : Inner hash m m1 → m1.program = .execute c id n role :: rest →
      Keeps hash sick ask (Good I) done m1 k → out = .paused pending m1 →
      Goes hash sick ask I done state pending m k out
  | fails {m1 m2 : MachineOf Held} {i : Instruction} {rest : List Instruction} {e : RuntimeError}
      {t : List Open} : sick → Inner hash m m1 → m1.program = i :: rest →
      (∀ c id n role, i ≠ .execute c id n role) →
      @Fvapi.Store.ModelIO.action Held (Held.world hash) { m1 with program := rest } i =
        .error (.operation e m2) → At I m1 k t → At I m2 k t →
      (m2 = { m1 with program := rest } ∨
        m2 = { { m1 with program := rest } with acquisition := none }) →
      Flow hash state pending (cleanup m2 e
        (["init", "open", "recover", "close"].contains (textAt pending.header "op"))) out →
      Goes hash sick ask I done state pending m k out

theorem goes (steady : Steady root m) (first : m.primaryError = none)
    (whole : m.cleanupCompleted = false) (keeps : Keeps hash sick ask (Good I) done m k)
    (flow : Flow hash state pending m out) : Goes hash sick ask I done state pending m k out := by
  rcases comes steady keeps with ⟨inner, is⟩ | ⟨inner, head, going, rest⟩ |
    ⟨ill, inner, head, other, broke, going, _, t, at'⟩
  · exact .reached inner is (flow.inner inner)
  · obtain ⟨waiting, ran⟩ := run_waits (hash := hash) head
    cases flow.inner inner with
    | waits went _ =>
      rw [ran] at went
      cases went
      exact .waits inner head rest rfl
    | told went => rw [ran] at went; cases went
    | cleans went => rw [ran] at went; cases went
    | refused went idle => rw [ran] at went; cases went; rw [waiting] at idle; cases idle
    | stopped went idle => rw [ran] at went; cases went; rw [waiting] at idle; cases idle
    | advanced went idle => rw [ran] at went; cases went; rw [waiting] at idle; cases idle
    | over went idle => rw [ran] at went; cases went; rw [waiting] at idle; cases idle
  · rename_i m1 i rest e
    obtain ⟨steady1, told⟩ := inner.told steady
    rw [first, whole] at told
    have ran := run_breaks steady1 head other broke
    cases flow.inner inner with
    | waits went _ => rw [ran] at went; cases went
    | refused went idle => rw [ran] at went; cases went
    | stopped went idle => rw [ran] at went; cases went
    | advanced went idle => rw [ran] at went; cases went
    | over went idle => rw [ran] at went; cases went
    | told went cleaned _ =>
      rw [ran] at went
      cases went
      rcases action_breaks (by exact steady1.unseen) other broke with ⟨rfl | rfl, _⟩ | ⟨rfl, _⟩
      · exact absurd (cleaned.symm.trans told.2.1) (by decide)
      · exact absurd (cleaned.symm.trans told.2.1) (by decide)
      · unfold Fvapi.Store.ModelIO.action at broke
        simp only [told.1] at broke
        cases broke
    | cleans went cleaned rest' =>
      rw [ran] at went
      cases went
      rcases action_breaks (by exact steady1.unseen) other broke with ⟨same, _⟩ | ⟨_, rfl⟩
      · exact .fails ill inner head other broke at' (at'.broken (.inl same)) same rest'
      · cases cleaned

end Going

end FvapiProof.Store.CrashDriver
