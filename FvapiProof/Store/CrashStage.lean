import FvapiProof.Store.CrashLock

open private Fvapi.Store.ModelIO.action from Fvapi.Store.ModelIO

/-! U4B, B5: a run of the engine that waits for an answer (contract `docs/contracts/U4B-native.md` §
4, N4, O5). `Stage`: within one piece of its program it goes on, or it has failed + closes what it
had open; `Hears`: what it comes to from there, up to its next call. -/
namespace FvapiProof.Store.CrashStage

open Fvapi.Store Fvapi.Store.ModelIO Fvapi.Sys Fvapi.Store.DevRuntime
open FvapiSpec.StoreNative (Kernel Reply fatal selects)
open FvapiRef.Store.NativeCalls
open FvapiProof.Store.CrashTurn FvapiProof.Store.CrashAnswer FvapiProof.Store.CrashTable
  FvapiProof.Store.CrashMoves FvapiProof.Store.CrashClose FvapiProof.Store.CrashDriver
  FvapiProof.Store.CrashExcuse FvapiProof.Store.CrashFlow FvapiProof.Store.CrashLock

section Batch

variable {hash : Hash} {m m' : MachineOf Held} {k k' : Kernel} {t : List CrashTable.Open}
  {root : Files.RootPath} {heard : List (FvapiSpec.StoreNative.Call × Reply)} {inode : Nat}
  {I : Disk → Prop}

/-- What a batch's run keeps: the store's lock, through a descriptor of this file that no
instruction ahead closes, + whether CURRENT was to be replaced. -/
structure Batch (inode : Nat) (heard : List (FvapiSpec.StoreNative.Call × Reply))
    (m : MachineOf Held) (k : Kernel) : Prop where
  lets : m.program.all lets = true
  lock : ∃ held ∈ k.held, k.locked = some held.file ∧ held.inode = inode
  attempted : m.currentAttempted = heard.any fun call => selects call.1

theorem Batch.inner (batch : Batch inode heard m k) (steady : Steady root m)
    (inner : Inner hash m m') :
    Batch inode heard m' k := by
  induction inner with
  | refl => exact batch
  | step going head other ran _ ih =>
    have same := action_lasting (by exact steady.unseen) other ran
    have here := batch.lets
    rw [head] at here
    refine ih ⟨action_lets (by exact steady.unseen) other here ran, batch.lock, ?_⟩
      ((steady.program _).with same)
    simp only [lasting, Prod.mk.injEq, and_true] at same
    exact same.2.2.2.2.trans batch.attempted

/-- One answer on. -/
theorem Batch.hears {libc : Files.Call} {reply : Files.Reply} (batch : Batch inode heard m k)
    (fair : Fair root heard m) (at' : At I m k t) (answer : Heard hash m k libc reply m' k')
    (only : selects (callOf libc) = true → ∃ directory source target,
      callOf libc = .replace directory source target) :
    Batch inode ((callOf libc, replyOf reply) :: heard) m' k' := by
  have turn := answer.turn (sick := True) fair.steady.going (.inl trivial)
  obtain ⟨held, here, locked, same⟩ := batch.lock
  obtain ⟨lets', locked'⟩ :=
    turn_locked fair.steady fair.first fair.shapely at' batch.lets locked turn
  obtain ⟨held', here', file, inode'⟩ := after_holds answer.inside here fun file is closed => by
    have inside := answer.inside
    rw [is] at inside
    exact close_frees inside (closed ▸ locked')
  refine ⟨lets', ⟨held', here', by rw [file]; exact locked', inode'.trans same⟩, ?_⟩
  obtain ⟨c, id, n, role, rest, s, fault, head, _, asks⟩ := answer.asks
  rw [List.any_cons, ← batch.attempted, Bool.eq_iff_iff, Bool.or_eq_true,
    (turn_lasting fair.steady turn).2]
  constructor
  · rintro (before | ⟨source, generation, number, id', n', role', rest', head'⟩)
    · exact .inr before
    · rw [head] at head'
      cases head'
      exact .inl (current_selects asks ⟨_, _, _, rfl⟩)
  · rintro (is | before)
    · obtain ⟨_, _, _, replace⟩ := only is
      obtain ⟨source, generation, number, rfl⟩ := replace_request asks replace
      exact .inr ⟨source, generation, number, id, n, role, rest, head⟩
    · exact .inl before

/-- Its lock is the one that the machine knows of. -/
theorem Batch.latched (batch : Batch inode heard m' k) (at' : At I m k t) :
    ∃ o ∈ t, o.latched = true ∧ o.inode = inode := by
  obtain ⟨held, here, locked, same⟩ := batch.lock
  rcases at'.table.lock with ⟨_, free, _⟩ | ⟨o, inside, latched, _, is⟩
  · rw [free] at locked
    cases locked
  · have file : held.file = o.file := Option.some.inj (locked.symm.trans is)
    have found := List.mem_of_find?_eq_some (at'.table.held o inside)
    have one := once_eq (f := FvapiSpec.StoreNative.Descriptor.file) at'.table.sole here found file
    exact ⟨o, inside, latched, by rw [← same, one]⟩

end Batch

/-- A call within a piece gives no file the name CURRENT. -/
theorem _root_.FvapiProof.Store.CrashTurn.Fine.calm
    {ask : Kernel → FvapiSpec.StoreNative.Call → Prop}
    {name : String} {k : Kernel} {call : FvapiSpec.StoreNative.Call} (fine : Fine ask name k call) :
    selects call = false := by
  rcases fine.careful with careful | ⟨directory, rfl, _⟩
  · cases call <;> first
      | rfl
      | exact careful.elim
      | exact beq_eq_false_iff_ne.mpr careful.2.1
  · rfl

section Stage

variable (hash : Hash) (root : Files.RootPath) (ask : Kernel → FvapiSpec.StoreNative.Call → Prop)
  (I : Disk → Prop) (done : MachineOf Held → Kernel → Prop) (lock : Option Nat)

/-- A run that waits for an answer, on the way to `done` or on its way out. `lock` = the file of the
store's lock where a failure leaves the store in hand (a batch's), `none` where it closes all. -/
inductive Stage (heard : List (FvapiSpec.StoreNative.Call × Reply)) (m : MachineOf Held)
    (k : Kernel) : Prop
  | going : Fair root heard m → (∀ call ∈ heard, fatal call.1 call.2 = false) →
      (∀ inode, lock = some inode → Batch inode heard m k) →
      Keeps hash True ask (Good I) done m k → Stage heard m k
  | cleaning {e : RuntimeError} {t0 : List CrashTable.Open} {k0 : Kernel} : Excused heard →
      Cleaning root m → (∀ inode, lock = some inode →
        (∃ o ∈ t0, o.latched = true ∧ o.inode = inode) ∧
          m.currentAttempted = heard.any fun call => selects call.1) →
      Keeps hash True Closing (Good I) (Cleaned I e lock.isNone t0 k0) m k → Stage heard m k

/-- One that has failed, what it closes closed: its error is told. -/
structure Failed (heard : List (FvapiSpec.StoreNative.Call × Reply)) (m : MachineOf Held)
    (k : Kernel) (state : Native.State) (pending : Deferred) (out : ModelOps.SegmentOf Held) :
    Prop where
  steady : Steady root m
  idle : m.installed = false
  excused : Excused heard
  left : ∃ t, At I m k t ∧ (lock = none → t = []) ∧
    ∀ inode, lock = some inode → ∃ o ∈ t, o.latched = true ∧ o.inode = inode
  attempted : lock.isSome = true → m.currentAttempted = heard.any fun call => selects call.1
  told : ∃ failure response, ModelOps.failedReply state pending m failure = .ok response ∧
    out = .final response

/-- What a run comes to from `m` on. -/
inductive Hears (heard : List (FvapiSpec.StoreNative.Call × Reply)) (m : MachineOf Held)
    (k : Kernel) (state : Native.State) (pending : Deferred) (out : ModelOps.SegmentOf Held) : Prop
  | waits {m1 : MachineOf Held} {c : ModelIO.Call} {id n : Nat} {role : String}
      {rest : List Instruction} : m1.program = .execute c id n role :: rest →
      Stage hash root ask I done lock heard m1 k → out = .paused pending m1 →
      Hears heard m k state pending out
  | reached {m1 : MachineOf Held} : Inner hash m m1 → Fair root heard m1 →
      (∀ call ∈ heard, fatal call.1 call.2 = false) →
      (∀ inode, lock = some inode → Batch inode heard m1 k) → done m1 k →
      Flow hash state pending m1 out → Hears heard m k state pending out
  | failed {m1 : MachineOf Held} : Failed root I lock heard m1 k state pending out →
      Hears heard m k state pending out

variable {hash root ask I done lock}
variable {heard : List (FvapiSpec.StoreNative.Call × Reply)} {m m' : MachineOf Held} {k k' : Kernel}
  {state : Native.State} {pending : Deferred} {out : ModelOps.SegmentOf Held} {libc : Files.Call}
  {reply : Files.Reply}

theorem shutting {e : RuntimeError} {t0 : List CrashTable.Open} {k0 : Kernel} {attempted : Bool}
    (excused : Excused heard) (batch : ∀ inode, lock = some inode →
      (∃ o ∈ t0, o.latched = true ∧ o.inode = inode) ∧
        attempted = heard.any fun call => selects call.1)
    (shuts : Shuts hash True Closing I e lock.isNone t0 k0 k root attempted state pending out) :
    Hears hash root ask I done lock heard m k state pending out := by
  cases shuts with
  | waits cleaning same head keeps is =>
    exact .waits head
      (.cleaning excused cleaning (fun inode held => same ▸ batch inode held) keeps) is
  | told steady idle same at' closed kept _ _ _ told is =>
    refine .failed ⟨steady, idle, excused, ⟨_, at', fun none' => closed (by rw [none']; rfl),
      fun inode held => ?_⟩, fun some' => ?_, _, _, told, is⟩
    · obtain ⟨⟨o, inside, latched, inode'⟩, _⟩ := batch inode held
      exact ⟨o, kept (by rw [held]; rfl) o inside latched, latched, inode'⟩
    · obtain ⟨inode, held⟩ := Option.isSome_iff_exists.mp some'
      exact same.trans (batch inode held).2

/-- From a piece's first instruction, or behind an answer that ends nothing. -/
theorem begins (fair : Fair root heard m) (calm : ∀ call ∈ heard, fatal call.1 call.2 = false)
    (batch : ∀ inode, lock = some inode → Batch inode heard m k) (alive : Alive k)
    (keeps : Keeps hash True ask (Good I) done m k)
    (op : ["init", "open", "recover", "close"].contains (textAt pending.header "op") = lock.isNone)
    (flow : Flow hash state pending m out) :
    Hears hash root ask I done lock heard m k state pending out := by
  cases fair.steps alive keeps flow with
  | reached inner fair1 is flow =>
    exact .reached inner fair1 calm (fun inode held =>
      (batch inode held).inner fair.steady inner) is flow
  | waits inner fair1 head keeps is =>
    exact .waits head
      (.going fair1 calm (fun inode held => (batch inode held).inner fair.steady inner)
      keeps) is
  | fails _ every excused inner at1 _ shuts =>
    rw [op] at every
    subst every
    exact shutting excused (fun inode held =>
      ⟨((batch inode held).inner fair.steady inner).latched at1,
      (batch inode held).attempted⟩) shuts

/-- What an answer makes of a run that has not failed yet. -/
theorem answered {I0 : Disk → Prop} (fair : Fair root heard m)
    (calm : ∀ call ∈ heard, fatal call.1 call.2 = false)
    (batch : ∀ inode, lock = some inode → Batch inode heard m k) (good : Good I0 m k)
    (alive : Alive k) (legal : FvapiSpec.StoreNative.Legal k (callOf libc))
    (only : lock.isSome = true → selects (callOf libc) = true → ∃ directory source target,
      callOf libc = .replace directory source target)
    (shape : ∀ {m k i rest}, done m k → m.program = i :: rest → ∃ c, i = .before c)
    (answer : Heard hash m k libc reply m' k') (keeps : Keeps hash True ask (Good I) done m' k')
    (op : ["init", "open", "recover", "close"].contains (textAt pending.header "op") = lock.isNone)
    (flow : Flow hash state pending m' out) :
    Hears hash root ask I done lock ((callOf libc, replyOf reply) :: heard) m' k' state pending
      out := by
  obtain ⟨t, at'⟩ := good
  have fair' := fair.answer answer
  have alive' := after_alive alive answer.inside
  have batch' : ∀ inode, lock = some inode →
      Batch inode ((callOf libc, replyOf reply) :: heard) m' k' := fun inode held =>
    (batch inode held).hears fair at' answer (only (by rw [held]; rfl))
  cases fatal' : fatal (callOf libc) (replyOf reply) with
  | false =>
    refine begins fair' (fun call inside => ?_) batch' alive' keeps op flow
    rcases List.mem_cons.mp inside with rfl | inside
    · exact fatal'
    · exact calm call inside
  | true =>
    obtain ⟨e, after'⟩ := fair.ends answer legal fatal'
    obtain ⟨e, all, t, m1, m2, every, excused, inner, at1, _, shuts⟩ :=
      (fair'.steps alive' keeps flow).ends after' shape
    rw [op] at every
    subst every
    exact shutting excused (fun inode held =>
      ⟨((batch' inode held).inner fair'.steady inner).latched
      at1, (batch' inode held).attempted⟩) shuts

theorem Stage.hears (stage : Stage hash root ask I done lock heard m k) (alive : Alive k)
    (shape : ∀ {m k i rest}, done m k → m.program = i :: rest → ∃ c, i = .before c)
    (answer : Heard hash m k libc reply m' k')
    (op : ["init", "open", "recover", "close"].contains (textAt pending.header "op") = lock.isNone)
    (flow : Flow hash state pending m' out) :
    Hears hash root ask I done lock ((callOf libc, replyOf reply) :: heard) m' k' state pending
      out := by
  obtain ⟨c, id, n, role, rest, _, _, head, _, _⟩ := answer.asks
  cases stage with
  | going fair calm batch keeps =>
    have next := keeps.next fun is => by
      obtain ⟨_, same⟩ := shape is head
      cases same
    have fine := next.2.2.1 libc answer.asks
    exact answered fair calm batch next.2.1 alive fine.legal (fun _ is => by
      rw [fine.calm] at is
      cases is) shape answer
        (next.2.2.2.2 _ _ (answer.turn fair.steady.going (.inl trivial))) op flow
  | cleaning excused cleaning batch keeps =>
    have next := keeps.next fun is => by
      rw [is.program] at head
      cases head
    have turn := answer.turn (sick := True) cleaning.steady.going (.inl trivial)
    have fine := next.2.2.1 libc answer.asks
    obtain ⟨file, is⟩ := fine.asked
    obtain ⟨cleaning', attempted⟩ := cleaning.turn turn
    refine shutting (is ▸ excused.close file _) (fun inode held => ⟨(batch inode held).1, ?_⟩)
      (keeps_shuts cleaning' (next.2.2.2.2 _ _ turn) flow)
    rw [attempted, (batch inode held).2, List.any_cons, fine.calm, Bool.false_or]

/-- The call that it waits for is one that it may issue; behind an answer that it does not survive,
a close. -/
theorem Stage.fine [Closes ask] (stage : Stage hash root ask I done lock heard m k)
    (shape : ∀ {m k i rest}, done m k → m.program = i :: rest → ∃ c, i = .before c)
    {c : ModelIO.Call} {id n : Nat} {role : String} {rest : List Instruction}
    (head : m.program = .execute c id n role :: rest) :
    Steady root m ∧ Going hash m ∧ Good I m k ∧
      (∀ libc, Asks hash m libc → Fine ask root.name k (callOf libc)) ∧
      ((∃ call ∈ heard, fatal call.1 call.2 = true) → ∀ libc, Asks hash m libc →
        ∃ file, callOf libc = .close file) := by
  cases stage with
  | going fair calm batch keeps =>
    have next := keeps.next fun is => by
      obtain ⟨_, same⟩ := shape is head
      cases same
    refine ⟨fair.steady, next.1, next.2.1, fair.steady.root ▸ next.2.2.1, ?_⟩
    rintro ⟨call, inside, is⟩
    rw [calm call inside] at is
    cases is
  | cleaning excused cleaning batch keeps =>
    have next := keeps.next fun is => by
      rw [is.program] at head
      cases head
    refine ⟨cleaning.steady, next.1, next.2.1, fun libc asks => ?_, fun _ libc asks =>
      (next.2.2.1 libc asks).asked⟩
    obtain ⟨legal, proper, asked, careful⟩ := next.2.2.1 libc asks
    obtain ⟨file, is⟩ := asked
    exact ⟨legal, cleaning.steady.root ▸ proper, is ▸ Closes.close k file,
      cleaning.steady.root ▸ careful⟩

/-- The one call by a path is the parent's. -/
theorem asks_parent (steady : Steady root m) {path : String}
    (asks : Asks hash m (.openParent path)) :
    path = root.parent := by
  obtain ⟨c, id, n, role, rest, s, fault, _, issued, asks⟩ := asks
  rw [parent_request asks rfl]
  have told := (issue_lasting (steady.program rest) issued).1
  simp only [lasting, Prod.mk.injEq] at told
  exact congrArg Files.RootPath.parent (told.1.1.trans steady.root)

end Stage

end FvapiProof.Store.CrashStage
