import FvapiProof.Store.CrashTable
import FvapiProof.Store.NativeRun

open private Fvapi.Store.ModelIO.action Fvapi.Store.ModelIO.emit Fvapi.Store.ModelIO.updateCount
  Fvapi.Store.ModelIO.executeStart Fvapi.Store.ModelIO.randomPurpose
  Fvapi.Store.ModelIO.callFailure Fvapi.Store.ModelIO.callProgress
  Fvapi.Store.ModelIO.closeFailed Fvapi.Store.ModelIO.retryable from Fvapi.Store.ModelIO

/-! U4B, B5: a run of the store against a kernel, one instruction at a time (contract
`docs/contracts/U4B-native.md` § 4). `Turn`: an instruction carried out, or a call answered in one
of the ways the reviewed kernel text admits. `Keeps sick ask good done`: whatever is answered, the
run comes to `done`; on the way each state is `good` + each call `Fine`, one that `ask` admits.
`sick` = the storage may fail: with it every answer counts + a run may break off, without it the
`Healthy` answers alone + none does. The rest = how one call's turns look, whatever the run counts +
records beside them (`plain`). -/
namespace FvapiProof.Store.CrashTurn

open Fvapi.Store Fvapi.Store.ModelIO Fvapi.Sys
open FvapiSpec.StoreNative (Kernel Legal Healthy Proper Beside after changes selects)
open FvapiRef.Store.NativeCalls
open FvapiProof.Store.CrashCalls (Careful)

/-! Which calls a piece of a program may ask. -/

/-- One that gives nothing but a descriptor back. -/
class Closes (ask : Kernel → FvapiSpec.StoreNative.Call → Prop) : Prop where
  close : ∀ k file, ask k (.close file)

/-- Every one that changes no name + no byte. -/
class Quiet (ask : Kernel → FvapiSpec.StoreNative.Call → Prop) : Prop where
  quiet : ∀ {k call}, changes call = false → ask k call

/-- A draw. -/
class Draws (ask : Kernel → FvapiSpec.StoreNative.Call → Prop) : Prop where
  draws : ∀ {k size}, ask k (.random size)

instance {ask : Kernel → FvapiSpec.StoreNative.Call → Prop} [Quiet ask] : Closes ask :=
  ⟨fun _ _ => Quiet.quiet rfl⟩
instance {ask : Kernel → FvapiSpec.StoreNative.Call → Prop} [Quiet ask] : Draws ask :=
  ⟨Quiet.quiet rfl⟩

export FvapiSpec.StoreNative (Mine)

def Still (_ : Kernel) (call : FvapiSpec.StoreNative.Call) : Prop := changes call = false

def Closing (_ : Kernel) (call : FvapiSpec.StoreNative.Call) : Prop := ∃ file, call = .close file

/-- An evaluation's. -/
def Drawn (_ : Kernel) (call : FvapiSpec.StoreNative.Call) : Prop :=
  (∃ size, call = .random size) ∨ ∃ file, call = .close file

instance {found : FvapiSpec.Store.Image} : Quiet (Mine found) :=
  ⟨fun {_ call} h => by cases call <;> first | trivial | cases h⟩
instance : Quiet Still := ⟨fun h => h⟩
instance : Closes Closing := ⟨fun _ file => ⟨file, rfl⟩⟩
instance : Closes Drawn := ⟨fun _ file => .inr ⟨file, rfl⟩⟩
instance : Draws Drawn := ⟨.inl ⟨_, rfl⟩⟩

/-- What holds as a call is asked; `name` = the store's own in its parent. -/
structure Fine (ask : Kernel → FvapiSpec.StoreNative.Call → Prop) (name : String) (k : Kernel)
    (call : FvapiSpec.StoreNative.Call) : Prop where
  legal : Legal k call
  proper : Proper name k call
  asked : ask k call
  /-- An init's first change apart, no call takes anything lasting from the disk. -/
  careful : Careful k call ∨
    ∃ directory, call = .makeDirectory directory name ∧ Beside k directory

section Turns

variable (hash : Hash) (sick : Prop)

/-- One instruction, or one answered call. -/
inductive Turn : MachineOf Held → Kernel → MachineOf Held → Kernel → Prop
  | inner {m m' : MachineOf Held} {k : Kernel} {i : Instruction} {rest : List Instruction} :
      m.stopped = none → m.program = i :: rest → (∀ call id n role, i ≠ .execute call id n role) →
      @Fvapi.Store.ModelIO.action Held (Held.world hash) { m with program := rest } i = .ok m' →
      Turn m k m' k
  | call {m m' : MachineOf Held} {k k' : Kernel} {c : ModelIO.Call} {id n : Nat} {role : String}
      {rest : List Instruction} {fault : Option ModelFaults.Result} {libc : Files.Call}
      {reply : Files.Reply} {result : Except RuntimeError (MachineOf Held × Nat)} :
      m.stopped = none → m.program = .execute c id n role :: rest →
      @issue Held (Held.world hash) { m with program := rest } c role = .ok (m', fault) →
      Held.request m' c = some libc → k' ∈ after k (callOf libc) (replyOf reply) →
      sick ∨ Healthy k (callOf libc) (replyOf reply) → Held.take m' c reply = some result →
      Turn m k (@settle Held (Held.world hash) m' c id n role result) k'

/-- The libc call that the machine's next turn is. -/
def Asks (m : MachineOf Held) (libc : Files.Call) : Prop :=
  ∃ c id n role rest m' fault, m.program = .execute c id n role :: rest ∧
    @issue Held (Held.world hash) { m with program := rest } c role = .ok (m', fault) ∧
      Held.request m' c = some libc

variable (ask : Kernel → FvapiSpec.StoreNative.Call → Prop)

/-- The program does not end here, a teardown neither; where it comes to a call, there is one that a
kernel answers. -/
structure Going (m : MachineOf Held) : Prop where
  left : m.program ≠ []
  on : m.program ≠ [.cleanupEnd]
  asks : m.persistence.observed = false → ∀ c id n role rest,
    m.program = .execute c id n role :: rest → ∃ libc, Asks hash m libc

theorem going {m : MachineOf Held} {i : Instruction} {rest : List Instruction}
    (head : m.program = i :: rest) (other : i ≠ .cleanupEnd)
    (calm : ∀ c id n role, i ≠ .execute c id n role) : Going hash m where
  left := by rw [head]; exact List.cons_ne_nil _ _
  on := by rw [head]; exact fun same => other (List.cons.inj same).1
  asks := fun _ c id n role rest same => by
    rw [head] at same
    exact absurd (List.cons.inj same).1 (calm c id n role)

/-- A machine whose storage works has an answer to the call. -/
def Served (k : Kernel) (call : FvapiSpec.StoreNative.Call) : Prop :=
  ∃ reply, ∃ k' ∈ after k call (replyOf reply), Healthy k call (replyOf reply)

/-- Unless the storage is sick, the next instruction does not fail + a call has an answer. -/
structure Works (m : MachineOf Held) (k : Kernel) : Prop where
  runs : m.persistence.observed = false → ∀ i rest e, m.program = i :: rest →
    (∀ c id n role, i ≠ .execute c id n role) →
    @Fvapi.Store.ModelIO.action Held (Held.world hash) { m with program := rest } i = .error e →
      sick
  served : ∀ libc, Asks hash m libc → sick ∨ Served k (callOf libc)

/-- Whatever a kernel answers, the run gets to `done`, or it breaks off: a sick machine's alone may.
Up to there every state is good, every call fine. -/
inductive Keeps (good done : MachineOf Held → Kernel → Prop) : MachineOf Held → Kernel → Prop
  | reach {m : MachineOf Held} {k : Kernel} : done m k → Keeps good done m k
  | on {m : MachineOf Held} {k : Kernel} : Going hash m → good m k →
      (∀ libc, Asks hash m libc → Fine ask m.persistence.root.name k (callOf libc)) →
      Works hash sick m k → (∀ m' k', Turn hash sick m k m' k' → Keeps good done m' k') →
      Keeps good done m k

variable {hash} {sick} {ask} {good done more : MachineOf Held → Kernel → Prop} {m : MachineOf Held}
  {k : Kernel}

theorem Keeps.wider {good' : MachineOf Held → Kernel → Prop} (wider : ∀ m k, good m k → good' m k)
    (keeps : Keeps hash sick ask good done m k) : Keeps hash sick ask good' done m k := by
  induction keeps with
  | reach reached => exact .reach reached
  | on going here fine works _ ih => exact .on going (wider _ _ here) fine works ih

/-- One piece of a program after the other. -/
theorem Keeps.then (keeps : Keeps hash sick ask good done m k)
    (rest : ∀ m' k', done m' k' → Keeps hash sick ask good more m' k') :
    Keeps hash sick ask good more m k := by
  induction keeps with
  | reach reached => exact rest _ _ reached
  | on going here fine works _ ih => exact .on going here fine works ih

/-- One turn on. -/
theorem Keeps.next (keeps : Keeps hash sick ask good done m k) (going : ¬ done m k) :
    Going hash m ∧ good m k ∧
      (∀ libc, Asks hash m libc → Fine ask m.persistence.root.name k (callOf libc)) ∧
      Works hash sick m k ∧
      ∀ m' k', Turn hash sick m k m' k' → Keeps hash sick ask good done m' k' := by
  cases keeps with
  | reach reached => exact absurd reached going
  | on left here fine works next => exact ⟨left, here, fine, works, next⟩

theorem Keeps.here (keeps : Keeps hash sick ask good done m k) : done m k ∨ good m k := by
  cases keeps with
  | reach reached => exact .inl reached
  | on _ here _ _ _ => exact .inr here

/-! The one call of a run that gives a file the name CURRENT. -/

/-- A batch's: the replacement. -/
def Swaps (found : FvapiSpec.Store.Image) (k : Kernel) (call : FvapiSpec.StoreNative.Call) : Prop :=
  Mine found k call ∧ ∃ directory source target, call = .replace directory source target

/-- It is the next turn: `ahead` until then, `behind` whatever is answered. -/
structure Renames (ahead behind : MachineOf Held → Kernel → Prop) (m : MachineOf Held)
    (k : Kernel) : Prop where
  here : ahead m k
  head : ∃ c id n role rest, m.program = .execute c id n role :: rest
  going : Going hash m
  asks : ∀ libc, Asks hash m libc → selects (callOf libc) = true ∧ Legal k (callOf libc) ∧
    Proper m.persistence.root.name k (callOf libc) ∧ ask k (callOf libc)
  served : ∀ libc, Asks hash m libc → sick ∨ Served k (callOf libc)
  next : ∀ m' k', Turn hash sick m k m' k' → behind m' k'

/-- It is the next turn but one. -/
structure Nears (ahead behind : MachineOf Held → Kernel → Prop) (m : MachineOf Held) (k : Kernel) :
    Prop where
  here : ahead m k
  head : ∃ c rest, m.program = .before c :: rest
  calm : ∀ libc, ¬ Asks hash m libc
  next : ∀ m' k', Turn hash sick m k m' k' → k' = k ∧
    Renames (hash := hash) (sick := sick) (ask := ask) ahead behind m' k'

theorem Nears.wider {ahead ahead' behind : MachineOf Held → Kernel → Prop}
    (near : Nears (hash := hash) (sick := sick) (ask := ask) ahead behind m k)
    (wider : ∀ m k, ahead m k → ahead' m k) :
    Nears (hash := hash) (sick := sick) (ask := ask) ahead' behind m k where
  here := wider _ _ near.here
  head := near.head
  calm := near.calm
  next := fun m' k' turn =>
    have next := near.next m' k' turn
    ⟨next.1, wider _ _ next.2.here, next.2.head, next.2.going, next.2.asks, next.2.served,
      next.2.next⟩

/-- It stands before an instruction that names the call. -/
theorem Nears.before {ahead behind : MachineOf Held → Kernel → Prop} {i : Instruction}
    {rest : List Instruction}
    (near : Nears (hash := hash) (sick := sick) (ask := ask) ahead behind m k)
    (head : m.program = i :: rest) : ∃ c, i = .before c := by
  obtain ⟨c, _, is⟩ := near.head
  rw [is] at head
  cases head
  exact ⟨c, rfl⟩

end Turns

/-! What a run records beside its work. -/

/-- The machine without its counts, events, numbers of calls + stops, retries, faults + program. -/
def plain (m : MachineOf Held) : MachineOf Held :=
  { m with
    counts := [], events := #[], eventBytes := 0, sequence := 0, occurrences := [], cut := none
    stopped := none, nextStop := 0, nextCall := 0, retries := 0, faults := {}, program := []
    epoch := 0, afterSequence := 0, currentAttempted := false, unkeyedIndex := none
    acknowledged := {} }

section Plain

variable {m m' : MachineOf Held} {hash : Hash}

theorem emit_unseen (unseen : m.persistence.observed = false) (hook role : String)
    (event : Unit → Fvapi.Json.Value) :
    @Fvapi.Store.ModelIO.emit Held (Held.world hash) m hook role event = .ok m := by
  unfold Fvapi.Store.ModelIO.emit
  have : @World.observed Held (Held.world hash) m = false := unseen
  simp only [this, Bool.not_false, ↓reduceIte]
  rfl

theorem count_unseen (unseen : m.persistence.observed = false) (name role : String)
    (success : Option Bool) :
    @Fvapi.Store.ModelIO.updateCount Held (Held.world hash) m name role success = m := by
  unfold Fvapi.Store.ModelIO.updateCount
  have : @World.observed Held (Held.world hash) m = false := unseen
  simp only [this, Bool.not_false, ↓reduceIte]

theorem plain_emit {hook role : String} {event : Unit → Fvapi.Json.Value}
    (ran : @Fvapi.Store.ModelIO.emit Held (Held.world hash) m hook role event = .ok m') :
    plain m' = plain m ∧ m'.program = m.program ∧ m'.retries = m.retries := by
  letI := Held.world hash
  refine NativeRun.yields_of (post := fun m' => plain m' = plain m ∧ m'.program = m.program ∧
    m'.retries = m.retries) ?_ ran
  unfold Fvapi.Store.ModelIO.emit
  repeat' (first
    | (with_reducible apply NativeRun.yields_throw)
    | (with_reducible apply NativeRun.yields_error)
    | (with_reducible apply NativeRun.yields_pure)
    | (with_reducible apply NativeRun.yields_ok)
    | (with_reducible apply NativeRun.yields_bind; intro _ same; try cases same)
    | split
    | (dsimp only))
  all_goals exact ⟨rfl, rfl, rfl⟩

theorem plain_count (hash : Hash) (m : MachineOf Held) (name role : String)
    (success : Option Bool) :
    ∃ counts, @Fvapi.Store.ModelIO.updateCount Held (Held.world hash) m name role success =
      { m with counts } := by
  unfold Fvapi.Store.ModelIO.updateCount
  split
  · exact ⟨m.counts, rfl⟩
  · exact ⟨_, rfl⟩

/-- A call that draws nothing, on its way to the kernel: nothing but what is recorded changes. -/
theorem plain_issue {c : ModelIO.Call} {role : String} {fault : Option ModelFaults.Result}
    (calm : Fvapi.Store.ModelIO.randomPurpose c = none)
    (ran : @issue Held (Held.world hash) m c role = .ok (m', fault)) :
    plain m' = plain m ∧ m'.program = m.program ∧ m'.retries = m.retries := by
  letI := Held.world hash
  unfold issue at ran
  obtain ⟨counts, counted⟩ := plain_count hash m (callName c) role none
  rw [counted] at ran
  have started : ∃ attempted, Fvapi.Store.ModelIO.executeStart { m with counts } c =
      .ok { m with counts, currentAttempted := attempted } := by
    unfold Fvapi.Store.ModelIO.executeStart
    rw [calm]
    dsimp only
    split
    · exact ⟨true, rfl⟩
    · exact ⟨m.currentAttempted, rfl⟩
  obtain ⟨attempted, started⟩ := started
  rw [started] at ran
  refine NativeRun.yields_of (post := fun (m' : MachineOf Held × Option ModelFaults.Result) =>
    plain m'.1 = plain m ∧ m'.1.program = m.program ∧ m'.1.retries = m.retries) ?_ ran
  repeat' (first
    | (with_reducible apply NativeRun.yields_throw)
    | (with_reducible apply NativeRun.yields_error)
    | (with_reducible apply NativeRun.yields_pure)
    | (with_reducible apply NativeRun.yields_ok)
    | (with_reducible apply NativeRun.yields_bind; intro _ same; try cases same)
    | split
    | (dsimp only))
  all_goals exact ⟨rfl, rfl, rfl⟩

/-- Unseen, such a call always gets there. -/
theorem issue_calm {c : ModelIO.Call} (calm : Fvapi.Store.ModelIO.randomPurpose c = none)
    (unseen : m.persistence.observed = false) (role : String) :
    ∃ s, @issue Held (Held.world hash) m c role = .ok (s, none) := by
  letI := Held.world hash
  unfold issue
  obtain ⟨counts, counted⟩ := plain_count hash m (callName c) role none
  rw [counted]
  have started : ∃ attempted, Fvapi.Store.ModelIO.executeStart { m with counts } c =
      .ok { m with counts, currentAttempted := attempted } := by
    unfold Fvapi.Store.ModelIO.executeStart
    rw [calm]
    dsimp only
    split
    · exact ⟨true, rfl⟩
    · exact ⟨m.currentAttempted, rfl⟩
  obtain ⟨attempted, started⟩ := started
  rw [started]
  refine ⟨{ m with counts, currentAttempted := attempted }, ?_⟩
  show (if !m.persistence.observed then _ else _) = _
  rw [unseen]
  rfl

theorem plain_request (m : MachineOf Held) (c : ModelIO.Call) :
    Held.request m c = Held.request (plain m) c := by cases c <;> rfl

theorem same_request (same : plain m' = plain m) (c : ModelIO.Call) :
    Held.request m' c = Held.request m c := by
  rw [plain_request, same, ← plain_request]

/-- Whatever is read off a machine without its records is the same. -/
theorem same_of {α : Type} (same : plain m' = plain m) (f : MachineOf Held → α)
    (reads : ∀ m, f (plain m) = f m) : f m' = f m := by
  rw [← reads m', same, reads m]

theorem same_table {k : Kernel} {t : List CrashTable.Open} (same : plain m' = plain m)
    (table : CrashTable.Table m k t) : CrashTable.Table m' k t :=
  table.keeps (same_of same MachineOf.descriptions fun _ => rfl)
    (same_of same (fun m => m.persistence.entries) fun _ => rfl)
    (same_of same MachineOf.nextDescription fun _ => rfl)
      (same_of same MachineOf.locked fun _ => rfl)
    (by rw [same_of same MachineOf.readBuffers fun _ => rfl]; exact table.buffers) rfl rfl

theorem going_call {c : ModelIO.Call} {libc : Files.Call} {id n : Nat} {role : String}
    {rest : List Instruction} (head : m.program = .execute c id n role :: rest)
    (calm : Fvapi.Store.ModelIO.randomPurpose c = none) (asks : Held.request m c = some libc) :
    Going hash m where
  left := by rw [head]; exact List.cons_ne_nil _ _
  on := by rw [head]; exact fun same => by cases same
  asks := fun unseen c' id' n' role' rest' same => by
    rw [head] at same
    cases same
    obtain ⟨s, issued⟩ := issue_calm (hash := hash) (m :=
      { m with program := rest }) calm unseen role
    refine ⟨libc, c, id, n, role, rest, s, none, head, issued, ?_⟩
    exact ((same_request (plain_issue calm issued).1 c).trans
      (same_request (m := m) (m' := { m with program := rest }) rfl c)).trans asks

end Plain

/-- An instruction that records a call's end + does nothing. -/
inductive Hook : Instruction → Prop
  | after {id : Nat} {name role : String} {occurrence value : Nat} :
      Hook (.after id name role occurrence value)
  | afterError {id : Nat} {name role : String} {occurrence errno : Nat} :
      Hook (.afterError id name role occurrence errno)
  | phase {name : String} : name ≠ "snapshot.installed" → Hook (.phase name)

section Hooks

variable {hash : Hash} {sick : Prop} {ask : Kernel → FvapiSpec.StoreNative.Call → Prop}
  {good done : MachineOf Held → Kernel → Prop} {m : MachineOf Held}
  {k : Kernel} {rest : List Instruction}

theorem hook_ran {m' : MachineOf Held} {i : Instruction} (hook : Hook i)
    (ran : @Fvapi.Store.ModelIO.action Held (Held.world hash) m i = .ok m') :
    plain m' = plain m ∧ m'.program = m.program ∧ m'.retries = m.retries := by
  cases hook with
  | after =>
    unfold Fvapi.Store.ModelIO.action at ran
    exact plain_emit ran
  | afterError =>
    unfold Fvapi.Store.ModelIO.action at ran
    exact plain_emit ran
  | phase other =>
    unfold Fvapi.Store.ModelIO.action at ran
    simp only [other, ↓reduceIte] at ran
    exact plain_emit ran

theorem before_ran {m' : MachineOf Held} {c : ModelIO.Call}
    (ran : @Fvapi.Store.ModelIO.action Held (Held.world hash) m (.before c) = .ok m') :
    plain m' = plain m ∧ (∃ id count role, m'.program = .execute c id count role :: m.program) ∧
      m'.retries = m.retries := by
  unfold Fvapi.Store.ModelIO.action at ran
  have ran := plain_emit ran
  exact ⟨ran.1, ⟨_, _, _, ran.2.1⟩, ran.2.2⟩

/-- What records alone never fails unseen, nor does the step up to a call. -/
theorem records_run {i : Instruction} (records : Hook i ∨ ∃ c, i = .before c)
    (unseen : m.persistence.observed = false) :
    ∃ m', @Fvapi.Store.ModelIO.action Held (Held.world hash) m i = .ok m' := by
  rcases records with hook | ⟨c, rfl⟩
  · cases hook <;> unfold Fvapi.Store.ModelIO.action
    · exact ⟨_, emit_unseen unseen _ _ _⟩
    · exact ⟨_, emit_unseen unseen _ _ _⟩
    · dsimp only
      split <;> exact ⟨_, emit_unseen (by exact unseen) _ _ _⟩
  · unfold Fvapi.Store.ModelIO.action
    exact ⟨_, emit_unseen (by exact unseen) _ _ _⟩

private theorem asks_execute {libc : Files.Call} (asks : Asks hash m libc) :
    ∃ c id n role rest, m.program = .execute c id n role :: rest :=
  let ⟨c, id, n, role, rest, _, _, head, _⟩ := asks
  ⟨c, id, n, role, rest, head⟩

/-- One instruction that is no call. -/
theorem inner_keeps {i : Instruction} (head : m.program = i :: rest)
    (calm : ∀ c id n role, i ≠ .execute c id n role) (here : good m k)
    (runs : m.persistence.observed = false → ∀ e,
      @Fvapi.Store.ModelIO.action Held (Held.world hash) { m with program := rest } i = .error e →
        sick)
    (next : ∀ m', @Fvapi.Store.ModelIO.action Held (Held.world hash) { m with program := rest } i =
      .ok m' → Keeps hash sick ask good done m' k)
    (last : i ≠ .cleanupEnd := by simp) : Keeps hash sick ask good done m k := by
  refine .on (going hash head last calm) here ?_ ⟨?_, ?_⟩ ?_
  · intro libc asks
    obtain ⟨c, id, n, role, rest', execute⟩ := asks_execute asks
    rw [head] at execute
    cases execute
    exact absurd rfl (calm _ _ _ _)
  · intro unseen i' rest' e program _ broke
    rw [head] at program
    cases program
    exact runs unseen e broke
  · intro libc asks
    obtain ⟨c, id, n, role, rest', execute⟩ := asks_execute asks
    rw [head] at execute
    cases execute
    exact absurd rfl (calm _ _ _ _)
  · intro m' k' turn
    cases turn with
    | inner _ program _ ran =>
      rw [head] at program
      cases program
      exact next m' ran
    | call _ program _ _ _ _ _ =>
      rw [head] at program
      cases program
      exact absurd rfl (calm _ _ _ _)

theorem hook_keeps {i : Instruction} (hook : Hook i) (head : m.program = i :: rest)
    (here : good m k) (next : ∀ m', plain m' = plain m → m'.program = rest →
      m'.retries = m.retries → Keeps hash sick ask good done m' k) :
    Keeps hash sick ask good done m k := by
  refine inner_keeps head (by cases hook <;> simp) here ?_ ?_ (by cases hook <;> simp)
  · intro unseen e broke
    obtain ⟨m', ran⟩ := records_run (hash := hash) (m :=
      { m with program := rest }) (.inl hook) unseen
    rw [ran] at broke
    cases broke
  · intro m' ran
    have ran := hook_ran hook ran
    exact next m' ran.1 ran.2.1 ran.2.2

/-- One whose outcome is known. -/
theorem step_keeps {i : Instruction} {m' : MachineOf Held} (head : m.program = i :: rest)
    (calm : ∀ c id n role, i ≠ .execute c id n role) (here : good m k)
    (is : @Fvapi.Store.ModelIO.action Held (Held.world hash) { m with program := rest } i = .ok m')
    (next : Keeps hash sick ask good done m' k) (last : i ≠ .cleanupEnd := by simp) :
    Keeps hash sick ask good done m k :=
  inner_keeps head calm here (fun _ _ broke => by rw [is] at broke; cases broke)
    (fun _ ran => by rw [is] at ran; cases ran; exact next) last

/-- A sick machine's own end: nothing follows it here, the driver closes what is open. -/
theorem abort_keeps {error : RuntimeError} (sick' : sick) (head : m.program = .abort error :: rest)
    (here : good m k) : Keeps hash sick ask good done m k :=
  inner_keeps head (by simp) here (fun _ _ _ => sick') fun _ ran => by cases ran

/-- A call up to its answer. -/
theorem call_keeps {c : ModelIO.Call} {libc : Files.Call} (head : m.program = .before c :: rest)
    (calm : Fvapi.Store.ModelIO.randomPurpose c = none)
    (here : ∀ m', plain m' = plain m → good m' k) (asks : Held.request m c = some libc)
    (fine : Fine ask m.persistence.root.name k (callOf libc))
      (served : sick ∨ Served k (callOf libc))
    (answered : ∀ (m' : MachineOf Held) (reply : Files.Reply) (k' : Kernel)
      (result : Except RuntimeError (MachineOf Held × Nat)) (id count : Nat) (role : String),
      plain m' = plain m → m'.program = rest → m'.retries = m.retries →
      k' ∈ after k (callOf libc) (replyOf reply) →
      sick ∨ Healthy k (callOf libc) (replyOf reply) → Held.take m' c reply = some result →
      Keeps hash sick ask good done (@settle Held (Held.world hash) m' c id count role result) k') :
    Keeps hash sick ask good done m k := by
  refine inner_keeps head (by simp) (here m rfl) ?_ ?_
  · intro unseen e broke
    obtain ⟨m', ran⟩ := records_run (hash := hash) (m := { m with program := rest }) (.inr ⟨c, rfl⟩)
      unseen
    rw [ran] at broke
    cases broke
  · intro m1 ran
    have ran := before_ran ran
    have same : plain m1 = plain m := ran.1
    obtain ⟨id, count, role, before⟩ := ran.2.1
    have before : m1.program = .execute c id count role :: rest := before
    refine .on (going_call before calm ((same_request same c).trans asks)) (here m1 same) ?_
      ⟨?_, ?_⟩ ?_
    · intro libc' asked
      obtain ⟨c', id', n', role', rest', m2, fault, execute, issued, requested⟩ := asked
      rw [before] at execute
      cases execute
      have := plain_issue calm issued
      rw [same_request (this.1.trans same), asks] at requested
      cases requested
      rw [same_of same (fun m => m.persistence.root) fun _ => rfl]
      exact fine
    · intro _ i rest' e program other _
      rw [before] at program
      cases program
      exact absurd rfl (other _ _ _ _)
    · intro libc' asked
      obtain ⟨c', id', n', role', rest', m2, fault, execute, issued, requested⟩ := asked
      rw [before] at execute
      cases execute
      have := plain_issue calm issued
      rw [same_request (this.1.trans same), asks] at requested
      cases requested
      exact served
    · intro m3 k3 turn
      cases turn with
      | inner _ program other _ =>
        rw [before] at program
        cases program
        exact absurd rfl (other _ _ _ _)
      | call _ program issued requested inside well took =>
        rw [before] at program
        cases program
        have issue := plain_issue calm issued
        have same2 := issue.1.trans same
        rw [same_request same2, asks] at requested
        cases requested
        exact answered _ _ _ _ _ _ _ same2 issue.2.1 (issue.2.2.trans ran.2.2) inside well took

/-- That call up to its answer. -/
theorem call_nears {behind : MachineOf Held → Kernel → Prop} {c : ModelIO.Call} {libc : Files.Call}
    (head : m.program = .before c :: rest)
    (calm : Fvapi.Store.ModelIO.randomPurpose c = none)
    (here : ∀ m', plain m' = plain m → good m' k) (asks : Held.request m c = some libc)
    (names : selects (callOf libc) = true) (legal : Legal k (callOf libc))
    (proper : Proper m.persistence.root.name k (callOf libc)) (asked : ask k (callOf libc))
    (served : sick ∨ Served k (callOf libc))
    (answered : ∀ (m' : MachineOf Held) (reply : Files.Reply) (k' : Kernel)
      (result : Except RuntimeError (MachineOf Held × Nat)) (id count : Nat) (role : String),
      plain m' = plain m → m'.program = rest → m'.retries = m.retries →
      k' ∈ after k (callOf libc) (replyOf reply) →
      sick ∨ Healthy k (callOf libc) (replyOf reply) → Held.take m' c reply = some result →
      behind (@settle Held (Held.world hash) m' c id count role result) k') :
    Nears (hash := hash) (sick := sick) (ask := ask) good behind m k := by
  refine ⟨here m rfl, ⟨_, _, head⟩, ?_, ?_⟩
  · intro _ asked
    obtain ⟨c, id, n, role, rest', execute⟩ := asks_execute asked
    rw [head] at execute
    cases execute
  · intro m1 k1 turn
    cases turn with
    | call _ program _ _ _ _ _ => rw [head] at program; cases program
    | inner stopped program _ ran =>
      rw [head] at program
      cases program
      have ran := before_ran ran
      have same : plain m1 = plain m := ran.1
      obtain ⟨id, count, role, before⟩ := ran.2.1
      have before : m1.program = .execute c id count role :: rest := before
      refine ⟨rfl, here m1 same, ⟨_, _, _, _, _, before⟩,
        going_call before calm ((same_request same c).trans asks), ?_, ?_, ?_⟩
      · intro libc' asked
        obtain ⟨c', id', n', role', rest', m2, fault, execute, issued, requested⟩ := asked
        rw [before] at execute
        cases execute
        have := plain_issue calm issued
        rw [same_request (this.1.trans same), asks] at requested
        cases requested
        refine ⟨names, legal, ?_, asked⟩
        rw [same_of same (fun m => m.persistence.root) fun _ => rfl]
        exact proper
      · intro libc' asked
        obtain ⟨c', id', n', role', rest', m2, fault, execute, issued, requested⟩ := asked
        rw [before] at execute
        cases execute
        have := plain_issue calm issued
        rw [same_request (this.1.trans same), asks] at requested
        cases requested
        exact served
      · intro m3 k3 turn
        cases turn with
        | inner _ program other _ =>
          rw [before] at program
          cases program
          exact absurd rfl (other _ _ _ _)
        | call _ program issued requested inside well took =>
          rw [before] at program
          cases program
          have issue := plain_issue calm issued
          have same2 := issue.1.trans same
          rw [same_request same2, asks] at requested
          cases requested
          exact answered _ _ _ _ _ _ _ same2 issue.2.1 (issue.2.2.trans ran.2.2) inside well took

end Hooks

end FvapiProof.Store.CrashTurn
