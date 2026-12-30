import FvapiProof.Store.CrashFlow

open private Fvapi.Store.ModelIO.action Fvapi.Store.ModelIO.emit Fvapi.Store.ModelIO.calls
  Fvapi.Store.ModelIO.chunks Fvapi.Store.ModelIO.finishFile Fvapi.Store.ModelIO.publishFile
  Fvapi.Store.ModelIO.randomPurpose Fvapi.Store.ModelIO.closeFailed from Fvapi.Store.ModelIO
open private Fvapi.Store.ModelWriter.dependencies Fvapi.Store.ModelWriter.generation
  Fvapi.Store.ModelWriter.current Fvapi.Store.ModelWriter.start Fvapi.Store.ModelWriter.calls
  from Fvapi.Store.ModelWriter

/-! U4B, B5: a batch never gives the store's lock back (contract `docs/contracts/U4B-native.md` § 4,
N4): its program closes no descriptor of the lock's slot (`lets`), so the kernel holds the lock as
before, where the run fails too. -/
namespace FvapiProof.Store.CrashLock

open Fvapi.Store Fvapi.Store.ModelIO Fvapi.Sys
open FvapiSpec.StoreNative (Kernel Reply after)
open FvapiRef.Store.NativeCalls
open FvapiProof.Store.NativeRun FvapiProof.Store.CrashTurn FvapiProof.Store.CrashAnswer
  FvapiProof.Store.CrashTable FvapiProof.Store.CrashMoves FvapiProof.Store.CrashDriver
  FvapiProof.Store.CrashExcuse FvapiProof.Store.CrashFlow

/-- The instruction neither closes the lock's descriptor nor takes the lock. -/
def lets : Instruction → Bool
  | .before (.close slot) | .execute (.close slot) _ _ _ => slot != "lock"
  | .before .lock | .execute .lock _ _ _ => false
  | _ => true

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

section Programs

variable {hash : Hash} {m m' : MachineOf Held} {rest : List Instruction}

theorem lets_chunks : ∀ (n : Nat) (bytes : Bytes),
    (Fvapi.Store.ModelIO.chunks n bytes).all lets = true
  | 0, _ => rfl
  | n + 1, bytes => by
    unfold Fvapi.Store.ModelIO.chunks
    split
    · rfl
    · split
      · rfl
      · exact lets_chunks n _

theorem lets_finish (job : FileJob) : (Fvapi.Store.ModelIO.finishFile job).all lets = true := by
  unfold Fvapi.Store.ModelIO.finishFile
  dsimp only
  split <;> rfl

theorem lets_phases (names : List String) : (names.map Instruction.phase).all lets = true := by
  induction names with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem lets_publish (job : FileJob) (path : String) :
    (Fvapi.Store.ModelIO.publishFile job path).all lets = true := by
  unfold Fvapi.Store.ModelIO.publishFile
  split
  · simp only [List.all_append, lets_finish, lets_phases, Bool.and_true]
    split <;> rfl
  · split
    · by_cases mode : job.mode = .linkUnlink
      · simp only [mode, ↓reduceIte]; rfl
      · simp only [mode, ↓reduceIte]; rfl
    · rfl

theorem action_lets {i : Instruction} (unseen : m.persistence.observed = false)
    (other : ∀ c id n role, i ≠ .execute c id n role) (here : (i :: rest).all lets = true)
    (ran : @Fvapi.Store.ModelIO.action Held (Held.world hash) { m with program := rest } i =
      .ok m') : m'.program.all lets = true := by
  letI := Held.world hash
  rw [List.all_cons, Bool.and_eq_true] at here
  obtain ⟨own, here⟩ := here
  have quiet : ∀ (s : MachineOf Held) (hook role : String) (event : Unit → Fvapi.Json.Value),
      s.persistence.observed = false → s.program.all lets = true →
      Yields (fun m' => m'.program.all lets = true)
        (@Fvapi.Store.ModelIO.emit Held (Held.world hash) s hook role event) := by
    intro s hook role event unseen here
    rw [emit_unseen unseen]
    exact here
  refine yields_of (post := fun m' => m'.program.all lets = true) ?_ ran
  cases i
  case execute => exact absurd rfl (other _ _ _ _)
  case «initialize» => exact here
  case adopt => exact here
  case sealRoot => exact here
  case before call =>
    unfold Fvapi.Store.ModelIO.action
    refine quiet _ _ _ _ unseen ?_
    dsimp only
    rw [List.all_cons, here, Bool.and_true]
    cases call <;> exact own
  all_goals
    unfold Fvapi.Store.ModelIO.action
    dsimp only
    exits
  all_goals first
    | (exact here)
    | (exact quiet _ _ _ _ unseen here)
    | (simp only [List.all_append, List.all_cons, here, lets_chunks, lets_publish, lets_finish,
         lets_phases, Bool.and_true]
       first | rfl | (split <;> rfl) | (simp [lets, Fvapi.Store.ModelIO.calls]; done))

theorem then_lets {program : List Instruction} (after' : Then m program)
    (here : program.all lets = true) : m.program.all lets = true := by
  obtain ⟨i, hook, is⟩ := after'
  rw [is, List.all_cons, here]
  cases hook <;> rfl

theorem call_lets {root : Files.RootPath} {c : ModelIO.Call} {id n : Nat} {role : String}
    {fault : Option ModelFaults.Result} {reply : Files.Reply}
    {result : Except RuntimeError (MachineOf Held × Nat)} {s : MachineOf Held} {b : Prop}
    (steady : Steady root m) (first : m.primaryError = none) (shapely : Shapely b m)
    (head : m.program = .execute c id n role :: rest) (here : m.program.all lets = true)
    (issued : @issue Held (Held.world hash) { m with program := rest } c role = .ok (s, fault))
    (took : Held.take s c reply = some result) :
    (@settle Held (Held.world hash) s c id n role result).program.all lets = true := by
  letI := Held.world hash
  obtain ⟨same, left, -⟩ := issue_lasting (steady.program _) issued
  have program : s.program = rest := left
  clear left
  have steady1 : Steady root s := (steady.program _).with same
  have kept : ∀ s' v, result = .ok (s', v) → lasting s' = lasting s ∧ s'.program = s.program :=
    fun s' v is => take_lasting (took.trans (congrArg some is))
  simp only [lasting, Prod.mk.injEq] at same
  have first1 : s.primaryError = none := same.2.2.1.trans first
  rw [head, List.all_cons, Bool.and_eq_true] at here
  obtain ⟨own, here⟩ := here
  have again : lets (.before c) = true := by cases c <;> exact own
  by_cases random : ∃ purpose, c = .random purpose
  · obtain ⟨purpose, rfl⟩ := random
    obtain ⟨next, after', ways⟩ := random_shape (hash := hash) (purpose := purpose) (id := id)
      (count := n) (role := role) steady1.unseen fun s' v is => by
        have := kept s' v is
        simp only [lasting, Prod.mk.injEq] at this
        exact ⟨this.1.1.2.1.trans steady1.unseen, this.2⟩
    refine then_lets after' ?_
    rw [program] at ways
    rcases ways with rfl | rfl | ⟨e, rfl⟩
    · exact here
    · rw [List.all_cons, here]; rfl
    · rfl
  have calm : Fvapi.Store.ModelIO.randomPurpose c = none := by
    cases c <;> first | rfl | exact absurd ⟨_, rfl⟩ random | skip
    have := shapely.shaped
    rw [head] at this
    exact this.1.elim
  rcases take_ways calm took with ⟨code, rfl, some', rfl⟩ | ⟨well, s', v, rfl⟩
  · have failed := settle_failed (hash := hash) (id := id) (count := n) (role := role)
      (code := code)
      calm first1
    generalize @settle Held (Held.world hash) s c id n role _ = m' at failed ⊢
    cases failed with
    | ends _ after' => exact then_lets after' rfl
    | again _ _ _ _ after' _ =>
      refine then_lets after' ?_
      rw [program, List.all_cons, here, again]
      rfl
    | existing _ _ _ after' _ => exact then_lets after' (by rw [program]; exact here)
    | taken _ _ _ _ _ after' _ =>
      refine then_lets after' ?_
      rw [program, List.all_cons]
      split
      · rw [List.all_cons] at here
        exact here
      · rw [here]
        rfl
    | reused _ _ _ _ _ after' _ =>
      refine then_lets after' ?_
      rw [program]
      simp only [List.all_append, here, Bool.and_true]
      split <;> rfl
  · have program' : s'.program = rest := (kept s' v rfl).2.trans program
    cases c
    case entropy => cases calm
    case random => cases calm
    case stat slot kind =>
      refine then_lets (settle_stat (hash := hash)).2 ?_
      rw [program', List.all_cons, here]
      rfl
    case read slot =>
      refine then_lets (settle_read (hash := hash)).2 ?_
      rw [program']
      split
      · rw [List.all_cons, here]; rfl
      · exact here
    case write slot bytes =>
      refine then_lets (settle_write (hash := hash)).2 ?_
      rw [program']
      split
      · rfl
      · split
        · rw [List.all_cons, here]; rfl
        · exact here
    all_goals
      refine then_lets (settle_straight (hash := hash) (by exact trivial)).2 ?_
      rw [program']
      exact here

/-- Only the lock's own close + the lock call move the lock. -/
theorem after_lock {k k' : Kernel} {call : FvapiSpec.StoreNative.Call} {answer : Reply}
    (inside : k' ∈ after k call answer) (stays : ∀ file, call = .close file → k.locked ≠ some file)
    (calm : ∀ file, call ≠ .lock file) : k'.locked = k.locked := by
  have opens : ∀ {k k' : Kernel} {file inode : Nat},
      k' ∈ FvapiSpec.StoreNative.opened k file inode → k'.locked = k.locked := by
    intro k k' file inode inside
    unfold FvapiSpec.StoreNative.opened at inside
    split at inside
    · cases inside
    · rw [List.mem_singleton.mp inside]
  by_cases shut : ∃ file, call = .close file
  · obtain ⟨file, rfl⟩ := shut
    have other := stays file rfl
    have same : k.locked.filter (fun holder => holder != file) = k.locked := by
      cases held : k.locked with
      | none => rfl
      | some f =>
        have : f ≠ file := fun same => other (by rw [held, same])
        simp [this]
    have closed : ∀ {answers : List Kernel}, k' ∈ answers → answers = (if (k.descriptor file).isNone
        then [] else [{ k with
          held := k.held.filter fun held => held.file != file
          locked := k.locked.filter fun holder => holder != file }]) → k'.locked = k.locked := by
      intro answers inside is
      rw [is] at inside
      split at inside
      · cases inside
      · rw [List.mem_singleton.mp inside]
        exact same
    cases answer with
    | errno code =>
      cases code with
      | zero => cases inside
      | succ code => exact closed inside rfl
    | done => exact closed inside rfl
    | _ => cases inside
  have shut : ∀ file, call ≠ .close file := fun file is => shut ⟨file, is⟩
  cases answer with
  | errno code => exact (errno_held shut inside).2
  | opened file =>
    cases call
    case openParent => exact opens inside
    case openAt directory name mode =>
      simp only [after] at inside
      split at inside
      · split at inside
        · exact opens inside
        · cases inside
      · cases inside
    case createFile directory name =>
      simp only [after] at inside
      split at inside
      · next changed => exact (opens inside).trans (renamed_held changed).2
      · cases inside
    all_goals cases inside
  | done =>
    cases call
    case close => exact absurd rfl (shut _)
    case lock => exact absurd rfl (calm _)
    case sync file =>
      simp only [after] at inside
      split at inside
      · rw [List.mem_singleton.mp inside]
        split <;> rfl
      · cases inside
    case makeDirectory => exact (renamed_held (Option.mem_toList.mp inside)).2
    case renameNew => exact (renamed_held (Option.mem_toList.mp inside)).2
    case link => exact (renamed_held (Option.mem_toList.mp inside)).2
    case unlink => exact (renamed_held (Option.mem_toList.mp inside)).2
    case replace => exact (renamed_held (Option.mem_toList.mp inside)).2
    all_goals cases inside
  | facts facts =>
    cases call
    case stat file =>
      simp only [after] at inside
      split at inside
      · split at inside
        · rw [List.mem_singleton.mp inside]
        · cases inside
      · cases inside
    all_goals cases inside
  | bytes bytes =>
    cases call
    case read file count =>
      simp only [after] at inside
      split at inside
      · split at inside
        · rw [List.mem_singleton.mp inside]
          rfl
        · cases inside
      · cases inside
    case random count =>
      simp only [after] at inside
      split at inside
      · rw [List.mem_singleton.mp inside]
      · cases inside
    all_goals cases inside
  | wrote count =>
    cases call
    case write file bytes =>
      simp only [after] at inside
      split at inside
      · cases inside
      · split at inside
        · rw [List.mem_singleton.mp inside]
        · obtain ⟨k1, put, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp inside)
          exact (put_held (honest := k.honest) put).2
    all_goals cases inside

/-- A descriptor that the call does not close leads where it led. -/
theorem after_holds {k k' : Kernel} {call : FvapiSpec.StoreNative.Call} {answer : Reply}
    {held : FvapiSpec.StoreNative.Descriptor} (inside : k' ∈ after k call answer)
      (here : held ∈ k.held)
    (stays : ∀ file, call = .close file → held.file ≠ file) :
    ∃ held' ∈ k'.held, held'.file = held.file ∧ held'.inode = held.inode := by
  have same : k'.held = k.held → ∃ held' ∈ k'.held, held'.file = held.file ∧
      held'.inode = held.inode := fun same => ⟨held, same ▸ here, rfl, rfl⟩
  have opens : ∀ {k1 : Kernel} {file inode : Nat}, k1.held = k.held →
      k' ∈ FvapiSpec.StoreNative.opened k1 file inode → ∃ held' ∈ k'.held,
        held'.file = held.file ∧ held'.inode = held.inode := by
    intro k1 file inode same inside
    unfold FvapiSpec.StoreNative.opened at inside
    split at inside
    · cases inside
    · rw [List.mem_singleton.mp inside]
      exact ⟨held, List.mem_append_left _ (same ▸ here), rfl, rfl⟩
  have moves : ∀ (k1 : Kernel) (file count : Nat), k1.held = k.held →
      ∃ held' ∈ (FvapiSpec.StoreNative.advanced k1 file count).held, held'.file = held.file ∧
        held'.inode = held.inode := by
    intro k1 file count same
    refine ⟨_, List.mem_map_of_mem (same ▸ here), ?_⟩
    split <;> exact ⟨rfl, rfl⟩
  by_cases shut : ∃ file, call = .close file
  · obtain ⟨file, rfl⟩ := shut
    have other := stays file rfl
    have closed : ∀ {answers : List Kernel}, k' ∈ answers → answers = (if (k.descriptor file).isNone
        then [] else [{ k with
          held := k.held.filter fun held => held.file != file
          locked := k.locked.filter fun holder => holder != file }]) → ∃ held' ∈ k'.held,
            held'.file = held.file ∧ held'.inode = held.inode := by
      intro answers inside is
      rw [is] at inside
      split at inside
      · cases inside
      · rw [List.mem_singleton.mp inside]
        exact ⟨held, List.mem_filter.mpr ⟨here, by simpa using other⟩, rfl, rfl⟩
    cases answer with
    | errno code =>
      cases code with
      | zero => cases inside
      | succ code => exact closed inside rfl
    | done => exact closed inside rfl
    | _ => cases inside
  have shut : ∀ file, call ≠ .close file := fun file is => shut ⟨file, is⟩
  cases answer with
  | errno code => exact same (errno_held shut inside).1
  | opened file =>
    cases call
    case openParent => exact opens rfl inside
    case openAt directory name mode =>
      simp only [after] at inside
      split at inside
      · split at inside
        · exact opens rfl inside
        · cases inside
      · cases inside
    case createFile directory name =>
      simp only [after] at inside
      split at inside
      · next changed => exact opens (renamed_held changed).1 inside
      · cases inside
    all_goals cases inside
  | done =>
    cases call
    case close => exact absurd rfl (shut _)
    case lock file =>
      simp only [after] at inside
      split at inside
      · cases inside
      · exact same (by rw [List.mem_singleton.mp inside])
    case sync file =>
      simp only [after] at inside
      split at inside
      · refine same ?_
        rw [List.mem_singleton.mp inside]
        split <;> rfl
      · cases inside
    case makeDirectory => exact same (renamed_held (Option.mem_toList.mp inside)).1
    case renameNew => exact same (renamed_held (Option.mem_toList.mp inside)).1
    case link => exact same (renamed_held (Option.mem_toList.mp inside)).1
    case unlink => exact same (renamed_held (Option.mem_toList.mp inside)).1
    case replace => exact same (renamed_held (Option.mem_toList.mp inside)).1
    all_goals cases inside
  | facts facts =>
    cases call
    case stat file =>
      simp only [after] at inside
      split at inside
      · split at inside
        · exact same (by rw [List.mem_singleton.mp inside])
        · cases inside
      · cases inside
    all_goals cases inside
  | bytes bytes =>
    cases call
    case read file count =>
      simp only [after] at inside
      split at inside
      · split at inside
        · rw [List.mem_singleton.mp inside]
          exact moves k _ _ rfl
        · cases inside
      · cases inside
    case random count =>
      simp only [after] at inside
      split at inside
      · exact same (by rw [List.mem_singleton.mp inside])
      · cases inside
    all_goals cases inside
  | wrote count =>
    cases call
    case write file bytes =>
      simp only [after] at inside
      split at inside
      · cases inside
      · split at inside
        · exact same (by rw [List.mem_singleton.mp inside])
        · obtain ⟨k1, put, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp inside)
          exact moves k1 _ _ (put_held (honest := k.honest) put).1
    all_goals cases inside

/-- A close leaves no lock behind its descriptor. -/
theorem close_frees {k k' : Kernel} {file : Nat} {answer : Reply}
    (inside : k' ∈ after k (.close file) answer) : k'.locked ≠ some file := by
  have closed : ∀ {answers : List Kernel}, k' ∈ answers → answers = (if (k.descriptor file).isNone
      then [] else [{ k with
        held := k.held.filter fun held => held.file != file
        locked := k.locked.filter fun holder => holder != file }]) → k'.locked ≠ some file := by
    intro answers inside is
    rw [is] at inside
    split at inside
    · cases inside
    · rw [List.mem_singleton.mp inside]
      intro same
      simpa using (Option.filter_eq_some_iff.mp same).2
  cases answer with
  | errno code =>
    cases code with
    | zero => cases inside
    | succ code => exact closed inside rfl
  | done => exact closed inside rfl
  | _ => cases inside

set_option hygiene false in
/-- No other call of the store is this one. -/
local macro "no_other" : tactic => `(tactic| first
  | (cases asks; cases is; done)
  | (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp asks; cases is; done)
  | (simp only [Held.request] at asks
     split at asks
     · cases asks; cases is
     · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp asks; cases is
     done)
  | (simp only [Held.request, Option.bind_eq_bind, Option.bind_eq_some_iff] at asks
     obtain ⟨_, _, _, _, asks⟩ := asks
     split at asks
     · cases asks
     · cases asks; first | (cases is; done) | (split at is <;> cases is)))

theorem close_request {c : ModelIO.Call} {libc : Files.Call} {file : Nat}
    (asks : Held.request m c = some libc) (is : callOf libc = .close file) :
    ∃ slot d, c = .close slot ∧ description m slot = .ok d ∧ d.fd = file := by
  cases c
  case close slot =>
    obtain ⟨d, found, rfl⟩ := Option.map_eq_some_iff.mp asks
    cases is
    refine ⟨slot, d, rfl, ?_, rfl⟩
    have found : (description m slot).toOption = some d := found
    cases known : description m slot with
    | error e => rw [known] at found; cases found
    | ok d' => rw [known] at found; cases found; rfl
  all_goals no_other

theorem lock_request {c : ModelIO.Call} {libc : Files.Call} {file : Nat}
    (asks : Held.request m c = some libc) (is : callOf libc = .lock file) : c = .lock := by
  cases c
  case lock => rfl
  all_goals no_other

/-- Of all calls the machine marks one alone as CURRENT's replacement: that is the one. -/
theorem replace_request {c : ModelIO.Call} {libc : Files.Call} {directory : Nat}
    {source target : String} (asks : Held.request m c = some libc)
    (is : callOf libc = .replace directory source target) :
    ∃ source generation number, c = .replaceCurrent source generation number := by
  cases c
  case replaceCurrent => exact ⟨_, _, _, rfl⟩
  all_goals no_other

theorem current_selects {c : ModelIO.Call} {libc : Files.Call} (asks : Held.request m c = some libc)
    (is : ∃ source generation number, c = .replaceCurrent source generation number) :
    FvapiSpec.StoreNative.selects (callOf libc) = true := by
  obtain ⟨_, _, _, rfl⟩ := is
  simp only [Held.request, Option.bind_eq_bind, Option.bind_eq_some_iff] at asks
  obtain ⟨_, _, _, _, asks⟩ := asks
  split at asks
  · cases asks
  · cases asks
    rfl

/-- The store goes by a path to its trusted parent alone. -/
theorem parent_request {c : ModelIO.Call} {libc : Files.Call} {path : String}
    (asks : Held.request m c = some libc) (is : libc = .openParent path) :
    path = m.persistence.root.parent := by
  cases c
  case openDirectory =>
    simp only [Held.request] at asks
    split at asks
    · cases asks
      cases is
      rfl
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp asks
      cases is
  all_goals no_other

/-- A turn of a batch: the kernel holds the lock as before. -/
theorem turn_locked {sick : Prop} {root : Files.RootPath} {b : Prop} {I : Disk → Prop}
    {k k' : Kernel}
    {t : List CrashTable.Open} {f : Nat} (steady : Steady root m) (first : m.primaryError = none)
    (shapely : Shapely b m) (at' : At I m k t) (here : m.program.all lets = true)
    (locked : k.locked = some f) (turn : Turn hash sick m k m' k') :
    m'.program.all lets = true ∧ k'.locked = some f := by
  cases turn with
  | inner _ head other ran =>
    rw [head] at here
    exact ⟨action_lets (by exact steady.unseen) other here ran, locked⟩
  | call _ head issued asks inside _ took =>
    rename_i s c id n role rest fault libc reply result _ _
    refine ⟨call_lets steady first shapely head here issued took, ?_⟩
    rw [head, List.all_cons, Bool.and_eq_true] at here
    rw [after_lock inside ?_ ?_, locked]
    · intro file is
      obtain ⟨slot, d, rfl, known, rfl⟩ := close_request asks is
      have other : slot ≠ "lock" := by simpa [lets] using here.1
      have known : description m slot = .ok d := by
        rw [← known]
        exact (same_of (m := { m with program := rest }) (plain_issue rfl issued).1
          (fun m => description m slot) fun _ => rfl).symm
      unfold description at known
      split at known
      · cases known
      · next found =>
        cases known
        have named := List.find?_some found
        simp only [Bool.and_eq_true, beq_iff_eq] at named
        have : view d ∈ t.map Open.view := by
          rw [← at'.table.same]
          exact List.mem_map_of_mem (List.mem_reverse.mp (List.mem_of_find?_eq_some found))
        obtain ⟨o, own, seen⟩ := List.mem_map.mp this
        simp only [view, Open.view, Prod.mk.injEq] at seen
        rw [← seen.2.1]
        refine at'.table.away own ?_
        cases latched : o.latched
        · rfl
        · exact absurd
            ((at'.table.lone.slot own latched).symm.trans (seen.2.2.1.trans named.1)).symm
            other
    · intro file is
      cases lock_request asks is
      cases here.1

theorem lets_all {α : Type} {f : α → Instruction} (own : ∀ a, lets (f a) = true) (xs : List α) :
    (xs.map f).all lets = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons, List.all_cons, own, ih]; rfl

theorem lets_publication (m : MachineOf Held) {mode : NamespaceMode} {before root : SealedRoot}
    {tickets : List String} {unkeyed : List Nat} {record : Bytes}
    (stored : root.data.observe (objectKey (.record root.reference)) = .bytes record) :
    (Fvapi.Store.ModelWriter.publication m mode before root tickets unkeyed).program.all lets =
      true := by
  have tells : (tickets.flatMap fun ticket => [Instruction.completion ticket
      root.state.generation, .phase "completion.released"]).all lets = true := by
    induction tickets with
    | nil => rfl
    | cons ticket tickets ih => rw [List.flatMap_cons, List.all_append, ih]; rfl
  have unkeyed' := lets_all (f := Instruction.unkeyedCompletion) (fun _ => rfl) unkeyed
  have objects := lets_all (f := fun (item : CacheEntry) => Instruction.file ⟨objectPath item.key,
    item.bytes, "object_temp", mode, .immutable []⟩) fun _ => rfl
  unfold Fvapi.Store.ModelWriter.publication Fvapi.Store.ModelWriter.start
  dsimp only
  rw [List.all_append, unkeyed', Bool.and_true, List.all_append, tells, Bool.and_true,
    List.all_cons]
  show (true && _) = true
  rw [Bool.true_and]
  split
  · rfl
  · unfold Fvapi.Store.ModelWriter.dependencies Fvapi.Store.ModelWriter.generation
    simp only [List.all_append, objects, stored]
    rfl

end Programs

end FvapiProof.Store.CrashLock
