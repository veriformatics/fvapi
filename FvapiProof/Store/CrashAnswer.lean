import FvapiProof.Store.CrashTurn

open private Fvapi.Store.ModelIO.updateCount Fvapi.Store.ModelIO.randomPurpose
  Fvapi.Store.ModelIO.callFailure Fvapi.Store.ModelIO.callProgress
  Fvapi.Store.ModelIO.closeFailed Fvapi.Store.ModelIO.retryable Fvapi.Store.ModelIO.calls
  from Fvapi.Store.ModelIO

/-! U4B, B5: how the store's program goes on after a call's answer, for every call + every answer
(`ModelIO.settle`). `Failed` lists what an errno leads to while nothing had failed before. -/
namespace FvapiProof.Store.CrashAnswer

open Fvapi.Store Fvapi.Store.ModelIO Fvapi.Sys FvapiProof.Store.CrashTurn

/-- After one instruction that only records. -/
def Then (m : MachineOf Held) (program : List Instruction) : Prop :=
  ∃ i, Hook i ∧ m.program = i :: program

/-- A refusal that the program has a way on from: the name is there already. -/
def Known (m : MachineOf Held) (c : ModelIO.Call) (code : Nat) : Prop :=
  code = 17 ∧ match c with
    | .mkdir _ _ exclusive => exclusive = false
    | .create path _ _ => ∃ allocation, m.allocating = some allocation ∧ allocation.path = path
    | .publish _ _ _ _ => ∃ job published, m.activeJob = some job ∧
        job.purpose = .immutable published
    | _ => False

/-- Where a call that answered `code` leads. -/
inductive Failed (m : MachineOf Held) (c : ModelIO.Call) (code : Nat) (m' : MachineOf Held) : Prop
  | ends {error : RuntimeError} : plain m' = plain (Fvapi.Store.ModelIO.closeFailed m c) →
      Then m' [.abort error] → ¬ Known m c code → Failed m c code m'
  | again : code = 4 → Fvapi.Store.ModelIO.retryable c = true → m.retries < 64 →
      plain m' = plain m → Then m' (.before c :: m.program) → m'.retries = m.retries + 1 →
      Failed m c code m'
  | existing {path role : String} : c = .mkdir path role false → code = 17 →
      plain m' = plain m → Then m' m.program → m'.retries = m.retries → Failed m c code m'
  | taken {path slot role : String} {allocation : TempAllocation} : c = .create path slot role →
      code = 17 → m.allocating = some allocation → allocation.path = path → plain m' = plain m →
      Then m' (.getTemp allocation.parent allocation.role allocation.remaining ::
        match m.program with | .tempReady :: rest => rest | _ => m.program) →
      m'.retries = 0 → Failed m c code m'
  | reused {source target role : String} {mode : NamespaceMode} {job : FileJob}
      {published : List String} : c = .publish source target role mode → code = 17 →
      m.activeJob = some job → job.purpose = .immutable published → plain m' = plain m →
      Then m' (Fvapi.Store.ModelIO.calls [.openRead target "existing" "reused_orphan",
        .stat "existing" .regular, .read "existing"] ++ [.equalBytes target job.bytes] ++
        Fvapi.Store.ModelIO.calls [.syncFile "existing", .close "existing"] ++
        (if mode = .renameNoReplace then Fvapi.Store.ModelIO.calls [.unlink source job.role]
          else []) ++ m.program) → m'.retries = m.retries → Failed m c code m'

theorem closed_plain (m : MachineOf Held) (c : ModelIO.Call) :
    plain (Fvapi.Store.ModelIO.closeFailed m c) =
      Fvapi.Store.ModelIO.closeFailed (plain m) c := by
  cases c with
  | close slot =>
    have same : (description (plain m) slot).toOption = (description m slot).toOption := rfl
    unfold Fvapi.Store.ModelIO.closeFailed
    dsimp only
    rw [same]
    cases (description m slot).toOption <;> rfl
  | _ => rfl

theorem calm_name {c : ModelIO.Call} (calm : Fvapi.Store.ModelIO.randomPurpose c = none) :
    ¬ callName c = "entropy" := by
  unfold callName
  split <;> first | decide | cases calm

section Settle

variable {hash : Hash} {m : MachineOf Held} {c : ModelIO.Call} {id count : Nat} {role : String}

theorem settle_failed {code : Nat} (calm : Fvapi.Store.ModelIO.randomPurpose c = none)
    (first : m.primaryError = none) :
    Failed m c code (@settle Held (Held.world hash) m c id count role
      (.error (.io (callName c) (.errno code) none))) := by
  letI := Held.world hash
  have errno : World.errnoOf m c (.io (callName c) (.errno code) none) = code := rfl
  show Failed m c code (Fvapi.Store.ModelIO.callFailure m c id count role _)
  unfold Fvapi.Store.ModelIO.callFailure
  obtain ⟨start, counted, same, program, retries, primary, job, allocating⟩ :
      ∃ start, Fvapi.Store.ModelIO.updateCount m (callName c) role (some false) = start ∧
        plain start = plain m ∧ start.program = m.program ∧ start.retries = m.retries ∧
        start.primaryError = none ∧ start.activeJob = m.activeJob ∧
        start.allocating = m.allocating := by
    obtain ⟨counts, counted⟩ := plain_count hash m (callName c) role (some false)
    exact ⟨_, counted, rfl, rfl, rfl, first, rfl, rfl⟩
  have closed : plain (Fvapi.Store.ModelIO.closeFailed start c) =
      plain (Fvapi.Store.ModelIO.closeFailed m c) := by
    rw [closed_plain, closed_plain, same]
  have none : (Fvapi.Store.ModelIO.closeFailed start c).primaryError = none := by
    cases c with
    | close slot =>
      unfold Fvapi.Store.ModelIO.closeFailed
      dsimp only
      cases (description start slot).toOption <;> exact primary
    | _ => exact primary
  have none : ¬ (Fvapi.Store.ModelIO.closeFailed start c).primaryError.isSome = true := by
    rw [none]; exact Bool.false_ne_true
  simp only [errno, counted]
  rw [ite_eq_right none]
  clear counted errno
  have entropy : ¬ callName c = "entropy" := calm_name calm
  by_cases four : code = 4 ∧ Fvapi.Store.ModelIO.retryable c = true
  · have open' : Fvapi.Store.ModelIO.closeFailed start c = start := by
      cases c <;> first | rfl | exact absurd four.2 Bool.false_ne_true
    rw [open']
    by_cases more : start.retries < 64
    · simp only [four, more, and_self, ↓reduceIte]
      exact .again rfl four.2 (retries ▸ more) same
        ⟨_, .afterError, congrArg _ (congrArg _ program)⟩ (congrArg (· + 1) retries)
    · simp only [four, more, and_self, ↓reduceIte, entropy, false_and]
      refine .ends (.trans ?_ closed) ⟨_, .afterError, rfl⟩ fun known => by cases known.1
      rw [open']
      rfl
  · simp only [four, ↓reduceIte, entropy, false_and]
    cases c with
    | entropy event => cases calm
    | random purpose => cases calm
    | mkdir path role exclusive =>
      by_cases there : code = 17
      · cases exclusive
        · simp only [there, ↓reduceIte, Bool.false_eq_true]
          exact .existing rfl rfl same ⟨_, .afterError, congrArg _ program⟩ retries
        · simp only [there, ↓reduceIte]
          exact .ends same ⟨_, .afterError, rfl⟩ fun known => by cases known.2
      · simp only [there, ↓reduceIte]
        exact .ends same ⟨_, .afterError, rfl⟩ fun known => there known.1
    | lock =>
      by_cases busy : code = 11
      · simp only [busy, ↓reduceIte]
        exact .ends same ⟨_, .afterError, rfl⟩ fun known => known.2
      · simp only [busy, ↓reduceIte]
        exact .ends same ⟨_, .afterError, rfl⟩ fun known => known.2
    | create path slot role =>
      have open' : Fvapi.Store.ModelIO.closeFailed start (.create path slot role) = start := rfl
      by_cases there : code = 17
      · cases place : start.allocating with
        | none =>
          simp only [open', there, place, ↓reduceIte]
          refine .ends (by rw [← place]; exact same) ⟨_, .afterError, rfl⟩ ?_
          rintro ⟨_, allocation, is, _⟩
          rw [← allocating, place] at is
          cases is
        | some allocation =>
          by_cases here : allocation.path = path
          · simp only [open', there, place, here, ↓reduceIte]
            refine .taken rfl rfl (allocating ▸ place) here (by rw [← place]; exact same) ?_ rfl
            rw [← program]
            exact ⟨_, .afterError, rfl⟩
          · simp only [open', there, place, here, ↓reduceIte]
            refine .ends (by rw [← place]; exact same) ⟨_, .afterError, rfl⟩ ?_
            rintro ⟨_, other, is, named⟩
            rw [← allocating, place] at is
            cases is
            exact here named
      · simp only [there, ↓reduceIte]
        exact .ends same ⟨_, .afterError, rfl⟩ fun known => there known.1
    | publish source target role mode =>
      have open' : Fvapi.Store.ModelIO.closeFailed start (.publish source target role mode) =
        start := rfl
      by_cases unable : code ∈ [38, 22, 95]
      · simp only [unable, ↓reduceIte]
        exact .ends same ⟨_, .afterError, rfl⟩ fun known => by
          rw [known.1] at unable
          revert unable
          decide
      · by_cases there : code = 17
        · cases working : start.activeJob with
          | none =>
            simp only [open', there, working, ↓reduceIte]
            refine .ends (by rw [← working]; exact same) ⟨_, .afterError, rfl⟩ ?_
            rintro ⟨_, other, _, is, _⟩
            rw [← job, working] at is
            cases is
          | some job' =>
            cases purpose : job'.purpose with
            | immutable published =>
              simp only [open', there, working, purpose, ↓reduceIte]
              refine .reused rfl rfl (job ▸ working) purpose (by rw [← working]; exact same) ?_
                retries
              rw [← program]
              exact ⟨_, .afterError, rfl⟩
            | current generation number initial =>
              simp only [open', there, working, purpose, ↓reduceIte]
              refine .ends (by rw [← working]; exact same) ⟨_, .afterError, rfl⟩ ?_
              rintro ⟨_, other, _, is, other'⟩
              rw [← job, working] at is
              cases is
              rw [purpose] at other'
              cases other'
        · simp only [unable, there, ↓reduceIte]
          exact .ends same ⟨_, .afterError, rfl⟩ fun known => there known.1
    | close slot => exact .ends closed ⟨_, .afterError, rfl⟩ fun known => known.2
    | _ => exact .ends same ⟨_, .afterError, rfl⟩ fun known => known.2

/-- Calls whose good answer goes straight on. -/
def Straight : ModelIO.Call → Prop
  | .stat _ _ | .read _ | .write _ _ | .entropy _ | .random _ => False
  | _ => True

private theorem progress (m : MachineOf Held) (value : Nat) :
    ∃ counts, @settle Held (Held.world hash) m c id count role (.ok (m, value)) =
      Fvapi.Store.ModelIO.callProgress { m with counts } c id count role value := by
  obtain ⟨counts, counted⟩ := plain_count hash m (callName c) role (some true)
  exact ⟨counts, congrArg (Fvapi.Store.ModelIO.callProgress · c id count role value) counted⟩

variable {before : MachineOf Held} {value : Nat}

private theorem settle_ok (before m : MachineOf Held) :
    @settle Held (Held.world hash) before c id count role (.ok (m, value)) =
      @settle Held (Held.world hash) m c id count role (.ok (m, value)) := rfl

theorem settle_straight (straight : Straight c) :
    plain (@settle Held (Held.world hash) before c id count role (.ok (m, value))) = plain m ∧
      Then (@settle Held (Held.world hash) before c id count role (.ok (m, value))) m.program := by
  obtain ⟨counts, same⟩ := progress (hash := hash) (c := c) (id := id) (count := count)
    (role := role) m value
  rw [settle_ok, same]
  cases c <;> first | exact straight.elim | exact ⟨rfl, _, .after, rfl⟩

theorem settle_stat {slot : String} {kind : NodeKind} :
    plain (@settle Held (Held.world hash) before (.stat slot kind) id count role
        (.ok (m, value))) = plain m ∧
      Then (@settle Held (Held.world hash) before (.stat slot kind) id count role (.ok (m, value)))
        (.guardType slot kind :: m.program) := by
  obtain ⟨counts, same⟩ := progress (hash := hash) (c := .stat slot kind) (id := id)
    (count := count) (role := role) m value
  rw [settle_ok, same]
  exact ⟨rfl, _, .after, rfl⟩

theorem settle_read {slot : String} :
    plain (@settle Held (Held.world hash) before (.read slot) id count role
        (.ok (m, value))) = plain m ∧
      Then (@settle Held (Held.world hash) before (.read slot) id count role (.ok (m, value)))
        (if 0 < value then .before (.read slot) :: m.program else m.program) := by
  obtain ⟨counts, same⟩ := progress (hash := hash) (c := .read slot) (id := id) (count := count)
    (role := role) m value
  rw [settle_ok, same]
  by_cases more : 0 < value
  · rw [ite_eq_left more]
    refine ⟨?_, ?_⟩ <;> unfold Fvapi.Store.ModelIO.callProgress <;>
      simp only [more, ↓reduceIte] <;> first | rfl | exact ⟨_, .after, rfl⟩
  · rw [ite_eq_right more]
    refine ⟨?_, ?_⟩ <;> unfold Fvapi.Store.ModelIO.callProgress <;>
      simp only [more, ↓reduceIte] <;> first | rfl | exact ⟨_, .after, rfl⟩

theorem settle_write {slot : String} {bytes : Bytes} :
    plain (@settle Held (Held.world hash) before (.write slot bytes) id count role
        (.ok (m, value))) = plain m ∧
      Then (@settle Held (Held.world hash) before (.write slot bytes) id count role
          (.ok (m, value)))
        (if value = 0 ∧ ¬ bytes.isEmpty then [.abort (.io "write" .noProgress none)]
          else if value < bytes.size then
            .before (.write slot (bytes.extract value bytes.size)) :: m.program
          else m.program) := by
  obtain ⟨counts, same⟩ := progress (hash := hash) (c := .write slot bytes) (id := id)
    (count := count) (role := role) m value
  rw [settle_ok, same]
  by_cases stuck : value = 0 ∧ ¬ bytes.isEmpty
  · rw [ite_eq_left stuck]
    refine ⟨?_, ?_⟩ <;> unfold Fvapi.Store.ModelIO.callProgress <;>
      simp only [stuck, ↓reduceIte] <;> first | rfl | exact ⟨_, .after, rfl⟩
  · rw [ite_eq_right stuck]
    by_cases more : value < bytes.size
    · rw [ite_eq_left more]
      refine ⟨?_, ?_⟩ <;> unfold Fvapi.Store.ModelIO.callProgress <;>
        simp only [stuck, more, ↓reduceIte] <;> first | rfl | exact ⟨_, .after, rfl⟩
    · rw [ite_eq_right more]
      refine ⟨?_, ?_⟩ <;> unfold Fvapi.Store.ModelIO.callProgress <;>
        simp only [stuck, more, ↓reduceIte] <;> first | rfl | exact ⟨_, .after, rfl⟩

end Settle

end FvapiProof.Store.CrashAnswer
