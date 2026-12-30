import FvapiProof.Store.CrashMoves
import FvapiProof.Store.SurfaceAppend

open private Fvapi.Store.ModelIO.action Fvapi.Store.ModelIO.updateCount
  Fvapi.Store.ModelIO.executeStart Fvapi.Store.ModelIO.consumeSource
  Fvapi.Store.ModelIO.randomPurpose Fvapi.Store.ModelIO.callFailure
  Fvapi.Store.ModelIO.callProgress Fvapi.Store.ModelIO.closeFailed
  Fvapi.Store.ModelIO.retryable from Fvapi.Store.ModelIO
open private Fvapi.Store.Held.draw from Fvapi.Store.Held

/-! U4B, B5: sixteen random bytes, in however many calls a kernel gives them (contract
`docs/contracts/U4B-native.md` § 4). They touch no disk; what follows a draw needs of its id that it
is one: `Hex 32`. -/
namespace FvapiProof.Store.CrashDraw

open Fvapi.Store Fvapi.Store.ModelIO Fvapi.Sys
open FvapiSpec.StoreNative (Healthy Kernel Legal after)
open FvapiRef.Store.NativeCalls FvapiProof.Store.CrashTurn FvapiProof.Store.CrashAnswer
  FvapiProof.Store.CrashCalls FvapiProof.Store.CrashTable FvapiProof.Store.CrashMoves

/-- The machine without what a draw changes. -/
def still (m : MachineOf Held) : MachineOf Held :=
  { plain m with
    ids := [], cursors := [], temporaries := [], instances := [], entropyActive := none
    entropyPurpose := none, entropyOffset := 0, lastFact := none, lastEntropy := none
    persistence := { m.persistence with drawn := .empty } }

section Still

variable {m m' : MachineOf Held}

theorem still_plain (same : plain m' = plain m) : still m' = still m := by
  have : ∀ m : MachineOf Held, still m = still (plain m) := fun _ => rfl
  rw [this m', same, ← this]

theorem still_of {α : Type} (same : still m' = still m) (f : MachineOf Held → α)
    (reads : ∀ m, f (still m) = f m) : f m' = f m := by
  rw [← reads m', same, reads m]

theorem still_table {k : Kernel} {t : List Open} (same : still m' = still m)
    (table : Table m k t) : Table m' k t :=
  table.keeps (still_of same MachineOf.descriptions fun _ => rfl)
    (still_of same (fun m => m.persistence.entries) fun _ => rfl)
    (still_of same MachineOf.nextDescription fun _ => rfl)
    (still_of same MachineOf.locked fun _ => rfl)
    (by rw [still_of same MachineOf.readBuffers fun _ => rfl]; exact table.buffers) rfl rfl

theorem _root_.FvapiProof.Store.CrashMoves.At.still {I : Disk → Prop} {k : Kernel} {t : List Open}
    (at' : At I m k t)
    (same : CrashDraw.still m' = CrashDraw.still m) : At I m' k t :=
  ⟨at'.whole, at'.holds, still_table same at'.table⟩

end Still

/-- A draw under way: fewer than sixteen bytes are in. -/
structure Drawing (m : MachineOf Held) (purpose : EntropyPurpose) : Prop where
  active : m.entropyActive.isSome = true
  purpose : m.entropyPurpose = some purpose
  short : m.entropyOffset < 16
  kept : m.entropyOffset ≠ 0 → m.persistence.taped = false →
    m.persistence.drawn.size = m.entropyOffset

theorem Drawing.same {m m' : MachineOf Held} {purpose : EntropyPurpose} (d : Drawing m purpose)
    (same : plain m' = plain m) : Drawing m' purpose :=
  ⟨(same_of same MachineOf.entropyActive fun _ => rfl) ▸ d.active,
    (same_of same MachineOf.entropyPurpose fun _ => rfl).trans d.purpose,
    (same_of same MachineOf.entropyOffset fun _ => rfl) ▸ d.short, by
      rw [same_of same MachineOf.entropyOffset fun _ => rfl,
        same_of same (fun m => m.persistence) fun _ => rfl]
      exact d.kept⟩

section Draw

variable {hash : Hash} {m m' : MachineOf Held} {purpose : EntropyPurpose}

private theorem started {counts : List Count} (start : m.entropyActive = none ∨ Drawing m purpose)
    {s : MachineOf Held}
    (ran : Fvapi.Store.ModelIO.executeStart { m with counts } (.random purpose) = .ok s) :
    (still s = still m ∧ s.program = m.program ∧ s.retries = m.retries ∧ Drawing s purpose) ∧
      (m.entropyActive.isSome = true → s.entropyOffset = m.entropyOffset) := by
  unfold Fvapi.Store.ModelIO.executeStart at ran
  dsimp only [Fvapi.Store.ModelIO.randomPurpose, bind, Except.bind, pure, Except.pure] at ran
  rcases start with idle | drawing
  · have none' : ¬ ({ m with counts } : MachineOf Held).entropyActive.isSome = true := by
      show ¬ m.entropyActive.isSome = true
      rw [idle]
      exact Bool.false_ne_true
    simp only [none', ↓reduceIte, Bool.false_eq_true, Except.ok.injEq] at ran
    subst ran
    refine ⟨⟨?_, ?_, ?_, rfl, rfl, Nat.zero_lt_succ 15, fun h => absurd rfl h⟩, fun some' => ?_⟩
    all_goals first | (cases purpose <;> rfl) | (rw [idle] at some'; cases some')
  · have some' : ({ m with counts } : MachineOf Held).entropyActive.isSome = true := drawing.active
    have right : ¬ ({ m with counts } : MachineOf Held).entropyPurpose ≠ some purpose :=
      fun other => other drawing.purpose
    simp only [some', right, ↓reduceIte, Except.ok.injEq] at ran
    subst ran
    exact ⟨⟨rfl, rfl, rfl, drawing.active, drawing.purpose, drawing.short, drawing.kept⟩,
      fun _ => rfl⟩

/-- A draw's call on its way to the kernel. -/
theorem random_issue {role : String} {fault : Option ModelFaults.Result}
    (start : m.entropyActive = none ∨ Drawing m purpose)
    (ran : @issue Held (Held.world hash) m (.random purpose) role = .ok (m', fault)) :
    (still m' = still m ∧ m'.program = m.program ∧ m'.retries = m.retries ∧ Drawing m' purpose) ∧
      (m.entropyActive.isSome = true → m'.entropyOffset = m.entropyOffset) := by
  letI := Held.world hash
  unfold issue at ran
  obtain ⟨counts, counted⟩ := plain_count hash m (callName (.random purpose)) role none
  rw [counted] at ran
  cases first : Fvapi.Store.ModelIO.executeStart { m with counts } (.random purpose) with
  | error error => rw [first] at ran; cases ran
  | ok s =>
  have facts := started start first
  rw [first] at ran
  refine NativeRun.yields_of (post := fun (m' : MachineOf Held × Option ModelFaults.Result) =>
    (still m'.1 = still m ∧ m'.1.program = m.program ∧ m'.1.retries = m.retries ∧
      Drawing m'.1 purpose) ∧
        (m.entropyActive.isSome = true → m'.1.entropyOffset = m.entropyOffset)) ?_ ran
  have again : ∀ faults, (still { s with faults } = still m ∧
      ({ s with faults } : MachineOf Held).program = m.program ∧
      ({ s with faults } : MachineOf Held).retries = m.retries ∧
      Drawing { s with faults } purpose) ∧ (m.entropyActive.isSome = true →
        ({ s with faults } : MachineOf Held).entropyOffset = m.entropyOffset) := fun faults =>
    have ⟨⟨same, program, retries, on⟩, offset⟩ := facts
    ⟨⟨same, program, retries, on.active, on.purpose, on.short, on.kept⟩, offset⟩
  repeat' (first
    | (with_reducible apply NativeRun.yields_throw)
    | (with_reducible apply NativeRun.yields_error)
    | (with_reducible apply NativeRun.yields_pure)
    | (with_reducible apply NativeRun.yields_ok)
    | (with_reducible apply NativeRun.yields_bind; intro _ same; try cases same)
    | split
    | (dsimp only))
  all_goals first | exact facts | exact again _

/-- Unseen, it always gets there. -/
theorem random_open (start : m.entropyActive = none ∨ Drawing m purpose)
    (unseen : m.persistence.observed = false) (role : String) :
    ∃ s, @issue Held (Held.world hash) m (.random purpose) role = .ok (s, none) := by
  letI := Held.world hash
  obtain ⟨counts, counted⟩ := plain_count hash m (callName (.random purpose)) role none
  have first : ∃ s, Fvapi.Store.ModelIO.executeStart { m with counts } (.random purpose) = .ok s ∧
      s.persistence.observed = false := by
    unfold Fvapi.Store.ModelIO.executeStart
    dsimp only [Fvapi.Store.ModelIO.randomPurpose, bind, Except.bind, pure, Except.pure]
    rcases start with idle | drawing
    · have none' : ¬ ({ m with counts } : MachineOf Held).entropyActive.isSome = true := by
        show ¬ m.entropyActive.isSome = true
        rw [idle]
        exact Bool.false_ne_true
      simp only [none', ↓reduceIte, Bool.false_eq_true]
      exact ⟨_, rfl, by cases purpose <;> exact unseen⟩
    · have some' : ({ m with counts } : MachineOf Held).entropyActive.isSome = true :=
        drawing.active
      have right : ¬ ({ m with counts } : MachineOf Held).entropyPurpose ≠ some purpose :=
        fun other => other drawing.purpose
      simp only [some', right, ↓reduceIte]
      exact ⟨_, rfl, unseen⟩
  obtain ⟨s, first, quiet⟩ := first
  refine ⟨s, ?_⟩
  unfold issue
  rw [counted, first]
  show (if !s.persistence.observed then _ else _) = _
  rw [quiet]
  rfl

theorem going_random {id n : Nat} {role : String} {rest : List Instruction}
    (head : m.program = .execute (.random purpose) id n role :: rest)
    (start : m.entropyActive = none ∨ Drawing m purpose) : Going hash m where
  left := by rw [head]; exact List.cons_ne_nil _ _
  on := by rw [head]; exact fun same => by cases same
  asks := fun unseen c' id' n' role' rest' same => by
    rw [head] at same
    cases same
    obtain ⟨s, issued⟩ := random_open (hash := hash) (m := { m with program := rest })
      (purpose := purpose) (start.imp (fun idle => idle) fun drawing => drawing.same rfl) unseen
        role
    exact ⟨_, _, _, _, _, _, s, none, head, issued, rfl⟩

/-- Where an answered draw leads: a machine whose storage works draws on to the end. -/
inductive Way (sick : Prop) (m : MachineOf Held) (purpose : EntropyPurpose) (s : MachineOf Held) :
    Prop
  | ends {error : RuntimeError} : still s = still m → Then s [.abort error] → sick →
      Way sick m purpose s
  | more : still s = still m → Then s (.before (.random purpose) :: m.program) →
      Drawing s purpose → m.entropyOffset < s.entropyOffset ∨
        s.entropyOffset = m.entropyOffset ∧ m.retries < s.retries ∧ s.retries ≤ 64 →
      Way sick m purpose s
  | told {fact : Entropy} : still s = still m → Then s m.program → s.entropyActive = none →
      s.lastFact = some fact →
      (∀ id, fact = .candidate id → Hex 32 id ∧ s.lastEntropy = some id) →
      ((sick → m.collectingEntropy = false) → ∃ id, fact = .candidate id) → Way sick m purpose s

variable {id count : Nat} {role : String} {sick : Prop}

private theorem random_failed (sick' : sick) (drawing : Drawing m purpose)
    (first : m.primaryError = none) (failure : RuntimeError) :
    Way sick m purpose (@settle Held (Held.world hash) m (.random purpose) id count role
      (.error failure)) := by
  letI := Held.world hash
  show Way sick m purpose (Fvapi.Store.ModelIO.callFailure m (.random purpose) id count role _)
  unfold Fvapi.Store.ModelIO.callFailure
  obtain ⟨counts, counted⟩ := plain_count hash m (callName (.random purpose)) role (some false)
  have open' : Fvapi.Store.ModelIO.closeFailed { m with counts } (.random purpose) =
      { m with counts } := rfl
  have none' : ¬ ({ m with counts } : MachineOf Held).primaryError.isSome = true := by
    show ¬ m.primaryError.isSome = true
    rw [first]; exact Bool.false_ne_true
  obtain ⟨errno, is⟩ : ∃ errno, ∀ m' : MachineOf Held,
      World.errnoOf m' (.random purpose) failure = errno := ⟨_, fun _ => rfl⟩
  simp only [counted, open', is]
  rw [ite_eq_right none']
  have once : Fvapi.Store.ModelIO.retryable (.random purpose) = true := rfl
  have entropy : callName (.random purpose) = "entropy" := rfl
  have again : ∀ {s : MachineOf Held}, plain s = plain m → s.entropyActive = m.entropyActive →
      s.entropyPurpose = m.entropyPurpose → s.entropyOffset = m.entropyOffset → Drawing s purpose :=
    fun same active is offset => ⟨active ▸ drawing.active, is ▸ drawing.purpose,
      offset ▸ drawing.short, by
        rw [offset, same_of same (fun m => m.persistence) fun _ => rfl]; exact drawing.kept⟩
  by_cases four : errno = 4
  · by_cases little : m.retries < 64
    · simp only [four, once, little, and_self, ↓reduceIte]
      exact .more rfl ⟨_, .afterError, rfl⟩ (again rfl rfl rfl rfl)
        (.inr ⟨rfl, Nat.lt_succ_self _, little⟩)
    · simp only [four, once, little, and_self, ↓reduceIte, entropy, true_and]
      split
      · next collects =>
        exact .told rfl ⟨_, .afterError, rfl⟩ rfl rfl (fun _ h => by cases h)
          fun not => absurd ((not sick').symm.trans collects) Bool.false_ne_true
      · exact .ends rfl ⟨_, .afterError, rfl⟩ sick'
  · simp only [four, false_and, ↓reduceIte, entropy, true_and]
    split
    · next collects =>
      exact .told rfl ⟨_, .afterError, rfl⟩ rfl rfl (fun _ h => by cases h)
        fun not => absurd ((not sick').symm.trans collects) Bool.false_ne_true
    · exact .ends rfl ⟨_, .afterError, rfl⟩ sick'

private theorem draw_ways {bytes : Fvapi.Store.Bytes} (drawing : Drawing m purpose)
    (fits : ¬ 16 - m.entropyOffset < bytes.size) :
    (m.persistence.taped = true ∧ ∃ error, Fvapi.Store.Held.draw m bytes = .error error) ∨
      ∃ m', Fvapi.Store.Held.draw m bytes = .ok (m', bytes.size) ∧ still m' = still m ∧
        (m'.program = m.program ∧ m'.retries = m.retries) ∧ m'.entropyActive.isSome = true ∧
        m'.entropyPurpose = some purpose ∧ m'.entropyOffset = m.entropyOffset ∧
        (m.entropyOffset + bytes.size < 16 → m'.persistence.taped = false →
          m'.persistence.drawn.size = m.entropyOffset + bytes.size) ∧
        (16 ≤ m.entropyOffset + bytes.size →
          ∃ id, Hex 32 id ∧ m'.entropyActive = some (.candidate id)) := by
  have short := drawing.short
  unfold Fvapi.Store.Held.draw
  split
  · next taped =>
    split
    · next id active =>
      split
      · next hex =>
        exact .inr ⟨m, rfl, rfl, ⟨rfl, rfl⟩, drawing.active, drawing.purpose, rfl,
          fun _ no => absurd (no.symm.trans taped) Bool.false_ne_true, fun _ => ⟨id, hex, active⟩⟩
      · exact .inl ⟨taped, _, rfl⟩
    · exact .inl ⟨taped, _, rfl⟩
  · next free =>
    have free : m.persistence.taped = false := by simpa using free
    have size : (if m.entropyOffset = 0 then bytes else
        Fvapi.Store.joined m.persistence.drawn bytes).size = m.entropyOffset + bytes.size := by
      split
      · next start => rw [start, Nat.zero_add]
      · next on =>
        have kept := drawing.kept on free
        unfold Fvapi.Store.joined
        split
        · omega
        · rw [ByteArray.size_append, kept]
    dsimp only
    generalize (if m.entropyOffset = 0 then bytes else
      Fvapi.Store.joined m.persistence.drawn bytes) = drawn at size ⊢
    split
    · exact .inr ⟨_, rfl, rfl, ⟨rfl, rfl⟩, drawing.active, drawing.purpose, rfl, fun _ _ => size,
        fun all => by omega⟩
    · have full : drawn.size = 16 := by omega
      have hex := FvapiProof.Store.History.hexShape drawn
      rw [full] at hex
      exact .inr ⟨_, rfl, rfl, ⟨rfl, rfl⟩, rfl, drawing.purpose, rfl, fun less => by omega,
        fun _ => ⟨_, hex, rfl⟩⟩

private theorem random_told {before : MachineOf Held} {value : Nat}
    (active : m.entropyActive.isSome = true) (is : m.entropyPurpose = some purpose)
    (more : m.entropyOffset + value < 16 → m.persistence.taped = false →
      m.persistence.drawn.size = m.entropyOffset + value)
    (all : 16 ≤ m.entropyOffset + value →
      ∃ id, Hex 32 id ∧ m.entropyActive = some (.candidate id)) (some' : sick ∨ value ≠ 0) :
    Way sick m purpose (@settle Held (Held.world hash) before (.random purpose) id count role
      (.ok (m, value))) := by
  obtain ⟨counts, counted⟩ := plain_count hash m (callName (.random purpose)) role (some true)
  have same : @settle Held (Held.world hash) before (.random purpose) id count role
      (.ok (m, value)) = Fvapi.Store.ModelIO.callProgress { m with counts } (.random purpose) id
        count role value :=
    congrArg (Fvapi.Store.ModelIO.callProgress · (.random purpose) id count role value) counted
  rw [same]
  unfold Fvapi.Store.ModelIO.callProgress
  have random : (Fvapi.Store.ModelIO.randomPurpose (.random purpose)).isSome = true := rfl
  simp only [random, ↓reduceIte]
  by_cases none' : value = 0
  · simp only [none', ↓reduceIte]
    split
    · exact .ends rfl ⟨_, .after, rfl⟩ (some'.resolve_right fun other => other none')
    · next collects =>
      exact .told rfl ⟨_, .after, rfl⟩ rfl rfl (fun _ h => by cases h)
        fun not => absurd (by
          rw [not (some'.resolve_right fun other => other none')]; exact Bool.false_ne_true)
            collects
  · by_cases less : m.entropyOffset + value < 16
    · simp only [none', less, ↓reduceIte]
      exact .more rfl ⟨_, .after, rfl⟩ ⟨active, is, less, fun _ free => more less free⟩
        (.inl (Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero none')))
    · obtain ⟨id', hex, candidate⟩ := all (Nat.not_lt.mp less)
      simp only [none', less, ↓reduceIte, candidate, Option.getD_some]
      exact .told rfl ⟨_, .after, rfl⟩ rfl rfl (fun id is => by cases is; exact ⟨hex, rfl⟩)
        fun _ => ⟨id', rfl⟩

/-- Whatever a kernel answers to a draw. -/
theorem random_way {reply : Files.Reply} {result : Except RuntimeError (MachineOf Held × Nat)}
    {k : Kernel} {size : Nat} (drawing : Drawing m purpose) (first : m.primaryError = none)
    (well : sick ∨ Healthy k (.random size) (replyOf reply))
    (untaped : sick ∨ m.persistence.taped = false)
    (took : Held.take m (.random purpose) reply = some result) :
    Way sick m purpose
      (@settle Held (Held.world hash) m (.random purpose) id count role result) := by
  cases reply with
  | errno code =>
    cases code with
    | zero => cases took
    | succ code =>
      cases (Option.some.inj took)
      exact random_failed (well.elim (fun h => h) fun h => h.elim) drawing first _
  | bytes bytes =>
    have took : (if 16 - m.entropyOffset < bytes.size then none else
      some (Fvapi.Store.Held.draw m bytes)) = some result := took
    split at took
    · cases took
    · next fits =>
      rcases draw_ways drawing fits with ⟨taped, error, is⟩ | ⟨m', is, same, ⟨program, tried⟩,
        active, purpose', offset, more, all⟩
      · rw [is] at took
        cases took
        exact random_failed (untaped.resolve_right fun not =>
          Bool.false_ne_true (not.symm.trans taped)) drawing first _
      · rw [is] at took
        cases took
        have way := random_told (hash := hash) (before := m) (id := id) (count := count)
          (role := role) (m := m') (value := bytes.size) (purpose := purpose)
          active purpose' (offset ▸ more) (offset ▸ all)
            (well.imp_right fun some' none' => some' (by
            show bytes.data.toList = []
            exact List.eq_nil_of_length_eq_zero none'))
        have collects : m'.collectingEntropy = m.collectingEntropy :=
          still_of same MachineOf.collectingEntropy fun _ => rfl
        cases way with
        | ends is after' sick' => exact .ends (is.trans same) after' sick'
        | more is after' on further =>
          exact .more (is.trans same) (program ▸ after') on
            (by rw [← offset, ← tried]; exact further)
        | told is after' idle fact known sure =>
          exact .told (is.trans same) (program ▸ after') idle fact known (collects ▸ sure)
  | _ => cases took

end Draw

section Steps

variable {hash : Hash} {sick : Prop} {ask : Kernel → FvapiSpec.StoreNative.Call → Prop} [Draws ask]
  {I : Disk → Prop} {done : MachineOf Held → Kernel → Prop}
  {rest : List Instruction} {t : List Open} {k : Kernel} {purpose : EntropyPurpose}

/-- The bytes + the tries that a draw has left. -/
def ahead (m : MachineOf Held) : Nat :=
  (if m.entropyActive.isSome then 16 - m.entropyOffset else 17) * 65 + (64 - m.retries)

/-- A draw to its end: an id, or none while the policy collects one, or the run ends: the last two
on a sick machine alone. -/
theorem draw_keeps {m : MachineOf Held} (at' : At I m k t)
    (untaped : sick ∨ m.persistence.taped = false)
    (start : m.entropyActive = none ∨ Drawing m purpose)
    (head : m.program = .before (.random purpose) :: rest) (first : m.primaryError = none)
    (next : ∀ (m' : MachineOf Held) (fact : Entropy), still m' = still m → m'.program = rest →
      At I m' k t → m'.entropyActive = none → m'.lastFact = some fact →
      (∀ id, fact = .candidate id → Hex 32 id ∧ m'.lastEntropy = some id) →
      ((sick → m.collectingEntropy = false) → ∃ id, fact = .candidate id) →
      Keeps hash sick ask (Good I) done m' k) :
    Keeps hash sick ask (Good I) done m k := by
  obtain ⟨left, few⟩ : ∃ left, ahead m ≤ left := ⟨_, Nat.le_refl _⟩
  induction left using Nat.strongRecOn generalizing m with
  | ind left ih =>
  refine inner_keeps head (by simp) ⟨t, at'⟩ ?_ ?_
  · intro unseen e broke
    obtain ⟨m', ran⟩ := records_run (hash := hash) (m := { m with program := rest }) (.inr ⟨_, rfl⟩)
      unseen
    rw [ran] at broke
    cases broke
  · intro m1 ran
    have ran := before_ran ran
    have same : plain m1 = plain m := ran.1
    obtain ⟨id, count, role, before⟩ := ran.2.1
    have before : m1.program = .execute (.random purpose) id count role :: rest := before
    have start1 : ({ m1 with program := rest } : MachineOf Held).entropyActive = none ∨
        Drawing { m1 with program := rest } purpose := start.imp
      (fun idle => (same_of same MachineOf.entropyActive fun _ => rfl).trans idle)
      fun d => d.same same
    have legal : ∀ {m2 : MachineOf Held} {fault : Option ModelFaults.Result} {role : String},
        @issue Held (Held.world hash) { m1 with program := rest } (.random purpose) role =
          .ok (m2, fault) → Legal k (callOf (.random (16 - m2.entropyOffset))) := fun issued => by
      have short := (random_issue start1 issued).1.2.2.2.short
      exact ⟨by omega, by omega⟩
    refine .on (going_random before (start.imp
      (fun idle => (same_of same MachineOf.entropyActive fun _ => rfl).trans idle)
      fun drawing => drawing.same same)) ⟨t, at'.same same⟩ ?_ ⟨?_, ?_⟩ ?_
    · intro libc' asked
      obtain ⟨c', id', n', role', rest', m2, fault, execute, issued, requested⟩ := asked
      rw [before] at execute
      cases execute
      cases (Option.some.inj requested)
      exact ⟨legal issued, trivial, Draws.draws, .inl trivial⟩
    · intro _ i rest' e program other _
      rw [before] at program
      cases program
      exact absurd rfl (other _ _ _ _)
    · intro libc' asked
      obtain ⟨c', id', n', role', rest', m2, fault, execute, issued, requested⟩ := asked
      rw [before] at execute
      cases execute
      cases (Option.some.inj requested)
      exact .inr (CrashServed.legal_served (legal issued) rfl)
    · intro m3 k3 turn
      cases turn with
      | inner _ program other _ =>
        rw [before] at program
        cases program
        exact absurd rfl (other _ _ _ _)
      | call _ program issued requested inside well took =>
        rw [before] at program
        cases program
        obtain ⟨issue, offset⟩ := random_issue start1 issued
        have same2 := issue.1.trans (still_plain (m' := { m1 with program := rest }) same)
        cases (Option.some.inj requested)
        rename_i m2 fault reply result _
        have stays : k3 = k := by
          cases reply with
          | errno code =>
            cases code with
            | zero => cases inside
            | succ code =>
              simpa [after, replyOf, callOf, FvapiSpec.StoreNative.renamed] using inside
          | bytes bytes =>
            simp only [replyOf, callOf, after] at inside
            split at inside
            · exact List.mem_singleton.mp inside
            · cases inside
          | _ => cases took
        subst stays
        have collects := still_of same2 MachineOf.collectingEntropy fun _ => rfl
        have way := random_way (hash := hash) (id := id) (count := count) (role := role)
          issue.2.2.2 ((still_of same2 MachineOf.primaryError fun _ => rfl).trans first) well
          (untaped.imp_right (still_of same2 (fun m => m.persistence.taped) fun _ => rfl).trans)
          took
        have was : ahead m = (if m.entropyActive.isSome then 16 - m2.entropyOffset else 17) * 65 +
            (64 - m2.retries) := by
          have tried : m2.retries = m.retries := issue.2.2.1.trans ran.2.2
          have active : m1.entropyActive = m.entropyActive :=
            same_of same MachineOf.entropyActive fun _ => rfl
          have offset1 : m1.entropyOffset = m.entropyOffset :=
            same_of same MachineOf.entropyOffset fun _ => rfl
          unfold ahead
          rw [tried]
          split
          · next some' => rw [show m2.entropyOffset = m.entropyOffset from
              (offset (by rw [show ({ m1 with program := rest } : MachineOf Held).entropyActive =
                m.entropyActive from active]; exact some')).trans offset1]
          · rfl
        generalize @settle Held (Held.world hash) _ (.random purpose) id count role _ = s at way ⊢
        cases way with
        | ends is after' sick' =>
          obtain ⟨i, hook, program'⟩ := after'
          exact hook_keeps hook program' ⟨t, at'.still (is.trans same2)⟩ fun m4 same4 program4 _ =>
            abort_keeps sick' program4
              ⟨t, at'.still ((still_plain same4).trans (is.trans same2))⟩
        | more is after' on further =>
          obtain ⟨i, hook, program'⟩ := after'
          refine hook_keeps hook program' ⟨t, at'.still (is.trans same2)⟩
            fun m4 same4 program4 tried4 => ?_
          have same5 := (still_plain same4).trans (is.trans same2)
          have on4 := on.same same4
          have fewer : ahead m4 < left := by
            have offset4 : m4.entropyOffset = s.entropyOffset :=
              same_of same4 MachineOf.entropyOffset fun _ => rfl
            have short := on.short
            have short2 := issue.2.2.2.short
            refine Nat.lt_of_lt_of_le ?_ few
            rw [was]
            unfold ahead
            rw [ite_eq_left on4.active, offset4, tried4]
            split <;> omega
          refine ih _ fewer (at'.still same5)
            (untaped.imp_right (still_of same5 (fun m => m.persistence.taped) fun _ => rfl).trans)
            (.inr on4) (program4.trans (congrArg _ issue.2.1))
            ((still_of same5 MachineOf.primaryError fun _ => rfl).trans first) ?_ (Nat.le_refl _)
          intro m5 fact same6 program5 at5 idle told known sure
          exact next m5 fact (same6.trans same5) program5 at5 idle told known
            fun not => sure fun ill =>
              (still_of same5 MachineOf.collectingEntropy fun _ => rfl).trans (not ill)
        | told is after' idle told known sure =>
          obtain ⟨i, hook, program'⟩ := after'
          refine hook_keeps hook program' ⟨t, at'.still (is.trans same2)⟩
            fun m4 same4 program4 _ => ?_
          have same5 := (still_plain same4).trans (is.trans same2)
          exact next m4 _ same5 (program4.trans issue.2.1) (at'.still same5)
            ((same_of same4 MachineOf.entropyActive fun _ => rfl).trans idle)
            ((same_of same4 MachineOf.lastFact fun _ => rfl).trans told)
            (fun id is => ⟨(known id is).1,
              (same_of same4 MachineOf.lastEntropy fun _ => rfl).trans (known id is).2⟩)
            fun not => sure fun ill => collects.trans (not ill)

end Steps

end FvapiProof.Store.CrashDraw
