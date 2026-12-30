import FvapiProof.Code.Instr

/-! Instructions one behind the other: a constant expression up to its `end`, a function's code up
to the end of its bytes. -/
namespace FvapiProof.Code

open FvapiSpec.Code (Form Piece)
open FvapiSpec.Near (space thing)
open Fvapi.Code

variable {α β γ δ : Type} {file : ByteArray}

/-! ## One instruction -/

theorem steps_known (group : UInt8) (code : Nat) :
    Steps file (known (follows group code)) (FvapiSpec.Code.operands group code) := by
  cases own : follows group code with
  | none =>
    rw [operands_none own]
    constructor
    · intro _ _ _ _ _ _ _ h
      cases h
    · intro _ _ _ _ _ _ _ _ h
      exact h.elim
  | some own => exact steps_operands own

/-- An instruction as a step. -/
def instructionStep : Step := fun met => byte >>= fun first => operands first met

theorem steps_first (first : UInt8) : Steps file (operands first)
    (if first < 0xFC then FvapiSpec.Code.operands 0 first.toNat else
      FvapiSpec.Code.before FvapiSpec.Code.index fun code => FvapiSpec.Code.operands first code) :=
        by
  refine steps_ite (step := known (single[first.toNat]?).join)
    (other := fun met => index >>= fun code => known (follows first code) met) Iff.rfl ?_ ?_
  · have own := steps_known (file := file) 0 first.toNat
    rw [← single_same] at own
    exact own
  · exact exact_index.before (step := fun code => known (follows first code)) (steps_known first)

theorem steps_instruction : Steps file instructionStep FvapiSpec.Code.instruction :=
  exact_byte.before (step := operands) steps_first

/-- An instruction's bytes begin with its opcode; it is `end` where that is. -/
theorem instruction_first {ps : List Piece} {bytes : List UInt8}
    (own : FvapiSpec.Code.instruction ps bytes) :
    ∃ first more, bytes = first :: more ∧ (ps = FvapiSpec.Code.last ↔ first = 0x0B) := by
  obtain ⟨first, front, back, more, rfl, rfl, rest, rfl⟩ := own
  refine ⟨first, back, rfl, ?_⟩
  constructor
  · intro same
    injection same with same
    injection same
  · intro same
    subst same
    simp only [show (0x0B : UInt8) < 0xFC from by decide, ite_true] at rest
    have none_ : FvapiSpec.Code.operands 0 (0x0B : UInt8).toNat = pure [] := by
      have known : FvapiSpec.Code.follows 0 (0x0B : UInt8).toNat = some [] := by decide
      simp only [FvapiSpec.Code.operands, known]
      rfl
    rw [none_] at rest
    obtain ⟨rfl, rfl⟩ := rest
    rfl

theorem instruction_runs (met : Array Mention) (part : Part) (place : Nat) :
    instruction met part place = match instructionStep met part place with
      | .error cause => .error cause
      | .ok (out, next) => .ok ((match byte part place with
          | .ok (first, _) => first == 0x0B
          | .error _ => false, out), next) := by
  simp only [instruction, instructionStep, bind_run, pure_run]
  cases byte part place with
  | error => rfl
  | ok pair =>
    obtain ⟨first, next⟩ := pair
    simp only []
    cases operands first met part next with
    | error => rfl
    | ok => rfl

theorem instruction_sound {met out : Array Mention} {ended : Bool} {stop : Nat}
    {within : stop ≤ file.size}
    {place next : Nat} (ps : place ≤ stop)
    (h : instruction met ⟨file, stop, within⟩ place = .ok ((ended, out), next)) :
    ∃ new, Left met out place next new ∧ place < next ∧ next ≤ stop ∧
      FvapiSpec.Code.instruction (pieces file place new next) (slice file place next) ∧
      (ended = true ↔ pieces file place new next = FvapiSpec.Code.last) := by
  rw [instruction_runs] at h
  split at h
  · cases h
  · rename_i out' next' hs
    injection h with h
    injection h with hp hn
    injection hp with he ho
    subst hn ho
    obtain ⟨new, left, ns, f⟩ := steps_instruction.sound ps hs
    obtain ⟨first, more, bytes, which⟩ := instruction_first f
    have moved : place < next' := by
      have long := slice_length (file := file) (first := place) (Nat.le_trans ns within)
      rw [bytes] at long
      simp at long
      omega
    refine ⟨new, left, moved, ns, f, ?_⟩
    obtain ⟨inside, here_⟩ := first_byte (Nat.le_trans ns within) bytes
    have read : byte ⟨file, stop, within⟩ place = .ok (first, place + 1) := by
      simp only [byte, one]
      rw [dite_eq_left (Nat.lt_of_lt_of_le moved ns)]
      simp only [here_, ite_true]
    rw [read] at he
    rw [← he, which]
    exact beq_iff_eq

theorem instruction_whole (met : Array Mention) {stop : Nat} {within : stop ≤ file.size}
    {place next : Nat} {ps : List Piece} (pn : place ≤ next) (ns : next ≤ stop)
    (h : FvapiSpec.Code.instruction ps (slice file place next)) :
    ∃ ended out new, instruction met ⟨file, stop, within⟩ place = .ok ((ended, out), next) ∧
      Left met out place next new ∧ place < next ∧ pieces file place new next = ps ∧
      (ended = true ↔ ps = FvapiSpec.Code.last) := by
  obtain ⟨out, new, hs, left, rfl⟩ := steps_instruction.whole met (within := within) pn ns h
  have run := instruction_runs met ⟨file, stop, within⟩ place
  rw [hs] at run
  obtain ⟨new', left', moved, _, _, which⟩ := instruction_sound (Nat.le_trans pn ns) run
  have : new' = new := List.append_cancel_left (left'.1.symm.trans left.1)
  subst this
  exact ⟨_, out, new', run, left, moved, rfl, which⟩

/-! ## Constant expressions -/

theorem expressionFrom_sound : (fuel : Nat) → {stop : Nat} → {within : stop ≤ file.size} →
    {place next : Nat} → place ≤ stop →
    expressionFrom fuel ⟨file, stop, within⟩ place = .ok ((), next) →
      place ≤ next ∧ next ≤ stop ∧ FvapiSpec.Code.expression () (slice file place next)
  | 0, _, _, _, _, _, h => by cases h
  | fuel + 1, stop, within, place, next, ps, h => by
    simp only [expressionFrom, bind_run] at h
    split at h
    · cases h
    · rename_i value mid hi
      obtain ⟨ended, out⟩ := value
      simp only [] at h
      obtain ⟨new, left, moved, ms, f, which⟩ := instruction_sound ps hi
      cases ended with
      | true =>
        injection h with h
        injection h with _ hn
        subst hn
        refine ⟨Nat.le_of_lt moved, ms, [], [], ?_, ⟨0, rfl, rfl⟩, by simp⟩
        rw [which.mp rfl] at f
        obtain ⟨first, more, bytes, isEnd⟩ := instruction_first f
        have : first = 0x0B := isEnd.mp rfl
        subst this
        obtain ⟨first, front, back, more', split, rfl, rest, same⟩ := f
        injection same with same rest'
        injection same with same
        subst same
        simp only [show (0x0B : UInt8) < 0xFC from by decide, ite_true] at rest
        have known : FvapiSpec.Code.follows 0 (0x0B : UInt8).toNat = some [] := by decide
        simp only [FvapiSpec.Code.operands, known] at rest
        obtain ⟨_, rfl⟩ := rest
        exact split
      | false =>
        obtain ⟨mn, ns, before, front, split, ⟨n, many_⟩, none_⟩ :=
          expressionFrom_sound fuel ms h
        refine ⟨Nat.le_trans left.2.le mn, ns, pieces file place new mid :: before,
          slice file place mid ++ front, ?_, ⟨n + 1, ?_⟩, ?_⟩
        · rw [← slice_append left.2.le mn, split, List.append_assoc]
        · exact ⟨_, _, _, rfl, f, before, front, [], by simp, many_, rfl, rfl⟩
        · intro has
          rcases List.mem_cons.mp has with same | has
          · exact Bool.noConfusion (which.mpr same.symm)
          · exact none_ has

theorem end_spells : FvapiSpec.Code.instruction FvapiSpec.Code.last [0x0B] := by
  refine ⟨0x0B, [0x0B], [], [], rfl, rfl, ?_, rfl⟩
  have known : FvapiSpec.Code.follows 0 (0x0B : UInt8).toNat = some [] := by decide
  simp only [show (0x0B : UInt8) < 0xFC from by decide, ite_true, FvapiSpec.Code.operands, known]
  exact ⟨rfl, rfl⟩

theorem expressionFrom_whole : (fuel : Nat) → {stop : Nat} → {within : stop ≤ file.size} →
    {place next : Nat} → place ≤ next → next ≤ stop → stop - place < fuel →
    (n : Nat) → (before : List (List Piece)) → (front : List UInt8) →
    slice file place next = front ++ [0x0B] →
    FvapiSpec.Code.times n FvapiSpec.Code.instruction before front → FvapiSpec.Code.last ∉ before →
      expressionFrom fuel ⟨file, stop, within⟩ place = .ok ((), next)
  | 0, _, _, _, _, _, _, lt, _, _, _, _, _, _ => by omega
  | fuel + 1, stop, within, place, next, pn, ns, lt, 0, before, front, split, h, _ => by
    obtain ⟨_, rfl⟩ := h
    have f := end_spells
    rw [List.nil_append] at split
    rw [← split] at f
    obtain ⟨ended, out, new, hi, _, _, _, which⟩ := instruction_whole #[] (within := within) pn ns f
    simp only [expressionFrom, bind_run, hi, which.mpr rfl]
    rfl
  | fuel + 1, stop, within, place, next, pn, ns, lt, n + 1, before, front, split, h, none_ => by
    obtain ⟨first, one, two, rfl, f, more, three, four, rfl, g, rfl, rfl⟩ := h
    rw [List.append_nil, List.append_assoc] at split
    obtain ⟨fits, ha, hb⟩ := slice_split pn (Nat.le_trans ns within) split
    rw [← ha] at f
    obtain ⟨ended, out, new, hi, _, moved, _, which⟩ :=
      instruction_whole #[] (within := within) (Nat.le_add_right _ _) (Nat.le_trans fits ns) f
    have : ended = false := by
      cases ended with
      | false => rfl
      | true => exact absurd (List.mem_cons.mpr (.inl (which.mp rfl).symm)) none_
    subst this
    simp only [expressionFrom, bind_run, hi]
    exact expressionFrom_whole fuel fits ns (by omega) n more three hb g
      fun has => none_ (List.mem_cons_of_mem _ has)

theorem exact_expression : Exact file expression FvapiSpec.Code.expression id where
  sound := fun ps h => expressionFrom_sound _ ps h
  whole := by
    intro stop within place next b pn ns h
    obtain ⟨before, front, split, ⟨n, many_⟩, none_⟩ := h
    exact ⟨(), expressionFrom_whole _ pn ns (by
      simp only []; omega) n before front split many_ none_, rfl⟩

/-! ## A function's code -/

theorem toEnd_sound : (fuel : Nat) → {met out : Array Mention} → {stop : Nat} →
    {within : stop ≤ file.size} → {place : Nat} → place ≤ stop →
    toEnd fuel met ⟨file, stop, within⟩ place = .ok out →
      ∃ new, Left met out place stop new ∧ ∃ all n,
        FvapiSpec.Code.times n FvapiSpec.Code.instruction all (slice file place stop) ∧
        all.getLast? = some FvapiSpec.Code.last ∧ pieces file place new stop = all.flatten
  | 0, _, _, _, _, _, _, h => by cases h
  | fuel + 1, met, out, stop, within, place, ps, h => by
    simp only [toEnd] at h
    split at h
    · cases h
    · rename_i ended mid next hi
      obtain ⟨new, left, moved, ns, f, which⟩ := instruction_sound ps hi
      split at h
      · rename_i last
        split at h
        · rename_i isEnd
          injection h with h
          subst h last
          refine ⟨new, left, [pieces file place new next], 1, ?_, ?_, by simp⟩
          · exact ⟨_, _, [], by simp, f, [], [], [], rfl, ⟨rfl, rfl⟩, rfl, rfl⟩
          · simp [which.mp isEnd]
        · cases h
      · obtain ⟨more, left', all, n, many_, last, same⟩ := toEnd_sound fuel ns h
        refine ⟨new ++ more, left.join left', pieces file place new next :: all, n + 1, ?_, ?_, ?_⟩
        · exact ⟨_, _, _, (slice_append left.2.le ns).symm, f, all, _, [], by simp, many_, rfl, rfl⟩
        · cases all with
          | nil => cases last
          | cons one all => simpa [List.getLast?_cons_cons] using last
        · rw [pieces_join left'.2 left.2, same, List.flatten_cons]

theorem toEnd_whole : (fuel : Nat) → (met : Array Mention) → {stop : Nat} →
    {within : stop ≤ file.size} → {place : Nat} → place ≤ stop → stop - place < fuel →
    (n : Nat) → (all : List (List Piece)) →
    FvapiSpec.Code.times n FvapiSpec.Code.instruction all (slice file place stop) →
    all.getLast? = some FvapiSpec.Code.last →
      ∃ out new, toEnd fuel met ⟨file, stop, within⟩ place = .ok out ∧ Left met out place stop new ∧
        pieces file place new stop = all.flatten
  | 0, _, _, _, _, _, lt, _, _, _, _ => by omega
  | fuel + 1, met, stop, within, place, ps, lt, 0, all, h, last => by
    obtain ⟨rfl, _⟩ := h
    cases last
  | fuel + 1, met, stop, within, place, ps, lt, n + 1, all, h, last => by
    obtain ⟨first, one, two, split, f, more, three, four, rfl, g, rfl, rfl⟩ := h
    rw [List.append_nil] at split
    obtain ⟨fits, ha, hb⟩ := slice_split ps within split
    rw [← ha] at f
    obtain ⟨ended, out, new, hi, left, moved, rfl, which⟩ :=
      instruction_whole met (within := within) (Nat.le_add_right _ _) fits f
    simp only [toEnd, hi]
    by_cases done : place + one.length = stop
    · rw [ite_eq_left done]
      have : three = [] := by
        rw [← hb, done, slice_self]
      subst this
      have none_ : more = [] := by
        cases n with
        | zero => exact g.1
        | succ n =>
          obtain ⟨_, front, back, nil_, i, _⟩ := g
          obtain ⟨b, more, bytes, _⟩ := instruction_first i
          rw [bytes] at nil_
          cases nil_
      subst none_
      simp only [List.getLast?_singleton, Option.some.injEq] at last
      rw [ite_eq_left (which.mpr last)]
      exact ⟨out, new, rfl, done ▸ left, by rw [← done]; simp⟩
    · rw [ite_eq_right done]
      have some_ : more ≠ [] := by
        rintro rfl
        cases n with
        | zero =>
          have : slice file (place + one.length) stop = [] := hb.trans g.2
          have long := slice_length (file := file) (first := place + one.length) within
          rw [this] at long
          simp at long
          omega
        | succ n =>
          obtain ⟨_, _, _, _, _, _, _, _, _, _, bad, _⟩ := g
          cases bad
      have last' : more.getLast? = some FvapiSpec.Code.last := by
        cases more with
        | nil => exact absurd rfl some_
        | cons one more => simpa [List.getLast?_cons_cons] using last
      obtain ⟨out', new', ho, left', same⟩ :=
        toEnd_whole fuel out (within := within) fits (by omega) n more (hb.symm ▸ g) last'
      exact ⟨out', new ++ new', ho, left.join left', by
        rw [pieces_join left'.2 left.2, same, List.flatten_cons]⟩

/-- The runs of locals are passed over. -/
theorem exact_locals : Exact file (do
    let n ← index
    pass (do let _ ← index; value) n) (any (FvapiSpec.Code.list do
      let _ ← FvapiSpec.Code.index
      FvapiSpec.Code.one FvapiSpec.Code.isValue)) id := by
  refine exact_passed (count := id) ?_
  refine (exact_bind (more := fun _ => any (FvapiSpec.Code.one FvapiSpec.Code.isValue)) exact_index
    fun _ => exact_value).congr ?_
  exact (any_bind _ _).symm

theorem mentions_sound {met : Array Mention} {stop : Nat} {within : stop ≤ file.size} {place : Nat}
    (ps : place ≤ stop) (h : mentions ⟨file, stop, within⟩ place = .ok met) :
    FvapiSpec.Code.code (pieces file place met.toList stop) (slice file place stop) := by
  simp only [mentions] at h
  split at h
  · cases h
  · rename_i next hl
    obtain ⟨pn, ns, value, f⟩ := exact_locals.sound ps hl
    obtain ⟨new, left, all, n, many_, last, same⟩ := toEnd_sound _ ns h
    have : met.toList = new := by simpa using left.1
    rw [this]
    refine ⟨value, _, _, all.flatten, (slice_append pn ns).symm, f, ⟨all, ⟨n, many_⟩, last, rfl⟩,
      ?_⟩
    rw [← same]
    exact pieces_join (all := []) left.2 pn

theorem mentions_whole {stop : Nat} {within : stop ≤ file.size} {place : Nat} {own : List Piece}
    (ps : place ≤ stop) (h : FvapiSpec.Code.code own (slice file place stop)) :
    ∃ met, mentions ⟨file, stop, within⟩ place = .ok met ∧
      pieces file place met.toList stop = own := by
  obtain ⟨value, front, back, more, split, f, ⟨all, ⟨n, many_⟩, last, rfl⟩, rfl⟩ := h
  obtain ⟨fits, ha, hb⟩ := slice_split ps within split
  obtain ⟨_, hl, _⟩ := exact_locals.whole (within := within) (b := ()) (Nat.le_add_right _ _) fits
    ⟨value, ha.symm ▸ f⟩
  obtain ⟨out, new, ho, left, same⟩ :=
    toEnd_whole (stop + 1) #[] (within := within) fits (by omega) n all (hb.symm ▸ many_) last
  refine ⟨out, ?_, ?_⟩
  · simp only [mentions, hl]
    exact ho
  · have : out.toList = new := by simpa using left.1
    rw [this, ← same]
    have := pieces_join (file := file) (all := []) left.2 (Nat.le_add_right place front.length)
    rw [List.nil_append] at this
    rw [this, pieces_none, ha]

end FvapiProof.Code
