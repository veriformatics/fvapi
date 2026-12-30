import Fvapi.Code.Instr
import FvapiProof.Code.Read
import FvapiSpec.Near

/-! Each step over a function's code finds exactly the things that the bytes name: the code between
two places, cut at the indices that the step noted, = the pieces that the form gives. -/
namespace FvapiProof.Code

open FvapiSpec.Code (Form Piece)
open FvapiSpec.Near (space thing)
open Fvapi.Code

variable {α β γ δ : Type} {file : ByteArray}

/-! ## Words of the two sides -/

theorem space_injective {a b : Space} (same : space a = space b) : a = b := by
  cases a <;> cases b <;> first | rfl | cases same

theorem thing_injective {a b : Thing} (same : thing a = thing b) : a = b := by
  cases a; cases b
  injection same with one two
  cases space_injective one
  cases two
  rfl

def behind : Behind → FvapiSpec.Code.Behind
  | .number most => .number most | .raw n => .raw n | .thing own => .thing (space own)
  | .block => .block | .heap => .heap | .memory => .memory | .labels => .labels
  | .types => .types | .catches => .catches

/-! ## Pieces between two places -/

/-- What stands in place of the bytes of a mention. -/
def noted (mention : Mention) : List Piece :=
  (match mention.align with | some align => [.byte align] | none => []) ++
    [.thing (thing mention.thing)]

/-- The code between two places with these mentions in it. -/
def pieces (file : ByteArray) : (first : Nat) → List Mention → (last : Nat) → List Piece
  | first, [], last => (slice file first last).map .byte
  | first, mention :: more, last =>
    (slice file first mention.first).map .byte ++ (noted mention ++
      pieces file mention.last more last)

/-- The mentions stand one behind the other between two places. -/
def Between : (first : Nat) → List Mention → (last : Nat) → Prop
  | first, [], last => first ≤ last
  | first, mention :: more, last =>
    first ≤ mention.first ∧ mention.first ≤ mention.last ∧ Between mention.last more last

theorem Between.le {last : Nat} : {first : Nat} → {all : List Mention} → Between first all last →
    first ≤ last
  | _, [], own => own
  | _, _ :: _, own => Nat.le_trans own.1 (Nat.le_trans own.2.1 own.2.2.le)

theorem Between.join {b c : Nat} {more : List Mention} (second : Between b more c) :
    {a : Nat} → {all : List Mention} → Between a all b → Between a (all ++ more) c
  | a, [], first => by
    cases more with
    | nil => exact Nat.le_trans first second
    | cons mention more => exact ⟨Nat.le_trans first second.1, second.2⟩
  | _, _ :: _, first => ⟨first.1, first.2.1, join second first.2.2⟩

theorem pieces_join {b c : Nat} {more : List Mention} (second : Between b more c) :
    {a : Nat} → {all : List Mention} → Between a all b →
      pieces file a (all ++ more) c = pieces file a all b ++ pieces file b more c
  | a, [], first => by
    cases more with
    | nil => simp only [List.nil_append, pieces, ← List.map_append, slice_append first second]
    | cons mention more =>
      simp only [List.nil_append, pieces, ← List.append_assoc, ← List.map_append,
        slice_append first second.1]
  | _, _ :: _, first => by
    simp only [List.cons_append, pieces, pieces_join second first.2.2, List.append_assoc]

theorem pieces_none {first last : Nat} : pieces file first [] last =
    (slice file first last).map .byte := rfl

/-! ## Steps -/

/-- What a step leaves: the mentions that there were + new ones, between the two places. -/
def Left (met out : Array Mention) (place next : Nat) (new : List Mention) : Prop :=
  out.toList = met.toList ++ new ∧ Between place new next

/-- The step finds exactly the pieces that the form gives, from every place up to every stop. -/
structure Steps (file : ByteArray) (step : Step) (form : Form (List Piece)) : Prop where
  sound : ∀ {met out : Array Mention} {stop : Nat} {within : stop ≤ file.size} {place next : Nat},
    place ≤ stop → step met ⟨file, stop, within⟩ place = .ok (out, next) →
      ∃ new, Left met out place next new ∧ next ≤ stop ∧
        form (pieces file place new next) (slice file place next)
  whole : ∀ (met : Array Mention) {stop : Nat} {within : stop ≤ file.size} {place next : Nat}
      {ps : List Piece}, place ≤ next → next ≤ stop → form ps (slice file place next) →
      ∃ out new, step met ⟨file, stop, within⟩ place = .ok (out, next) ∧
        Left met out place next new ∧ pieces file place new next = ps

theorem Left.none (met : Array Mention) {place next : Nat} (le : place ≤ next) :
    Left met met place next [] := ⟨by simp, le⟩

theorem Left.join {met mid out : Array Mention} {a b c : Nat} {new more : List Mention}
    (first : Left met mid a b new) (second : Left mid out b c more) :
    Left met out a c (new ++ more) :=
  ⟨by rw [second.1, first.1, List.append_assoc], second.2.join first.2⟩

theorem Steps.congr {step : Step} {form other : Form (List Piece)} (same : form = other)
    (own : Steps file step form) : Steps file step other := same ▸ own

/-- A step's code is the reader's. -/
theorem steps_of {step other : Step} (same : ∀ met, step met = other met) {form : Form (List Piece)}
    (own : Steps file step form) : Steps file other form := (funext same) ▸ own

theorem steps_none : Steps file (fun met => pure met) (pure []) where
  sound := by
    intro met out stop within place next ps h
    injection h with h
    injection h with ho hn
    subst ho hn
    exact ⟨[], .none _ (Nat.le_refl _), by assumption, by simp [pieces, slice_self], slice_self _⟩
  whole := by
    intro met stop within place next _ pn ns h
    obtain ⟨rfl, nil⟩ := h
    have long := slice_length (file := file) (first := place) (Nat.le_trans ns within)
    rw [nil] at long
    have : next = place := by simp at long; omega
    subst this
    exact ⟨met, [], rfl, .none _ (Nat.le_refl _), by simp [pieces, slice_self]⟩

/-- One step, then another. -/
theorem Steps.both {step more : Step} {form other : Form (List Piece)}
    (first : Steps file step form)
    (second : Steps file more other) :
    Steps file (fun met => step met >>= more) (FvapiSpec.Code.both form other) where
  sound := by
    intro met out stop within place next ps h
    simp only [bind_run] at h
    split at h
    · cases h
    · rename_i mid at_ hm
      obtain ⟨new, left, ms, f⟩ := first.sound ps hm
      obtain ⟨new', left', ns, g⟩ := second.sound ms h
      refine ⟨new ++ new', left.join left', ns, ?_⟩
      rw [pieces_join left'.2 left.2]
      exact ⟨_, _, _, (slice_append left.2.le left'.2.le).symm, f, _, _, [], by simp, g, rfl, rfl⟩
  whole := by
    intro met stop within place next ps pn ns h
    obtain ⟨front, one, rest, split, f, back, two, none_, rest_, g, rfl, rfl⟩ := h
    subst rest_
    rw [List.append_nil] at split
    obtain ⟨fits, ha, hb⟩ := slice_split pn (Nat.le_trans ns within) split
    rw [← ha] at f
    rw [← hb] at g
    obtain ⟨mid, new, hm, left, rfl⟩ :=
      first.whole met (within := within) (Nat.le_add_right _ _) (Nat.le_trans fits ns) f
    obtain ⟨out, new', ho, left', rfl⟩ := second.whole mid (within := within) fits ns g
    refine ⟨out, new ++ new', ?_, left.join left', pieces_join left'.2 left.2⟩
    simp only [bind_run, hm]
    exact ho

/-- Bytes that stay, then a step that may depend on what they spell. -/
theorem Exact.before {read : Read α} {form : Form β} {view : α → β} {step : α → Step}
    {rest : β → Form (List Piece)} (first : Exact file read form view)
    (second : ∀ a, Steps file (step a) (rest (view a))) :
    Steps file (fun met => read >>= fun a => step a met) (FvapiSpec.Code.before form rest) where
  sound := by
    intro met out stop within place next ps h
    simp only [bind_run] at h
    split at h
    · cases h
    · rename_i a mid ha
      obtain ⟨pm, ms, f⟩ := first.sound ps ha
      obtain ⟨new, left, ns, g⟩ := (second a).sound ms h
      have all : Between place ([] ++ new) next := left.2.join (all := []) pm
      refine ⟨new, ⟨left.1, all⟩, ns, view a, _, _, _, (slice_append pm left.2.le).symm, f, g, ?_⟩
      exact pieces_join (all := []) left.2 pm
  whole := by
    intro met stop within place next ps pn ns h
    obtain ⟨b, front, back, more, split, f, g, rfl⟩ := h
    obtain ⟨fits, ha, hb⟩ := slice_split pn (Nat.le_trans ns within) split
    rw [← ha] at f
    rw [← hb] at g
    obtain ⟨a, hr, rfl⟩ := first.whole (within := within) (Nat.le_add_right _ _)
      (Nat.le_trans fits ns) f
    obtain ⟨out, new, ho, left, rfl⟩ := (second a).whole met (within := within) fits ns g
    have all : Between place ([] ++ new) next := left.2.join (all := []) (Nat.le_add_right _ _)
    refine ⟨out, new, ?_, ⟨left.1, all⟩, ?_⟩
    · simp only [bind_run, hr]
      exact ho
    · have := pieces_join (file := file) (all := []) left.2 (Nat.le_add_right place front.length)
      rw [List.nil_append] at this
      rw [this, pieces_none, ha]

theorem before_any (form : Form α) (rest : Form (List Piece)) :
    FvapiSpec.Code.before (any form) (fun _ => rest) = FvapiSpec.Code.before form fun _ => rest :=
  form_ext fun _ _ =>
    ⟨fun ⟨_, front, back, more, h, ⟨value, f⟩, g⟩ => ⟨value, front, back, more, h, f, g⟩,
     fun ⟨value, front, back, more, h, f, g⟩ => ⟨(), front, back, more, h, ⟨value, f⟩, g⟩⟩

theorem steps_kept {read : Read Unit} {form : Form α} (own : Exact file read (any form) id) :
    Steps file (kept read) (FvapiSpec.Code.kept form) := by
  have := own.before (step := fun _ met => pure met) (rest := fun _ => pure []) fun _ => steps_none
  rw [before_any] at this
  exact this

theorem steps_names (own : Space) {read : Read Nat} {form : Form Nat}
    (index : Exact file read form id) :
    Steps file (names own read) (FvapiSpec.Code.names (space own) form) where
  sound := by
    intro met out stop within place next ps h
    simp only [names, here, bind_run, pure_run] at h
    split at h
    · cases h
    · rename_i n mid hn
      injection h with h
      injection h with ho hm
      subst ho hm
      obtain ⟨pm, ms, f⟩ := index.sound ps hn
      refine ⟨[⟨place, mid, none, ⟨own, n⟩⟩], ⟨by simp, Nat.le_refl _, pm, Nat.le_refl _⟩, ms, ?_⟩
      exact ⟨n, _, [], by simp, f, by simp [pieces, slice_self, noted, thing], rfl⟩
  whole := by
    intro met stop within place next ps pn ns h
    obtain ⟨n, front, back, split, f, rfl, rfl⟩ := h
    rw [List.append_nil] at split
    rw [← split] at f
    obtain ⟨n', hn, rfl⟩ := index.whole (within := within) pn ns f
    refine ⟨met.push ⟨place, next, none, ⟨own, n'⟩⟩, [⟨place, next, none, ⟨own, n'⟩⟩], ?_,
      ⟨by simp, Nat.le_refl _, pn, Nat.le_refl _⟩, by simp [pieces, slice_self, noted, thing]⟩
    simp only [names, here, bind_run, pure_run, hn]

theorem steps_ite {c d : Prop} [Decidable c] [Decidable d] {step other : Step}
    {form form' : Form (List Piece)} (same : c ↔ d) (yes : Steps file step form)
    (no : Steps file other form') :
    Steps file (fun met => if c then step met else other met) (if d then form else form') := by
  by_cases h : c
  · simpa only [ite_eq_left h, ite_eq_left (same.mp h)] using yes
  · simpa only [ite_eq_right h, ite_eq_right fun hd => h (same.mpr hd)] using no

/-! ## Operands -/

theorem isReference_same (code : UInt8) : isReference code = FvapiSpec.Code.isReference code := rfl

theorem isValue_same (code : UInt8) : isValue code = FvapiSpec.Code.isValue code := rfl

theorem exact_value : Exact file value (any (FvapiSpec.Code.one FvapiSpec.Code.isValue)) id := by
  have own : Exact file value (FvapiSpec.Code.one FvapiSpec.Code.isValue >>= fun _ => pure ()) id :=
    exact_bind (exact_one isValue_same _) fun _ => exact_pure id ()
  refine own.congr (form_ext fun _ bytes => ⟨?_, ?_⟩)
  · rintro ⟨b, front, back, rfl, h, _, rfl⟩
    exact ⟨b, by simpa using h⟩
  · rintro ⟨b, h⟩
    exact ⟨b, bytes, [], by simp, h, rfl, rfl⟩

/-- A list whose count is read, whose items are passed over. -/
theorem exact_passed {read : Read Unit} {form : Form β} (own : Exact file read (any form) id)
    (count : Nat → Nat) : Exact file (do let n ← index; pass read (count n))
      (any (do let n ← FvapiSpec.Code.index; FvapiSpec.Code.times (count n) form)) id := by
  refine (exact_bind (more := fun n => any (FvapiSpec.Code.times (count n) form)) exact_index
    fun n => exact_pass own (count n)).congr ?_
  exact (any_bind _ _).symm

theorem first_byte {place next : Nat} (inside : next ≤ file.size) {b : UInt8} {more : List UInt8}
    (own : slice file place next = b :: more) : ∃ here : place < file.size, file[place] = b := by
  have long := slice_length (file := file) (first := place) inside
  rw [own] at long
  have lt : place < next := by simp at long; omega
  refine ⟨Nat.lt_of_lt_of_le lt inside, ?_⟩
  have split := slice_append (file := file) (Nat.le_succ place) lt
  rw [own, slice_one (Nat.lt_of_lt_of_le lt inside)] at split
  injection split

theorem index_first {n : Nat} : {most : Nat} → {bytes : List UInt8} →
    FvapiSpec.Code.positive most n bytes → ∃ b more, bytes = b :: more ∧ (b < 64 ∨ ¬ b < 128)
  | 0, _, h => h.elim
  | most + 1, _, h => by
    obtain ⟨low, front, back, rfl, rfl, h⟩ := h
    refine ⟨low, back, rfl, ?_⟩
    by_cases small : low < 64
    · exact .inl small
    · rw [ite_eq_right small] at h
      by_cases mid : low < 128
      · rw [ite_eq_left mid] at h
        exact h.elim
      · exact .inr mid

theorem typeIndex_first {n : Nat} {bytes : List UInt8} (h : FvapiSpec.Code.typeIndex n bytes) :
    ∃ b more, bytes = b :: more ∧ (b < 64 ∨ ¬ b < 128) := by
  obtain ⟨n, front, back, rfl, h, rest⟩ := h
  obtain ⟨b, more, rfl, which⟩ := index_first h
  exact ⟨b, more ++ back, rfl, which⟩

/-- No byte that names a type by itself begins the index of one. -/
theorem steps_typed {short : UInt8 → Bool} (apart : ∀ b, short b → 0x40 ≤ b ∧ b < 0x80) :
    Steps file (typed short) (FvapiSpec.Code.typed short) where
  sound := by
    intro met out stop within place next ps h
    simp only [typed] at h
    split at h
    · rename_i inside
      split at h
      · rename_i good
        injection h with h
        injection h with ho hn
        subst ho hn
        refine ⟨[], .none _ (Nat.le_succ _), inside, .inl ?_⟩
        have own := slice_one (Nat.lt_of_lt_of_le inside within)
        exact ⟨_, _, [], [], (List.append_nil _).symm, ⟨own, good⟩, ⟨rfl, rfl⟩, by simp [pieces]⟩
      · split at h
        · cases h
        · obtain ⟨new, left, ns, f⟩ := (steps_names .type exact_typeIndex).sound ps h
          exact ⟨new, left, ns, .inr f⟩
    · cases h
  whole := by
    intro met stop within place next ps pn ns h
    rcases h with h | h
    · obtain ⟨b, front, back, more, split, ⟨rfl, good⟩, ⟨rfl, rfl⟩, rfl⟩ := h
      rw [List.append_nil] at split
      have long := slice_length (file := file) (first := place) (Nat.le_trans ns within)
      rw [split] at long
      have : next = place + 1 := by simp at long; omega
      subst this
      obtain ⟨_, here⟩ := first_byte (Nat.le_trans ns within) split
      refine ⟨met, [], ?_, .none _ pn, by simp [pieces, split]⟩
      simp only [typed]
      rw [dite_eq_left (show place < stop from ns)]
      simp only [here, good, ite_true]
    · have first := h
      obtain ⟨n, front, back, split, f, _, rfl⟩ := first
      obtain ⟨b, more, rfl, which⟩ := typeIndex_first f
      obtain ⟨out, new, ho, left, same⟩ := (steps_names .type exact_typeIndex).whole met
        (within := within) pn ns h
      refine ⟨out, new, ?_, left, same⟩
      have inside : place < stop := by
        have long := slice_length (file := file) (first := place) (Nat.le_trans ns within)
        rw [split] at long
        simp at long
        omega
      obtain ⟨_, here⟩ := first_byte (Nat.le_trans ns within) split
      simp only [typed]
      rw [dite_eq_left inside]
      simp only [here]
      have no : ¬ (0x40 ≤ b ∧ b < 0x80) := by
        rintro ⟨low, high⟩
        rcases which with small | large
        · exact absurd low (UInt8.not_le.mpr small)
        · exact large high
      rw [ite_eq_right fun good => no (apart b good), ite_eq_right (by simpa using no)]
      exact ho

theorem steps_again {step : Step} {form : Form (List Piece)} (own : Steps file step form) :
    (n : Nat) →
    Steps file (again step n)
      (FvapiSpec.Code.times n form >>= fun all => pure all.flatten)
  | 0 => steps_none.congr (by simp only [FvapiSpec.Code.times, pure_then, List.flatten_nil])
  | n + 1 => by
    refine (own.both (steps_again own n)).congr ?_
    simp only [FvapiSpec.Code.both, FvapiSpec.Code.times, then_then, pure_then, List.flatten_cons]

theorem steps_clause : Steps file clause FvapiSpec.Code.clause := by
  refine (exact_one (which := (· < 4)) (fun _ => rfl) .unsupported).before
    (step := fun kind met => (if kind < 2 then names .tag index met else pure met) >>=
      kept (passNumber 5)) fun kind => ?_
  exact Steps.both (step := fun met => if kind < 2 then names .tag index met else pure met)
    (steps_ite Iff.rfl (steps_names .tag exact_index) steps_none) (steps_kept (exact_passNumber 5))

/-- The flags with the memory that they lead to. -/
theorem exact_flags : Exact file (do
    let flags ← number 5
    let memory ← (if flags < 16 then pure 0 else if 64 ≤ flags ∧ flags < 80 then index else
      refuse .unsupported)
    return (flags, memory) : Read (Nat × Nat)) (do
    let flags ← FvapiSpec.Code.number 5
    let memory ← (if flags < 16 then pure 0 else
      if 64 ≤ flags ∧ flags < 80 then FvapiSpec.Code.index else FvapiSpec.Code.never)
    return (flags, memory)) id :=
  exact_bind (exact_number 5) fun flags =>
    exact_bind (view := id) (exact_ite Iff.rfl (exact_pure id 0)
      (exact_ite Iff.rfl exact_index (exact_refuse _))) fun memory => exact_pure id (flags, memory)

theorem memory_says : FvapiSpec.Code.memoryArgument = ((do
    let flags ← FvapiSpec.Code.number 5
    let memory ← (if flags < 16 then pure 0 else
      if 64 ≤ flags ∧ flags < 80 then FvapiSpec.Code.index else FvapiSpec.Code.never)
    return (flags, memory) : Form (Nat × Nat)) >>= fun (flags, memory) =>
      FvapiSpec.Code.kept (FvapiSpec.Code.number 10) >>= fun offset =>
        pure (.byte (flags % 64).toUInt8 :: .thing ⟨.memory, memory⟩ :: offset)) := by
  simp only [FvapiSpec.Code.memoryArgument, then_then, pure_then]

theorem memory_runs (met : Array Mention) (part : Part) (place : Nat) :
    memoryArgument met part place = match (do
        let flags ← number 5
        let memory ← (if flags < 16 then pure 0 else if 64 ≤ flags ∧ flags < 80 then index else
          refuse .unsupported)
        return (flags, memory) : Read (Nat × Nat)) part place with
      | .error cause => .error cause
      | .ok ((flags, memory), last) => match passNumber 10 part last with
        | .error cause => .error cause
        | .ok ((), next) =>
          .ok (met.push ⟨place, last, some (flags % 64).toUInt8, ⟨.memory, memory⟩⟩, next) := by
  simp only [memoryArgument, here, bind_run, pure_run]
  cases number 5 part place with
  | error => rfl
  | ok pair =>
    obtain ⟨flags, next⟩ := pair
    simp only []
    cases (if flags < 16 then pure 0 else if 64 ≤ flags ∧ flags < 80 then index else
      refuse .unsupported : Read Nat)
      part next with
    | error => rfl
    | ok pair =>
      obtain ⟨memory, last⟩ := pair
      simp only []
      cases passNumber 10 part last with
      | error => rfl
      | ok => rfl

theorem steps_memory : Steps file memoryArgument FvapiSpec.Code.memoryArgument where
  sound := by
    intro met out stop within place next ps h
    rw [memory_runs] at h
    split at h
    · cases h
    · rename_i flags memory last hf
      obtain ⟨pl, ls, f⟩ := exact_flags.sound ps hf
      split at h
      · cases h
      · rename_i next' hn
        injection h with h
        injection h with ho he
        subst ho he
        obtain ⟨ln, ns, n, g⟩ := (exact_passNumber 10).sound ls hn
        refine ⟨[⟨place, last, some (flags % 64).toUInt8, ⟨.memory, memory⟩⟩],
          ⟨by simp, Nat.le_refl _, pl, ln⟩, ns, ?_⟩
        rw [memory_says]
        refine ⟨(flags, memory), _, _, (slice_append pl ln).symm, f, _, _, [], (by simp),
          ⟨n, _, [], _, (List.append_nil _).symm, g, ⟨rfl, rfl⟩, rfl⟩, ?_, rfl⟩
        simp [pieces, slice_self, noted, thing, space]
  whole := by
    intro met stop within place next ps pn ns h
    rw [memory_says] at h
    obtain ⟨⟨flags, memory⟩, front, back, split, f, offset, own, none_, rfl, k, rfl, rfl⟩ := h
    obtain ⟨n, one, two, _, rfl, g, ⟨rfl, rfl⟩, rfl⟩ := k
    simp only [List.append_nil] at split
    obtain ⟨fits, ha, hb⟩ := slice_split pn (Nat.le_trans ns within) split
    rw [← ha] at f
    obtain ⟨⟨flags', memory'⟩, hf, same⟩ :=
      exact_flags.whole (within := within) (Nat.le_add_right _ _) (Nat.le_trans fits ns) f
    cases same
    obtain ⟨_, hn, _⟩ := (exact_passNumber 10).whole (within := within) (b := ()) fits ns
      ⟨n, hb.symm ▸ g⟩
    refine ⟨met.push ⟨place, place + front.length, some (flags % 64).toUInt8, ⟨.memory, memory⟩⟩,
      [⟨place, place + front.length, some (flags % 64).toUInt8, ⟨.memory, memory⟩⟩], ?_,
      ⟨by simp, Nat.le_refl _, Nat.le_add_right _ _, fits⟩, ?_⟩
    · rw [memory_runs, hf]
      simp only [hn]
    · simp [pieces, slice_self, noted, thing, space, hb]

theorem reference_apart {b : UInt8} (own : isReference b) : 0x40 ≤ b ∧ b < 0x80 := by
  simp only [isReference, Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le] at own
  simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt]
  have : (0x69 : UInt8).toNat = 105 ∧ (0x74 : UInt8).toNat = 116 ∧ (0x40 : UInt8).toNat = 64 ∧
    (0x80 : UInt8).toNat = 128 := by decide
  omega

theorem value_apart {b : UInt8} (own : isValue b) : 0x40 ≤ b ∧ b < 0x80 := by
  simp only [isValue, Bool.or_eq_true] at own
  rcases own with own | own
  · exact reference_apart own
  · simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le] at own
    simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt]
    have : (0x7B : UInt8).toNat = 123 ∧ (0x7F : UInt8).toNat = 127 ∧ (0x40 : UInt8).toNat = 64 ∧
      (0x80 : UInt8).toNat = 128 := by decide
    omega

theorem steps_behind : (own : Behind) → Steps file own.step (behind own).form
  | .number most => steps_kept (exact_passNumber most)
  | .raw n => by
    have full : Full file (fun _ _ => .ok ()) (any FvapiSpec.Code.all) id :=
      ⟨fun _ _ => ⟨_, rfl⟩, fun _ _ => ⟨(), rfl, rfl⟩⟩
    refine steps_kept ((full.sized n).congr (form_ext fun _ bytes => ⟨?_, ?_⟩))
    · rintro ⟨long, value, h⟩
      exact ⟨value, long, h⟩
    · rintro ⟨value, long, h⟩
      exact ⟨long, value, h⟩
  | .thing own => steps_names own exact_index
  | .block => steps_typed (short := fun code => code == 0x40 || isValue code) fun b own => by
    rcases Bool.or_eq_true_iff.mp own with own | own
    · rw [eq_of_beq own]
      decide
    · exact value_apart own
  | .heap => steps_typed fun _ own => reference_apart own
  | .memory => steps_memory
  | .labels => steps_kept (exact_passed (exact_passNumber 5) (· + 1))
  | .types => steps_kept (exact_passed exact_value id)
  | .catches => exact_index.before (step := fun n met => again clause n met)
      fun n => steps_again steps_clause n

theorem steps_each : (all : List Behind) → Steps file (each all)
    (((all.map behind).map FvapiSpec.Code.Behind.form).foldr FvapiSpec.Code.both (pure []))
  | [] => steps_none
  | first :: more => (steps_behind first).both (steps_each more)

/-! ## The table -/

theorem instructions_same : instructions.map (fun (group, first, last, own) =>
    (group, first, last, own.map behind)) = FvapiSpec.Code.instructions := by decide

theorem follows_same (group : UInt8) (code : Nat) :
    (follows group code).map (·.map behind) = FvapiSpec.Code.follows group code := by
  simp only [FvapiSpec.Code.follows, ← instructions_same, List.find?_map, follows, Option.map_map]
  rfl

theorem single_same (b : UInt8) : (single[b.toNat]?).join = follows 0 b.toNat := by
  have small : b.toNat < 256 := b.toNat_lt
  simp [single, small]

theorem steps_operands {group : UInt8} {code : Nat} {own : List Behind}
    (known : follows group code = some own) :
      Steps file (each own) (FvapiSpec.Code.operands group code) := by
  have same := follows_same group code
  rw [known] at same
  simp only [FvapiSpec.Code.operands, ← same]
  exact steps_each own

theorem operands_none {group : UInt8} {code : Nat} (none_ : follows group code = none) :
    FvapiSpec.Code.operands group code = FvapiSpec.Code.never := by
  have same := follows_same group code
  rw [none_] at same
  simp only [FvapiSpec.Code.operands, ← same]
  rfl

end FvapiProof.Code
