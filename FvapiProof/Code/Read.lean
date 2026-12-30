import Fvapi.Code.Read
import FvapiSpec.Code

/-! The reader of `Fvapi/Code/Read.lean` reads exactly what the forms of `FvapiSpec/Code.lean` say:
each value with its bytes, each step proved once, whole readers by composition. -/
namespace FvapiProof.Code

open FvapiSpec.Code (Form)
open Fvapi.Code

variable {α β γ δ : Type} {file : ByteArray}

/-! ## Pieces of a file -/

/-- The file's bytes from a place up to another one. -/
def slice (file : ByteArray) (first last : Nat) : List UInt8 :=
  (file.data.toList.drop first).take (last - first)

theorem size_is (file : ByteArray) : file.data.toList.length = file.size := by
  cases file
  exact Array.length_toList

theorem slice_length {first last : Nat} (inside : last ≤ file.size) :
    (slice file first last).length = last - first := by
  have : file.data.toList.length = file.size := size_is file
  simp only [slice, List.length_take, List.length_drop, this]
  omega

theorem slice_self (place : Nat) : slice file place place = [] := by simp [slice]

theorem slice_append {a b c : Nat} (ab : a ≤ b) (bc : b ≤ c) :
    slice file a b ++ slice file b c = slice file a c := by
  have split : c - a = (b - a) + (c - b) := by omega
  simp only [slice]
  rw [split, List.take_add, List.drop_drop, Nat.add_sub_cancel' ab]

theorem slice_one {place : Nat} (inside : place < file.size) :
    slice file place (place + 1) = [file[place]] := by
  have long : place < file.data.toList.length := (size_is file).symm ▸ inside
  simp only [slice, Nat.add_sub_cancel_left]
  rw [List.drop_eq_getElem_cons long]
  cases file
  rfl

/-- Bytes that make up a slice make up its two parts. -/
theorem slice_split {a c : Nat} {front back : List UInt8} (ac : a ≤ c) (inside : c ≤ file.size)
    (whole : slice file a c = front ++ back) :
    a + front.length ≤ c ∧ slice file a (a + front.length) = front ∧
      slice file (a + front.length) c = back := by
  have long := slice_length (first := a) inside
  rw [whole, List.length_append] at long
  have fits : a + front.length ≤ c := by omega
  have parts := slice_append (file := file) (Nat.le_add_right a front.length) fits
  rw [whole] at parts
  have first := slice_length (file := file) (first := a) (Nat.le_trans fits inside)
  rw [Nat.add_sub_cancel_left] at first
  have both := List.append_inj parts first
  exact ⟨fits, both.1, both.2⟩

/-! ## Forms compose -/

theorem form_ext {form other : Form α} (same : ∀ value bytes, form value bytes ↔
    other value bytes) :
    form = other := funext fun value => funext fun bytes => propext (same value bytes)

theorem pure_says {known value : α} {bytes : List UInt8} :
    (pure known : Form α) value bytes ↔ value = known ∧ bytes = [] := Iff.rfl

theorem bind_says {first : Form α} {rest : α → Form β} {value : β} {bytes : List UInt8} :
    (first >>= rest) value bytes ↔
      ∃ a front back, bytes = front ++ back ∧ first a front ∧ rest a value back := Iff.rfl

theorem pure_then (known : α) (rest : α → Form β) : (pure known : Form α) >>= rest = rest known :=
    by
  refine form_ext fun value bytes => ⟨?_, fun h => ⟨known, [], bytes, rfl, ⟨rfl, rfl⟩, h⟩⟩
  rintro ⟨a, front, back, rfl, ⟨rfl, rfl⟩, h⟩
  exact h

theorem then_pure (first : Form α) : (first >>= fun a => pure a) = first := by
  refine form_ext fun value bytes => ⟨?_, fun h => ⟨value, bytes, [], by simp, h, rfl, rfl⟩⟩
  rintro ⟨a, front, back, rfl, h, rfl, rfl⟩
  simpa using h

theorem then_then (first : Form α) (rest : α → Form β) (more : β → Form γ) :
    (first >>= rest) >>= more = first >>= fun a => rest a >>= more := by
  refine form_ext fun value bytes => ⟨?_, ?_⟩
  · rintro ⟨b, front, back, rfl, ⟨a, one, two, rfl, ha, hb⟩, h⟩
    exact ⟨a, one, two ++ back, by simp, ha, b, two, back, rfl, hb, h⟩
  · rintro ⟨a, one, back, rfl, ha, b, two, three, rfl, hb, h⟩
    exact ⟨b, one ++ two, three, by simp, ⟨a, one, two, rfl, ha, hb⟩, h⟩

theorem map_is (f : α → β) (form : Form α) : f <$> form = form >>= fun a => pure (f a) := rfl

/-- The bytes of a form, whatever they spell. -/
def any (form : Form α) : Form Unit := fun _ bytes => ∃ value, form value bytes

theorem any_pure (known : α) : any (pure known : Form α) = pure () :=
  form_ext fun _ _ => ⟨fun ⟨_, h⟩ => ⟨rfl, h.2⟩, fun h => ⟨known, rfl, h.2⟩⟩

theorem any_bind (first : Form α) (rest : α → Form β) :
    any (first >>= rest) = first >>= fun a => any (rest a) :=
  form_ext fun _ _ =>
    ⟨fun ⟨value, a, front, back, h, ha, hb⟩ => ⟨a, front, back, h, ha, value, hb⟩,
     fun ⟨a, front, back, h, ha, value, hb⟩ => ⟨value, a, front, back, h, ha, hb⟩⟩

theorem any_never : any (FvapiSpec.Code.never : Form α) = FvapiSpec.Code.never :=
  form_ext fun _ _ => ⟨fun ⟨_, h⟩ => h, fun h => h.elim⟩

theorem any_ite (c : Prop) [Decidable c] (form other : Form α) :
    any (if c then form else other) = if c then any form else any other := by split <;> rfl

theorem bind_unit (first : Form Unit) (rest : Form β) :
    (first >>= fun _ => rest) = (first >>= fun () => rest) := rfl

/-! ## Readers -/

/-- The reader reads exactly what the form says, from every place of the file up to every stop: what
it reads is spelled by the bytes that it passes; what the bytes up to a place spell, it reads.
`view` = a value as the form has it. -/
structure Exact (file : ByteArray) (read : Read α) (form : Form β) (view : α → β) : Prop where
  sound : ∀ {stop : Nat} {within : stop ≤ file.size} {place next : Nat} {a : α}, place ≤ stop →
    read ⟨file, stop, within⟩ place = .ok (a, next) →
      place ≤ next ∧ next ≤ stop ∧ form (view a) (slice file place next)
  whole : ∀ {stop : Nat} {within : stop ≤ file.size} {place next : Nat} {b : β}, place ≤ next →
    next ≤ stop → form b (slice file place next) →
      ∃ a, read ⟨file, stop, within⟩ place = .ok (a, next) ∧ view a = b

/-- The same for a reader that takes all there is. -/
structure Full (file : ByteArray) (take : Take α) (form : Form β) (view : α → β) : Prop where
  sound : ∀ {stop : Nat} {within : stop ≤ file.size} {place : Nat} {a : α}, place ≤ stop →
    take ⟨file, stop, within⟩ place = .ok a → form (view a) (slice file place stop)
  whole : ∀ {stop : Nat} {within : stop ≤ file.size} {place : Nat} {b : β}, place ≤ stop →
    form b (slice file place stop) → ∃ a, take ⟨file, stop, within⟩ place = .ok a ∧ view a = b

theorem bind_run (first : Read α) (rest : α → Read β) (part : Part) (place : Nat) :
    (first >>= rest) part place = match first part place with
      | .error cause => .error cause
      | .ok (value, next) => rest value part next := rfl

theorem pure_run (value : α) (part : Part) (place : Nat) :
    (pure value : Read α) part place = .ok (value, place) := rfl

theorem exact_pure (view : α → β) (a : α) : Exact file (pure a) (pure (view a)) view where
  sound := by
    intro stop within place next b _ h
    injection h with h
    injection h with hb hn
    subst hb hn
    exact ⟨Nat.le_refl _, by assumption, rfl, slice_self _⟩
  whole := by
    intro stop within place next b pn ns h
    have long := slice_length (file := file) (first := place) (Nat.le_trans ns within)
    rw [h.2] at long
    have : next = place := by simp at long; omega
    subst this
    exact ⟨a, rfl, h.1.symm⟩

theorem exact_bind {read : Read α} {rest : α → Read γ} {form : Form β} {more : β → Form δ}
    {view : α → β} {view' : γ → δ} (first : Exact file read form view)
    (second : ∀ a, Exact file (rest a) (more (view a)) view') :
    Exact file (read >>= rest) (form >>= more) view' where
  sound := by
    intro stop within place next c ps h
    change (match read ⟨file, stop, within⟩ place with
      | Except.error cause => Except.error cause
      | Except.ok (value, next) => rest value ⟨file, stop, within⟩ next) = Except.ok (c, next) at h
    split at h
    · cases h
    · rename_i a mid ha
      obtain ⟨pm, ms, fa⟩ := first.sound ps ha
      obtain ⟨mn, ns, fc⟩ := (second a).sound ms h
      exact ⟨Nat.le_trans pm mn, ns, view a, _, _, (slice_append pm mn).symm, fa, fc⟩
  whole := by
    intro stop within place next c pn ns h
    obtain ⟨b, front, back, split, hb, hc⟩ := h
    obtain ⟨fits, one, two⟩ := slice_split pn (Nat.le_trans ns within) split
    rw [← one] at hb
    rw [← two] at hc
    obtain ⟨a, ha, rfl⟩ := first.whole (within := within) (Nat.le_add_right _ _)
      (Nat.le_trans fits ns) hb
    obtain ⟨c', hc', same⟩ := (second a).whole (within := within) fits ns hc
    refine ⟨c', ?_, same⟩
    change (match read ⟨file, stop, within⟩ place with
      | Except.error cause => Except.error cause
      | Except.ok (value, next) => rest value ⟨file, stop, within⟩ next) = _
    rw [ha]
    exact hc'

theorem exact_refuse {view : α → β} (cause : Nat → Cause) :
    Exact file (refuse cause) FvapiSpec.Code.never view where
  sound := by intro _ _ _ _ _ _ h; cases h
  whole := by intro _ _ _ _ _ _ _ h; exact h.elim

theorem exact_ite {c d : Prop} [Decidable c] [Decidable d] {read other : Read α}
    {form form' : Form β}
    {view : α → β} (same : c ↔ d) (yes : Exact file read form view)
      (no : Exact file other form' view) :
    Exact file (if c then read else other) (if d then form else form') view := by
  by_cases h : c
  · rw [ite_eq_left h, ite_eq_left (same.mp h)]; exact yes
  · rw [ite_eq_right h, ite_eq_right fun hd => h (same.mpr hd)]; exact no

theorem Exact.congr {read : Read α} {form other : Form β} {view : α → β} (same : form = other)
    (own : Exact file read form view) : Exact file read other view := same ▸ own

/-- A value is viewed twice: first by the reader's own view, then by a map of the form. -/
theorem Exact.view {read : Read α} {form : Form β} {view : α → β} (own : Exact file read form view)
    (f : β → γ) : Exact file read (form >>= fun b => pure (f b)) (f ∘ view) where
  sound := by
    intro stop within place next a ps h
    obtain ⟨pn, ns, fa⟩ := own.sound ps h
    exact ⟨pn, ns, view a, _, [], by simp, fa, rfl, rfl⟩
  whole := by
    intro stop within place next c pn ns h
    obtain ⟨b, front, back, split, hb, rfl, rfl⟩ := h
    rw [List.append_nil] at split
    rw [← split] at hb
    obtain ⟨a, ha, rfl⟩ := own.whole (within := within) pn ns hb
    exact ⟨a, ha, rfl⟩

theorem exact_one {which other : UInt8 → Bool} (same : ∀ b, which b = other b)
    (cause : Nat → Cause) :
    Exact file (one which cause) (FvapiSpec.Code.one other) id where
  sound := by
    intro stop within place next a ps h
    simp only [one] at h
    split at h
    · rename_i inside
      split at h
      · rename_i good
        injection h with h
        injection h with ha hn
        subst ha hn
        refine ⟨Nat.le_succ _, inside, slice_one (Nat.lt_of_lt_of_le inside within), ?_⟩
        exact (same _).symm.trans good
      · cases h
    · cases h
  whole := by
    intro stop within place next b pn ns h
    obtain ⟨bytes, good⟩ := h
    have long := slice_length (file := file) (first := place) (Nat.le_trans ns within)
    rw [bytes] at long
    have : next = place + 1 := by simp at long; omega
    subst this
    have inside : place < stop := ns
    rw [slice_one (Nat.lt_of_lt_of_le inside within)] at bytes
    injection bytes with bytes
    refine ⟨b, ?_, rfl⟩
    simp only [one, inside, dite_eq_left, bytes]
    rw [ite_eq_left ((same b).trans good)]

theorem exact_byte : Exact file byte FvapiSpec.Code.byte id := by
  have own := exact_one (file := file) (which := fun _ => true) (other := fun _ => true)
    (fun _ => rfl) .malformed
  have same : FvapiSpec.Code.one (fun _ => true) = FvapiSpec.Code.byte :=
    form_ext fun _ _ => ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩
  exact own.congr same

theorem exact_number : (most : Nat) → Exact file (number most) (FvapiSpec.Code.number most) id
  | 0 => exact_refuse _
  | most + 1 => exact_bind exact_byte fun low =>
      exact_ite Iff.rfl (exact_pure id low.toNat)
        (exact_bind (exact_number most) fun high => exact_pure id (low.toNat - 128 + 128 * high))

theorem exact_passNumber : (most : Nat) →
    Exact file (passNumber most) (any (FvapiSpec.Code.number most)) id
  | 0 => (exact_refuse _).congr any_never.symm
  | most + 1 => by
    have own : Exact file (passNumber (most + 1)) (FvapiSpec.Code.byte >>= fun low =>
        if low < 128 then pure () else any (FvapiSpec.Code.number most)) id :=
      exact_bind exact_byte fun low =>
        exact_ite Iff.rfl (exact_pure id ()) (exact_passNumber most)
    refine own.congr ?_
    simp only [FvapiSpec.Code.number, any_bind, any_ite, any_pure]
    congr 1
    funext low
    split
    · rfl
    · refine form_ext fun u bytes => ⟨?_, ?_⟩
      · rintro ⟨n, h⟩
        exact ⟨n, bytes, [], by simp, h, rfl, rfl⟩
      · rintro ⟨n, front, back, rfl, h, _, rfl⟩
        exact ⟨n, by simpa using h⟩

theorem exact_index : Exact file index FvapiSpec.Code.index id :=
  exact_bind (exact_number 5) fun n =>
    exact_ite Nat.lt_succ_iff.symm (exact_pure id n) (exact_refuse _)

theorem exact_positive : (most : Nat) → Exact file (positive most) (FvapiSpec.Code.positive most) id
  | 0 => exact_refuse _
  | most + 1 => exact_bind exact_byte fun low =>
      exact_ite Iff.rfl (exact_pure id low.toNat) (exact_ite Iff.rfl (exact_refuse _)
        (exact_bind (exact_positive most) fun high => exact_pure id (low.toNat - 128 + 128 * high)))

theorem exact_typeIndex : Exact file typeIndex FvapiSpec.Code.typeIndex id :=
  exact_bind (exact_positive 5) fun n =>
    exact_ite Nat.lt_succ_iff.symm (exact_pure id n) (exact_refuse _)

/-! ## Lists -/

theorem exact_times {read : Read α} {form : Form β} {view : α → β}
    (own : Exact file read form view) :
    (n : Nat) → (all : Array α) → Exact file (times read n all)
      (FvapiSpec.Code.times n form >>= fun more => pure (all.toList.map view ++ more))
      (·.toList.map view)
  | 0, all => by
    refine (exact_pure (fun all : Array α => all.toList.map view) all).congr ?_
    simp only [FvapiSpec.Code.times, pure_then, List.append_nil]
  | n + 1, all => by
    have step : Exact file (times read (n + 1) all) (form >>= fun b =>
        FvapiSpec.Code.times n form >>= fun more => pure (all.toList.map view ++ b :: more))
        (·.toList.map view) := exact_bind own fun a => by
      refine (exact_times own n (all.push a)).congr ?_
      simp only [Array.toList_push, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
        List.singleton_append]
    refine step.congr ?_
    simp only [FvapiSpec.Code.times, then_then, pure_then]

theorem exact_list {read : Read α} {form : Form β} {view : α → β}
    (own : Exact file read form view) :
    Exact file (list read) (FvapiSpec.Code.list form) (·.toList.map view) := by
  refine exact_bind exact_index fun n => ?_
  refine (exact_times own n #[]).congr ?_
  simp only [List.map_nil, List.nil_append, id_eq]
  exact then_pure _

theorem exact_pass {read : Read Unit} {form : Form β} (own : Exact file read (any form) id) :
    (n : Nat) → Exact file (pass read n) (any (FvapiSpec.Code.times n form)) id
  | 0 => (exact_pure id ()).congr (any_pure _).symm
  | n + 1 => by
    have step : Exact file (pass read (n + 1))
        (any form >>= fun _ => any (FvapiSpec.Code.times n form)) id :=
      exact_bind own fun _ => exact_pass own n
    refine step.congr (form_ext fun u bytes => ⟨?_, ?_⟩)
    · rintro ⟨_, front, back, rfl, ⟨b, hb⟩, more, h⟩
      exact ⟨b :: more, b, front, back, rfl, hb, more, back, [], by simp, h, rfl, rfl⟩
    · rintro ⟨_, b, front, back, rfl, hb, more, one, two, rfl, h, _, rfl⟩
      exact ⟨(), front, _, rfl, ⟨b, hb⟩, more, by simpa using h⟩

/-! ## Whole parts -/

theorem Exact.full {read : Read α} {form : Form β} {view : α → β}
    (own : Exact file read form view) :
    Full file read.whole form view where
  sound := by
    intro stop within place a ps h
    simp only [Read.whole] at h
    split at h
    · cases h
    · rename_i value next hv
      split at h
      · rename_i last
        injection h with h
        subst h last
        exact (own.sound ps hv).2.2
      · cases h
  whole := by
    intro stop within place b ps h
    obtain ⟨a, ha, same⟩ := own.whole (within := within) ps (Nat.le_refl _) h
    exact ⟨a, by simp [Read.whole, ha], same⟩

theorem Full.sized {take : Take α} {form : Form β} {view : α → β} (own : Full file take form view)
    (n : Nat) : Exact file (sized n take) (FvapiSpec.Code.sized n form) view where
  sound := by
    intro stop within place next a ps h
    simp only [Fvapi.Code.sized] at h
    split at h
    · rename_i inside
      split at h
      · cases h
      · rename_i value hv
        injection h with h
        injection h with ha hn
        subst ha hn
        refine ⟨Nat.le_add_right _ _, inside, ?_, own.sound (Nat.le_add_right _ _) hv⟩
        rw [slice_length (Nat.le_trans inside within), Nat.add_sub_cancel_left]
    · cases h
  whole := by
    intro stop within place next b pn ns h
    obtain ⟨long, h⟩ := h
    rw [slice_length (Nat.le_trans ns within)] at long
    have : next = place + n := by omega
    subst this
    obtain ⟨a, ha, same⟩ := own.whole (within := Nat.le_trans ns within) pn h
    exact ⟨a, by simp [Fvapi.Code.sized, ns, ha], same⟩

theorem Full.counted {take : Take α} {form : Form β} {view : α → β}
    (own : Full file take form view) :
    Exact file (counted take) (FvapiSpec.Code.counted form) view :=
  exact_bind exact_index fun n => own.sized n

theorem extracted {first last : Nat} :
    (file.extract first last).data.toList = slice file first last := by
  rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]
  rfl

theorem full_bytes : Full file bytes FvapiSpec.Code.all (·.data.toList) where
  sound := by
    intro stop within place a ps h
    injection h with h
    subst h
    exact extracted
  whole := by
    intro stop within place b ps h
    refine ⟨_, rfl, ?_⟩
    rw [show b = _ from h]
    exact extracted

theorem full_many {read : Read α} {form : Form β} {view : α → β} (own : Exact file read form view)
    (some_ : ∀ b, ¬ form b []) {fuel : Nat} (enough : file.size < fuel) :
    Full file (many read fuel #[]) (FvapiSpec.Code.many form) (·.toList.map view) := by
  have sound : ∀ (fuel : Nat) (all out : Array α) (stop : Nat) (within : stop ≤ file.size)
      (place : Nat), place ≤ stop → many read fuel all ⟨file, stop, within⟩ place = .ok out →
      ∃ more, out.toList.map view = all.toList.map view ++ more ∧
        ∃ n, FvapiSpec.Code.times n form more (slice file place stop) := by
    intro fuel
    induction fuel with
    | zero =>
      intro all out stop within place ps h
      simp only [many] at h
      split at h
      · rename_i last
        injection h with h
        subst h
        exact ⟨[], by simp, 0, rfl, by rw [last]; exact slice_self _⟩
      · cases h
    | succ fuel again =>
      intro all out stop within place ps h
      simp only [many] at h
      split at h
      · rename_i last
        injection h with h
        subst h
        exact ⟨[], by simp, 0, rfl, by rw [last]; exact slice_self _⟩
      · split at h
        · cases h
        · rename_i item next hi
          obtain ⟨pn, ns, fi⟩ := own.sound ps hi
          obtain ⟨more, same, n, ht⟩ := again _ _ _ _ _ ns h
          refine ⟨view item :: more, by simpa using same, n + 1, ?_⟩
          exact ⟨view item, _, _, (slice_append pn ns).symm, fi, more, _, [], by simp, ht, rfl, rfl⟩
  have whole : ∀ (fuel : Nat) (all : Array α) (stop : Nat) (within : stop ≤ file.size)
      (place n : Nat) (more : List β), place ≤ stop → stop - place < fuel →
      FvapiSpec.Code.times n form more (slice file place stop) →
      ∃ out, many read fuel all ⟨file, stop, within⟩ place = .ok out ∧
        out.toList.map view = all.toList.map view ++ more := by
    intro fuel
    induction fuel with
    | zero => intro _ _ _ _ _ _ _ lt; omega
    | succ fuel again =>
      intro all stop within place n more ps lt h
      simp only [many]
      cases n with
      | zero =>
        obtain ⟨rfl, nil⟩ := h
        have long := slice_length (file := file) (first := place) within
        rw [nil] at long
        have : place = stop := by simp at long; omega
        exact ⟨all, by simp [this], by simp⟩
      | succ n =>
        obtain ⟨b, front, back, split, hb, rest, one, two, rfl, ht, rfl, rfl⟩ := h
        rw [List.append_nil] at split
        obtain ⟨fits, first, second⟩ := slice_split ps within split
        rw [← first] at hb
        rw [← second] at ht
        have moved : front ≠ [] := by
          intro none_
          rw [none_] at first
          simp only [List.length_nil, Nat.add_zero] at first
          rw [none_, List.length_nil, Nat.add_zero, slice_self] at hb
          exact some_ b hb
        have := List.length_pos_iff.mpr moved
        obtain ⟨item, hi, rfl⟩ := own.whole (within := within) (Nat.le_add_right _ _) fits hb
        rw [ite_eq_right (by omega), hi]
        obtain ⟨out, ho, same⟩ := again (all.push item) stop within _ n rest fits (by omega) ht
        exact ⟨out, ho, by simpa using same⟩
  constructor
  · intro stop within place a ps h
    obtain ⟨more, same, n, ht⟩ := sound _ _ _ _ _ _ ps h
    simp only [List.map_nil, List.nil_append] at same
    rw [same]
    exact ⟨n, ht⟩
  · intro stop within place b ps h
    obtain ⟨n, ht⟩ := h
    obtain ⟨out, ho, same⟩ := whole fuel #[] stop within place n b ps (by omega) ht
    exact ⟨out, ho, by simpa using same⟩

end FvapiProof.Code
