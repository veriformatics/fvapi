import Fvapi.Store.Discovery

/-! The order of a lookup's candidates (contract `docs/contracts/U5-lookup.md` L2): `ranked` = the
reviewed one. Here for any relation of being above + any list of candidates; `Ranked.lean` brings
the entries of a root. -/
namespace FvapiProof.Lookup

open Fvapi.Json Fvapi.Store

/-- `FvapiSpec.Lookup.Left` over any relation. -/
def Stays {α : Type} (above : α → α → Prop) (all : α → Prop) : Nat → α → Prop
  | 0, x => all x
  | k + 1, x => Stays above all k x ∧ ∃ y, Stays above all k y ∧ above y x

section Stays

variable {α : Type} {above : α → α → Prop} {all : α → Prop}

theorem stays_all {k : Nat} {x : α} (stays : Stays above all k x) : all x := by
  induction k with
  | zero => exact stays
  | succ k ih => exact ih stays.1

theorem stays_less {k l : Nat} {x : α} (stays : Stays above all k x) (less : l ≤ k) :
    Stays above all l x := by
  induction k with
  | zero => rwa [Nat.le_zero.mp less]
  | succ k ih =>
    rcases Nat.lt_or_ge l (k + 1) with below | same
    · exact ih stays.1 (Nat.le_of_lt_succ below)
    · rwa [Nat.le_antisymm less same]

/-- The layers of a finite set: each has one, above it all lower ones are met. -/
structure Layered (above : α → α → Prop) (all : α → Prop) (layer : α → Nat) : Prop where
  meets : ∀ x, all x → ∀ l < layer x, ∃ y, all y ∧ above y x ∧ layer y = l
  lower : ∀ x y, all x → all y → above y x → layer y < layer x

theorem Layered.stays {layer : α → Nat} (layered : Layered above all layer) {x : α} (member : all x)
    {k : Nat} : Stays above all k x ↔ k ≤ layer x := by
  induction k generalizing x with
  | zero => exact iff_of_true member (Nat.zero_le _)
  | succ k ih =>
    constructor
    · rintro ⟨-, y, stays, over⟩
      have inside := stays_all stays
      exact Nat.lt_of_le_of_lt ((ih inside).mp stays) (layered.lower x y member inside over)
    · intro less
      obtain ⟨y, inside, over, at_⟩ := layered.meets x member k less
      exact ⟨(ih member).mpr (Nat.le_of_succ_le less), y, (ih inside).mpr (Nat.le_of_eq at_.symm),
        over⟩

end Stays

section Layers

/-- `a` holds all targets of `b` + more. -/
def Tops (a b : Standing) : Prop := (∀ target ∈ b.targets, target ∈ a.targets) ∧ b.size < a.size

/-- The bit sets tell who holds a target. -/
def Held (held : Std.HashMap Target Nat) (all : List Standing) : Prop :=
  ∀ target i, (held.getD ⟨target⟩ 0).testBit i = true ↔ ∃ s, all[i]? = some s ∧ target ∈ s.targets

theorem testBit_fold (held : Std.HashMap Target Nat) (j : Nat) :
    ∀ (targets : List Value) (start : Nat),
    (targets.foldl (fun above target => above &&& held.getD ⟨target⟩ 0) start).testBit j = true ↔
      start.testBit j = true ∧ ∀ target ∈ targets, (held.getD ⟨target⟩ 0).testBit j = true := by
  intro targets
  induction targets with
  | nil => simp
  | cons target rest ih =>
    intro start
    rw [List.foldl_cons, ih, Nat.testBit_and, Bool.and_eq_true]
    simp only [List.mem_cons, forall_eq_or_imp, and_assoc]

theorem and_eq_zero {x y : Nat} : (x &&& y == 0) = true ↔
    ∀ j, x.testBit j = true → y.testBit j = false := by
  rw [beq_iff_eq]
  constructor
  · intro zero j first
    have := congrArg (·.testBit j) zero
    simpa [Nat.testBit_and, first] using this
  · intro apart
    refine Nat.eq_of_testBit_eq fun j => ?_
    rw [Nat.testBit_and, Nat.zero_testBit]
    cases first : x.testBit j with
    | false => rfl
    | true => simp [apart j first]

/-- What the fold knows of the `i` that it has placed; `lay` = their layers. -/
structure Inv (all : List Standing) (i bit size larger before : Nat) (levels : Array Nat)
    (lay : Nat → Nat) : Prop where
  bit : bit = 2 ^ i
  before : ∀ j, before.testBit j = true ↔ j < i
  last : i = 0 ∨ ∃ s, all[i - 1]? = some s ∧ s.size = size
  larger : ∀ j, larger.testBit j = true ↔ ∃ s, j < i ∧ all[j]? = some s ∧ size < s.size
  level : ∀ l x, levels[l]? = some x → ∀ j, x.testBit j = true ↔ j < i ∧ lay j = l
  inside : ∀ j < i, lay j < levels.size
  meets : ∀ j < i, ∀ l < lay j, ∃ k < i, ∃ a b, all[k]? = some a ∧ all[j]? = some b ∧ Tops a b ∧
    lay k = l
  lower : ∀ j < i, ∀ k < i, ∀ a b, all[k]? = some a → all[j]? = some b → Tops a b → lay k < lay j

theorem tops_trans {a b c : Standing} (first : Tops a b) (second : Tops b c) : Tops a c :=
  ⟨fun target member => first.1 target (second.1 target member), Nat.lt_trans second.2 first.2⟩

theorem layers_layered {held : Std.HashMap Target Nat} {all : List Standing}
    (sizes : ∀ (i j : Nat) (a b : Standing), i < j → all[i]? = some a → all[j]? = some b →
      b.size ≤ a.size)
    (known : Held held all ∨ ∀ a ∈ all, ∀ b ∈ all, a.size = b.size) :
    ∀ (rest done : List Standing) (bit size larger before : Nat) (levels : Array Nat)
      (lay : Nat → Nat), all = done ++ rest →
      Inv all done.length bit size larger before levels lay →
      ∃ lay' : Nat → Nat, (∀ j < done.length, lay' j = lay j) ∧
        layers held rest bit size larger before levels =
          rest.mapIdx (fun k s => (lay' (done.length + k), s.identity)) ∧
        (∀ j < all.length, ∀ l < lay' j, ∃ k < all.length, ∃ a b, all[k]? = some a ∧
          all[j]? = some b ∧ Tops a b ∧ lay' k = l) ∧
        ∀ j < all.length, ∀ k < all.length, ∀ a b, all[k]? = some a → all[j]? = some b →
          Tops a b → lay' k < lay' j := by
  intro rest
  induction rest with
  | nil =>
    intro done bit size larger before levels lay split inv
    simp only [List.append_nil] at split
    subst split
    exact ⟨lay, fun _ _ => rfl, rfl, inv.meets, inv.lower⟩
  | cons next rest ih =>
    intro done bit size larger before levels lay split inv
    have at_ : all[done.length]? = some next := by simp [split]
    have here : done.length < all.length := by simp [split]
    -- Sizes: whoever is placed has more than `next` iff its bit is in the new `larger`.
    have larger' : ∀ j, (if next.size == size then larger else before).testBit j = true ↔
        ∃ s, j < done.length ∧ all[j]? = some s ∧ next.size < s.size := by
      intro j
      by_cases same : next.size = size
      · simp only [same, beq_self_eq_true, ↓reduceIte, inv.larger j]
      · simp only [beq_iff_eq, same, ↓reduceIte, inv.before j]
        constructor
        · intro less
          obtain ⟨s, found⟩ : ∃ s, all[j]? = some s :=
            ⟨all[j]'(by omega), List.getElem?_eq_getElem (by omega)⟩
          refine ⟨s, less, found, ?_⟩
          rcases inv.last with none | ⟨t, foundT, sizeT⟩
          · omega
          · have lower := sizes (done.length - 1) done.length t next (by omega) foundT at_
            have upper : t.size ≤ s.size := by
              rcases Nat.lt_or_ge j (done.length - 1) with below | above
              · exact sizes j (done.length - 1) s t below found foundT
              · have : j = done.length - 1 := by omega
                subst this
                rw [found] at foundT
                cases foundT
                exact Nat.le_refl _
            omega
        · rintro ⟨-, less, -⟩
          exact less
    unfold layers
    dsimp only
    generalize largerIs : (if next.size == size then larger else before) = larger1 at larger' ⊢
    -- Who is above `next`.
    have above : ∀ j, (if larger1 == 0 then 0 else next.targets.foldl
        (fun above target => above &&& held.getD ⟨target⟩ 0) larger1).testBit j = true ↔
        ∃ s, j < done.length ∧ all[j]? = some s ∧ Tops s next := by
      intro j
      by_cases zero : larger1 = 0
      · simp only [zero, beq_self_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.false_eq_true,
          false_iff]
        rintro ⟨s, less, found, tops⟩
        have := (larger' j).mpr ⟨s, less, found, tops.2⟩
        simp [zero] at this
      · simp only [beq_iff_eq, zero, ↓reduceIte, testBit_fold, larger' j]
        rcases known with held | uniform
        · constructor
          · rintro ⟨⟨s, less, found, more⟩, each⟩
            refine ⟨s, less, found, fun target member => ?_, more⟩
            obtain ⟨s', found', inside⟩ := (held target j).mp (each target member)
            rw [found] at found'
            cases found'
            exact inside
          · rintro ⟨s, less, found, tops⟩
            exact ⟨⟨s, less, found, tops.2⟩, fun target member =>
              (held target j).mpr ⟨s, found, tops.1 target member⟩⟩
        · have never : ∀ s, all[j]? = some s → ¬ next.size < s.size := fun s found => by
            rw [uniform next (List.mem_of_getElem? at_) s (List.mem_of_getElem? found)]
            omega
          constructor
          · rintro ⟨⟨s, -, found, more⟩, -⟩
            exact absurd more (never s found)
          · rintro ⟨s, -, found, tops⟩
            exact absurd tops.2 (never s found)
    generalize (if larger1 == 0 then 0 else next.targets.foldl
        (fun above target => above &&& held.getD ⟨target⟩ 0) larger1) = over at above ⊢
    -- Its layer: every lower one holds somebody above it, its own none.
    obtain ⟨layer, layerIs, within, free, met⟩ : ∃ layer,
        (levels.findIdx? fun level => over &&& level == 0).getD levels.size = layer ∧
        layer ≤ levels.size ∧ (∀ j < done.length, over.testBit j = true → lay j ≠ layer) ∧
        ∀ l < layer, ∃ j < done.length, over.testBit j = true ∧ lay j = l := by
      cases found : levels.findIdx? fun level => over &&& level == 0 with
      | none =>
        refine ⟨levels.size, rfl, Nat.le_refl _, fun j less _ => ?_, fun l less => ?_⟩
        · exact Nat.ne_of_lt (inv.inside j less)
        · have fails := Array.findIdx?_eq_none_iff.mp found levels[l] (Array.getElem_mem less)
          have := mt and_eq_zero.mpr (by simpa using fails)
          simp only [Classical.not_forall] at this
          obtain ⟨j, inOver, inLevel⟩ := this
          have inLevel : levels[l].testBit j = true := by simpa using inLevel
          have facts := (inv.level l _ (Array.getElem?_eq_getElem less) j).mp inLevel
          exact ⟨j, facts.1, inOver, facts.2⟩
      | some l =>
        obtain ⟨less, holds, earlier⟩ := Array.findIdx?_eq_some_iff_getElem.mp found
        refine ⟨l, rfl, Nat.le_of_lt less, fun j inside inOver same => ?_, fun k lower => ?_⟩
        · have out := and_eq_zero.mp holds j inOver
          have := (inv.level l _ (Array.getElem?_eq_getElem less) j).mpr ⟨inside, same⟩
          rw [this] at out
          cases out
        · have fails := earlier k lower
          have := mt and_eq_zero.mpr (by simpa using fails)
          simp only [Classical.not_forall] at this
          obtain ⟨j, inOver, inLevel⟩ := this
          have inLevel : (levels[k]'(Nat.lt_trans lower less)).testBit j = true := by
            simpa using inLevel
          have facts := (inv.level k _ (Array.getElem?_eq_getElem _) j).mp inLevel
          exact ⟨j, facts.1, inOver, facts.2⟩
    simp only [layerIs]
    let lay1 : Nat → Nat := fun j => if j = done.length then layer else lay j
    have old : ∀ j, j < done.length → lay1 j = lay j := fun j less =>
      ite_eq_right (Nat.ne_of_lt less)
    have own : lay1 done.length = layer := ite_eq_left rfl
    -- Whoever is above `next` lies in a lower layer.
    have lowered : ∀ k < done.length, ∀ a, all[k]? = some a → Tops a next → lay k < layer := by
      intro k less a foundA tops
      rcases Nat.lt_trichotomy (lay k) layer with below | same | beyond
      · exact below
      · exact absurd same (free k less ((above k).mpr ⟨a, less, foundA, tops⟩))
      · obtain ⟨m, lessM, c, b, foundC, foundB, topsC, is⟩ := inv.meets k less layer beyond
        rw [foundA] at foundB
        cases foundB
        exact absurd is (free m lessM ((above m).mpr ⟨c, lessM, foundC, tops_trans topsC tops⟩))
    have inv1 : Inv all (done ++ [next]).length (2 * bit) next.size larger1 (before ||| bit)
        (if layer < levels.size then levels.modify layer (· ||| bit) else levels.push bit)
        lay1 := by
      rw [List.length_append, List.length_singleton]
      have bitAt : ∀ j, bit.testBit j = true ↔ j = done.length := fun j => by
        rw [inv.bit, Nat.testBit_two_pow, decide_eq_true_eq]
        exact eq_comm
      refine ⟨by rw [inv.bit, Nat.pow_succ, Nat.mul_comm], fun j => ?_, .inr ⟨next, by simpa, rfl⟩,
        fun j => ?_, ?_, ?_, ?_, ?_⟩
      · rw [Nat.testBit_or, Bool.or_eq_true, inv.before, bitAt]
        omega
      · rw [larger']
        constructor
        · rintro ⟨s, less, found, more⟩
          exact ⟨s, Nat.lt_succ_of_lt less, found, more⟩
        · rintro ⟨s, less, found, more⟩
          refine ⟨s, ?_, found, more⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp less with less | rfl
          · exact less
          · rw [at_] at found
            cases found
            omega
      · intro l x found j
        have key : ∀ y, (∀ j, y.testBit j = true ↔ j < done.length ∧ lay j = l) → ∀ z,
            (l = layer ∧ z = y ||| bit ∨ l ≠ layer ∧ z = y) →
            (z.testBit j = true ↔ j < done.length + 1 ∧ lay1 j = l) := by
          intro y was z is
          rcases is with ⟨rfl, rfl⟩ | ⟨other, rfl⟩
          · rw [Nat.testBit_or, Bool.or_eq_true, was, bitAt]
            constructor
            · rintro (⟨less, same⟩ | rfl)
              · exact ⟨by omega, by rw [old j less, same]⟩
              · exact ⟨by omega, own⟩
            · rintro ⟨less, same⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp less with less | rfl
              · exact .inl ⟨less, by rw [← old j less, same]⟩
              · exact .inr rfl
          · rw [was]
            constructor
            · rintro ⟨less, same⟩
              exact ⟨by omega, by rw [old j less, same]⟩
            · rintro ⟨less, same⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp less with less | rfl
              · exact ⟨less, by rw [← old j less, same]⟩
              · exact absurd (same.symm.trans own) other
        split at found
        · rename_i inside
          rw [Array.getElem?_modify] at found
          split at found
          · rename_i same
            subst same
            rw [Array.getElem?_eq_getElem inside] at found
            simp only [Option.map_some, Option.some.injEq] at found
            exact key _ (inv.level _ _ (Array.getElem?_eq_getElem inside)) x
              (.inl ⟨rfl, found.symm⟩)
          · rename_i other
            exact key x (inv.level l x found) x (.inr ⟨fun same => other same.symm, rfl⟩)
        · have isTop : layer = levels.size := by omega
          rw [Array.getElem?_push] at found
          split at found
          · rename_i top
            simp only [Option.some.injEq] at found
            refine key 0 (fun j => ?_) x (.inl ⟨by omega, by simp [found]⟩)
            simp only [Nat.zero_testBit, Bool.false_eq_true, false_iff, not_and]
            intro less same
            have := inv.inside j less
            omega
          · rename_i other
            exact key x (inv.level l x found) x (.inr ⟨by omega, rfl⟩)
      · intro j less
        have grown : layer < (if layer < levels.size then levels.modify layer (· ||| bit)
            else levels.push bit).size ∧ levels.size ≤ (if layer < levels.size then
            levels.modify layer (· ||| bit) else levels.push bit).size := by
          split <;> simp <;> omega
        rcases Nat.lt_succ_iff_lt_or_eq.mp less with less | rfl
        · rw [old j less]
          exact Nat.lt_of_lt_of_le (inv.inside j less) grown.2
        · rw [own]
          exact grown.1
      · intro j less l lower
        rcases Nat.lt_succ_iff_lt_or_eq.mp less with less | rfl
        · rw [old j less] at lower
          obtain ⟨k, lessK, a, b, foundA, foundB, tops, is⟩ := inv.meets j less l lower
          exact ⟨k, by omega, a, b, foundA, foundB, tops, by rw [old k lessK, is]⟩
        · rw [own] at lower
          obtain ⟨k, lessK, inOver, is⟩ := met l lower
          obtain ⟨a, -, foundA, tops⟩ := (above k).mp inOver
          exact ⟨k, by omega, a, next, foundA, at_, tops, by rw [old k lessK, is]⟩
      · intro j lessJ k lessK a b foundA foundB tops
        rcases Nat.lt_succ_iff_lt_or_eq.mp lessJ with lessJ | rfl
        · rcases Nat.lt_succ_iff_lt_or_eq.mp lessK with lessK | rfl
          · rw [old j lessJ, old k lessK]
            exact inv.lower j lessJ k lessK a b foundA foundB tops
          · have := sizes j done.length b a lessJ foundB foundA
            have := tops.2
            omega
        · rw [at_] at foundB
          cases foundB
          rcases Nat.lt_succ_iff_lt_or_eq.mp lessK with lessK | rfl
          · rw [own, old k lessK]
            exact lowered k lessK a foundA tops
          · rw [at_] at foundA
            cases foundA
            exact absurd tops.2 (Nat.lt_irrefl _)
    obtain ⟨lay2, same, told, rest⟩ := ih (done ++ [next]) (2 * bit) next.size larger1
      (before ||| bit) _ lay1 (by simp [split]) inv1
    have length : (done ++ [next]).length = done.length + 1 := by simp
    rw [length] at same told
    refine ⟨lay2, fun j less => by rw [same j (by omega), old j less], ?_, rest⟩
    rw [told, List.mapIdx_cons]
    refine congr (congrArg List.cons ?_) (congrArg (fun f => List.mapIdx f _)
      (funext fun k => funext fun s => ?_))
    · show _ = (lay2 done.length, next.identity)
      rw [same done.length (by omega), own]
    · rw [Nat.add_assoc, Nat.add_comm 1 k]

/-! ### The bit sets -/

theorem held_targets (bit i : Nat) (target : Value) : ∀ (targets : List Value)
    (held : Std.HashMap Target Nat),
    ((targets.foldl (fun held target =>
      held.alter ⟨target⟩ fun set => some (set.getD 0 ||| bit)) held).getD ⟨target⟩ 0).testBit i =
        true ↔ (held.getD ⟨target⟩ 0).testBit i = true ∨
          target ∈ targets ∧ bit.testBit i = true := by
  intro targets
  induction targets with
  | nil => simp
  | cons first rest ih =>
    intro held
    rw [List.foldl_cons, ih, Std.HashMap.getD_alter]
    by_cases same : first = target
    · subst same
      simp only [beq_self_eq_true, ↓reduceIte, Option.getD_some, Nat.testBit_or, Bool.or_eq_true,
        ← Std.HashMap.getD_eq_getD_getElem?, List.mem_cons, true_or, true_and]
      constructor
      · rintro ((old | new) | ⟨-, new⟩)
        · exact .inl old
        · exact .inr new
        · exact .inr new
      · rintro (old | new)
        · exact .inl (.inl old)
        · exact .inl (.inr new)
    · have other : ((⟨first⟩ : Target) == ⟨target⟩) = false := by simp [same]
      have apart : target ≠ first := fun equal => same equal.symm
      simp only [other, Bool.false_eq_true, ↓reduceIte, List.mem_cons, apart, false_or]

theorem holders_held (all : List Standing) : Held (holders all) all := by
  have key : ∀ (rest done : List Standing) (held : Std.HashMap Target Nat), all = done ++ rest →
      (∀ target i, (held.getD ⟨target⟩ 0).testBit i = true ↔
        ∃ s, done[i]? = some s ∧ target ∈ s.targets) →
      Held (rest.foldl (fun (held, bit) next =>
        (next.targets.foldl (fun held target =>
          held.alter ⟨target⟩ fun set => some (set.getD 0 ||| bit)) held, 2 * bit))
        (held, 2 ^ done.length)).1 all := by
    intro rest
    induction rest with
    | nil =>
      intro done held split known
      simp only [List.append_nil] at split
      subst split
      exact known
    | cons next rest ih =>
      intro done held split known
      rw [List.foldl_cons]
      dsimp only
      rw [show 2 * 2 ^ done.length = 2 ^ (done ++ [next]).length by
        rw [List.length_append, List.length_singleton, Nat.pow_succ, Nat.mul_comm]]
      refine ih (done ++ [next]) _ (by simp [split]) fun target i => ?_
      rw [held_targets, known, Nat.testBit_two_pow, decide_eq_true_eq]
      constructor
      · rintro (⟨s, found, member⟩ | ⟨member, rfl⟩)
        · exact ⟨s, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp found).1, found],
            member⟩
        · exact ⟨next, by simp, member⟩
      · rintro ⟨s, found, member⟩
        rcases Nat.lt_trichotomy i done.length with less | same | more
        · rw [List.getElem?_append_left less] at found
          exact .inl ⟨s, found, member⟩
        · subst same
          simp only [List.getElem?_concat_length, Option.some.injEq] at found
          subst found
          exact .inr ⟨member, rfl⟩
        · rw [List.getElem?_eq_none (by simp; omega)] at found
          cases found
  exact key all [] {} rfl fun target i => by simp

end Layers

section Ranked

/-- `a` proves all that `b` does + more (`FvapiSpec.Lookup.Above`). -/
def Over (a b : Entry) : Prop :=
  (∀ target ∈ arrayAt b.payload "targets", target ∈ arrayAt a.payload "targets") ∧
    ∃ target ∈ arrayAt a.payload "targets", target ∉ arrayAt b.payload "targets"

theorem over_tops {a b : Entry} (apartA : (arrayAt a.payload "targets").Nodup)
    (apartB : (arrayAt b.payload "targets").Nodup) : Over a b ↔ Tops (.of a) (.of b) := by
  refine and_congr_right fun inside => ⟨?_, fun less => ?_⟩
  · rintro ⟨target, member, missing⟩
    exact (List.nodup_cons.mpr ⟨missing, apartB⟩).length_le_of_subset fun x found => by
      rcases List.mem_cons.mp found with rfl | found
      · exact member
      · exact inside x found
  · refine Classical.byContradiction fun none => ?_
    simp only [not_exists, not_and, Classical.not_not] at none
    exact Nat.not_lt.mpr (apartA.length_le_of_subset none) less

/-- `FvapiSpec.Lookup.Before`. -/
def Comes (all : Entry → Prop) (a b : Entry) : Prop :=
  ∃ i j, (Stays Over all i a ∧ ¬ Stays Over all (i + 1) a) ∧
    (Stays Over all j b ∧ ¬ Stays Over all (j + 1) b) ∧
    (i < j ∨ i = j ∧ (b.identity.revision < a.identity.revision ∨
      b.identity.revision = a.identity.revision ∧ a.identity.id < b.identity.id))

theorem precedes_iff (a b : Nat × EntryId) : precedes a b = true ↔ a.1 < b.1 ∨ a.1 = b.1 ∧
    (b.2.revision < a.2.revision ∨ b.2.revision = a.2.revision ∧ a.2.id ≤ b.2.id) := by
  simp [precedes]

theorem precedes_trans (a b c : Nat × EntryId) (first : precedes a b = true)
    (second : precedes b c = true) : precedes a c = true := by
  rw [precedes_iff] at first second ⊢
  rcases first with first | ⟨layer, first | ⟨same, first⟩⟩ <;>
    rcases second with second | ⟨layer', second | ⟨same', second⟩⟩
  all_goals first
    | exact .inl (by omega)
    | exact .inr ⟨by omega, .inl (by omega)⟩
    | exact .inr ⟨by omega, .inr ⟨by omega, String.le_trans first second⟩⟩

theorem precedes_total (a b : Nat × EntryId) : (precedes a b || precedes b a) = true := by
  rw [Bool.or_eq_true, precedes_iff, precedes_iff]
  rcases Nat.lt_trichotomy a.1 b.1 with less | same | more
  · exact .inl (.inl less)
  · rcases Nat.lt_trichotomy a.2.revision b.2.revision with less | equal | more
    · exact .inr (.inr ⟨same.symm, .inl less⟩)
    · rcases String.le_total a.2.id b.2.id with below | above
      · exact .inl (.inr ⟨same, .inr ⟨equal.symm, below⟩⟩)
      · exact .inr (.inr ⟨same.symm, .inr ⟨equal, above⟩⟩)
    · exact .inl (.inr ⟨same, .inl more⟩)
  · exact .inr (.inl more)

theorem identity_ext {a b : EntryId} (id : a.id = b.id) (revision : a.revision = b.revision) :
    a = b := by
  cases a
  cases b
  cases id
  cases revision
  rfl

/-- The shipped order = the candidates, each once, as the reviewed relation wants them. -/
theorem ranked_order (candidates : List Entry) (apart : (candidates.map Entry.identity).Nodup)
    (targets : ∀ e ∈ candidates, (arrayAt e.payload "targets").Nodup) :
    ∃ entries : List Entry, ranked candidates = entries.map Entry.identity ∧
      entries.Perm candidates ∧ entries.Pairwise (Comes (· ∈ candidates)) := by
  let larger : Entry → Entry → Bool := fun a b =>
    Decidable.decide ((Standing.of b).size ≤ (Standing.of a).size)
  let es := candidates.mergeSort larger
  have esPerm : es.Perm candidates := List.mergeSort_perm _ _
  have sorted : (candidates.map Standing.of).mergeSort (fun a b => b.size ≤ a.size) =
      es.map Standing.of :=
    (List.map_mergeSort (f := Standing.of) (r := larger) (l := candidates) fun _ _ _ _ => rfl).symm
  have descending : es.Pairwise fun a b => larger a b = true :=
    List.pairwise_mergeSort (fun a b c first second => by
      simp only [larger, decide_eq_true_eq] at first second ⊢
      omega) (fun a b => by
      simp only [larger, Bool.or_eq_true, decide_eq_true_eq]
      omega) candidates
  have sizes : ∀ (i j : Nat) (a b : Standing), i < j → (es.map Standing.of)[i]? = some a →
      (es.map Standing.of)[j]? = some b → b.size ≤ a.size := by
    intro i j a b less foundA foundB
    simp only [List.getElem?_map, Option.map_eq_some_iff] at foundA foundB
    obtain ⟨a, foundA, rfl⟩ := foundA
    obtain ⟨b, foundB, rfl⟩ := foundB
    obtain ⟨inA, rfl⟩ := List.getElem?_eq_some_iff.mp foundA
    obtain ⟨inB, rfl⟩ := List.getElem?_eq_some_iff.mp foundB
    simpa [larger] using List.pairwise_iff_getElem.mp descending i j inA inB less
  generalize heldIs : (if (es.map Standing.of).all fun each =>
      some each.size == (es.map Standing.of).head?.map (·.size) then {}
      else holders (es.map Standing.of)) = held
  have known : Held held (es.map Standing.of) ∨
      ∀ a ∈ es.map Standing.of, ∀ b ∈ es.map Standing.of, a.size = b.size := by
    split at heldIs
    · rename_i uniform
      right
      intro a memberA b memberB
      have first := List.all_eq_true.mp uniform a memberA
      have second := List.all_eq_true.mp uniform b memberB
      rw [beq_iff_eq] at first second
      exact Option.some.inj (first.trans second.symm)
    · exact .inl (heldIs ▸ holders_held _)
  obtain ⟨lay, -, told, meets, lower⟩ := layers_layered sizes known (es.map Standing.of) [] 1 0 0 0
    #[] (fun _ => 0) rfl ⟨rfl, by simp, .inl rfl, by simp, by simp, by simp, by simp, by simp⟩
  let pairs := es.mapIdx fun k e => (lay k, e)
  let name : Nat × Entry → Nat × EntryId := fun p => (p.1, p.2.identity)
  let r : Nat × Entry → Nat × Entry → Bool := fun p q => precedes (name p) (name q)
  have named : layers held (es.map Standing.of) 1 0 0 0 #[] = pairs.map name := by
    rw [told]
    refine List.ext_getElem? fun k => ?_
    simp only [pairs, name, List.getElem?_mapIdx, List.getElem?_map, Option.map_map,
      List.length_nil, Nat.zero_add]
    rfl
  have result : ranked candidates = ((pairs.mergeSort r).map Prod.snd).map Entry.identity := by
    unfold ranked
    dsimp only
    rw [sorted, heldIs, named,
      ← List.map_mergeSort (f := name) (r := r) (l := pairs) fun _ _ _ _ => rfl]
    simp only [List.map_map]
    rfl
  have place : ∀ p ∈ pairs, ∃ k : Nat, es[k]? = some p.2 ∧ lay k = p.1 := by
    intro p member
    obtain ⟨k, found⟩ := List.getElem?_of_mem member
    simp only [pairs, List.getElem?_mapIdx, Option.map_eq_some_iff] at found
    obtain ⟨e, found, rfl⟩ := found
    exact ⟨k, found, rfl⟩
  have entriesPerm : ((pairs.mergeSort r).map Prod.snd).Perm candidates := by
    refine ((List.mergeSort_perm pairs r).map Prod.snd).trans (List.Perm.trans ?_ esPerm)
    refine List.Perm.of_eq (List.ext_getElem? fun k => ?_)
    simp only [pairs, List.getElem?_mapIdx, List.getElem?_map, Option.map_map]
    exact congrFun Option.map_id _
  refine ⟨_, result, entriesPerm, ?_⟩
  -- Layers over places in the list = layers over entries.
  let aboveI : Nat → Nat → Prop := fun i j => ∃ a b, es[i]? = some a ∧ es[j]? = some b ∧ Over a b
  have inside : ∀ {k : Nat} {e : Entry}, es[k]? = some e → e ∈ candidates := fun found =>
    esPerm.mem_iff.mp (List.mem_of_getElem? found)
  have tops : ∀ {i j : Nat} {a b : Entry}, es[i]? = some a → es[j]? = some b →
      (Over a b ↔ Tops (.of a) (.of b)) := fun foundA foundB =>
    over_tops (targets _ (inside foundA)) (targets _ (inside foundB))
  have layered : Layered aboveI (· < es.length) lay := by
    constructor
    · intro j less l lowerL
      obtain ⟨k, lessK, a, b, foundA, foundB, over, is⟩ :=
        meets j (by rwa [List.length_map]) l lowerL
      simp only [List.getElem?_map, Option.map_eq_some_iff] at foundA foundB
      obtain ⟨a, foundA, rfl⟩ := foundA
      obtain ⟨b, foundB, rfl⟩ := foundB
      exact ⟨k, by rwa [List.length_map] at lessK, ⟨a, b, foundA, foundB,
        (tops foundA foundB).mpr over⟩, is⟩
    · rintro j k lessJ lessK ⟨a, b, foundA, foundB, over⟩
      exact lower j (by rwa [List.length_map]) k (by rwa [List.length_map]) (.of a) (.of b)
        (by simp [foundA]) (by simp [foundB]) ((tops foundA foundB).mp over)
  have bridge : ∀ (n k : Nat) (e : Entry), es[k]? = some e →
      (Stays Over (· ∈ candidates) n e ↔ Stays aboveI (· < es.length) n k) := by
    intro n
    induction n with
    | zero =>
      intro k e found
      exact iff_of_true (inside found) (List.getElem?_eq_some_iff.mp found).1
    | succ n ih =>
      intro k e found
      refine and_congr (ih k e found) ⟨?_, ?_⟩
      · rintro ⟨other, stays, over⟩
        obtain ⟨j, foundJ⟩ := List.getElem?_of_mem (esPerm.mem_iff.mpr (stays_all stays))
        exact ⟨j, (ih j other foundJ).mp stays, other, e, foundJ, found, over⟩
      · rintro ⟨j, stays, a, b, foundA, foundB, over⟩
        rw [found] at foundB
        cases foundB
        exact ⟨a, (ih j a foundA).mpr stays, over⟩
  have layerAt : ∀ (k : Nat) (e : Entry), es[k]? = some e →
      Stays Over (· ∈ candidates) (lay k) e ∧ ¬ Stays Over (· ∈ candidates) (lay k + 1) e := by
    intro k e found
    have less := (List.getElem?_eq_some_iff.mp found).1
    rw [bridge _ k e found, bridge _ k e found, layered.stays less, layered.stays less]
    omega
  have distinct : (pairs.mergeSort r).Pairwise fun p q => p.2.identity ≠ q.2.identity := by
    have := (entriesPerm.map Entry.identity).nodup_iff.mpr apart
    simpa only [List.Nodup, List.pairwise_map] using this
  rw [List.pairwise_map]
  refine List.Pairwise.imp_of_mem ?_ (List.Pairwise.and (List.pairwise_mergeSort
    (fun a b c => precedes_trans (name a) (name b) (name c))
    (fun a b => precedes_total (name a) (name b)) pairs) distinct)
  rintro p q memberP memberQ ⟨before, apart⟩
  obtain ⟨i, foundP, layP⟩ := place p ((List.mergeSort_perm _ _).mem_iff.mp memberP)
  obtain ⟨j, foundQ, layQ⟩ := place q ((List.mergeSort_perm _ _).mem_iff.mp memberQ)
  refine ⟨p.1, q.1, layP ▸ layerAt i p.2 foundP, layQ ▸ layerAt j q.2 foundQ, ?_⟩
  rcases (precedes_iff _ _).mp before with less | ⟨same, newer | ⟨equal, below⟩⟩
  · exact .inl less
  · exact .inr ⟨same, .inl newer⟩
  · refine .inr ⟨same, .inr ⟨equal, ?_⟩⟩
    refine Classical.byContradiction fun no => apart ?_
    have equalId : p.2.identity.id = q.2.identity.id :=
      String.le_antisymm below (String.not_lt.mp no)
    exact identity_ext equalId equal.symm

end Ranked

end FvapiProof.Lookup
