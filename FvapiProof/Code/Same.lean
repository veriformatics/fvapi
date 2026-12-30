import FvapiSpec.Code

/-! When two functions have one listing: exactly where they are the same code. The numbers are given
by first mention, so a one-to-one correspondence of things carries one listing into the other; a
listing is read back piece by piece, so equal bytes give the correspondence = pairs of equal
numbers. -/
namespace FvapiProof.Code

open FvapiSpec.Code

/-! ## Numbers -/

theorem meet_append (things : List Thing) (ps qs : List Piece) :
    meet things (ps ++ qs) = meet (meet things ps) qs := by
  induction ps generalizing things with
  | nil => rfl
  | cons p ps ih => cases p <;> simp only [List.cons_append, meet, ih]

theorem meet_extends (things : List Thing) (ps : List Piece) : ∃ more, meet things ps = things ++
    more := by
  induction ps generalizing things with
  | nil => exact ⟨[], by simp [meet]⟩
  | cons p ps ih =>
    cases p with
    | byte => simpa only [meet] using ih things
    | thing x =>
      simp only [meet]
      split
      · exact ih things
      · obtain ⟨more, h⟩ := ih (things ++ [x])
        exact ⟨x :: more, by rw [h]; simp⟩

theorem meet_has {x : Thing} {ps : List Piece} (has : Piece.thing x ∈ ps) (things : List Thing) :
    x ∈ meet things ps := by
  induction ps generalizing things with
  | nil => cases has
  | cons p ps ih =>
    rcases List.mem_cons.mp has with rfl | later
    · simp only [meet]
      obtain ⟨more, e⟩ := meet_extends (if x ∈ things then things else things ++ [x]) ps
      rw [e]
      split <;> simp [*]
    · cases p <;> simp only [meet] <;> exact ih later _

theorem meet_nodup {things : List Thing} (own : things.Nodup) (ps : List Piece) :
    (meet things ps).Nodup := by
  induction ps generalizing things with
  | nil => exact own
  | cons p ps ih =>
    cases p with
    | byte => exact ih own
    | thing x =>
      simp only [meet]
      split
      · exact ih own
      · rename_i new
        refine ih (List.nodup_append.mpr ⟨own, by simp, ?_⟩)
        intro a ha b hb
        rcases List.mem_singleton.mp hb with rfl
        rintro rfl
        exact new ha

theorem spell_extends {things more : List Thing} {ps : List Piece}
    (known : ∀ x, Piece.thing x ∈ ps → x ∈ things) :
    ps.flatMap (spell (things ++ more)) = ps.flatMap (spell things) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.flatMap_cons]
    rw [ih fun x has => known x (List.mem_cons_of_mem _ has)]
    cases p with
    | byte => rfl
    | thing x =>
      simp only [spell, List.idxOf_append, known x (List.mem_cons_self ..), ite_true]

/-- The description in a listing. -/
def told (things : List Thing) (ps : List Piece) : List UInt8 := ps.flatMap (spell things) ++ [0x02]

/-! ## All that is reached -/

variable {describe describe' : Thing → Option (List Piece)}

/-- What a complete walk says of the things from number `k` on. -/
theorem reach_says : {steps k : Nat} → {things out : List Thing} → {all : List (List Piece)} →
    things.Nodup → k ≤ things.length → reach describe steps k things = some (out, all) →
    (∃ more, out = things ++ more) ∧ out.Nodup ∧ out.length = k + all.length ∧
      (∀ i ps, all[i]? = some ps → ∃ x, out[k + i]? = some x ∧ describe x = some ps ∧
        ∀ y, Piece.thing y ∈ ps → y ∈ out)
  | 0, _, _, _, _, _, _, h => by cases h
  | steps + 1, k, things, out, all, own, le, h => by
    simp only [reach] at h
    split at h
    · rename_i none_
      injection h with h
      injection h with ho ha
      subst ho ha
      have := List.getElem?_eq_none_iff.mp none_
      exact ⟨⟨[], by simp⟩, own, by simp; omega, fun i ps h => by cases h⟩
    · rename_i x some_
      cases hd : describe x with
      | none => rw [hd] at h; cases h
      | some ps =>
        rw [hd] at h
        cases hr : reach describe steps (k + 1) (meet things ps) with
        | none => simp only [hr, bind, Option.bind] at h; cases h
        | some pair =>
          obtain ⟨out', all'⟩ := pair
          simp only [hr, bind, Option.bind, pure] at h
          injection h with h
          injection h with ho ha
          subst ho ha
          have lt : k < things.length := (List.getElem?_eq_some_iff.mp some_).1
          obtain ⟨more, grown⟩ := meet_extends things ps
          have le' : k + 1 ≤ (meet things ps).length := by rw [grown, List.length_append]; omega
          obtain ⟨⟨more', grown'⟩, nodup, long, each⟩ := reach_says (meet_nodup own ps) le' hr
          refine ⟨⟨more ++ more', by rw [grown', grown, List.append_assoc]⟩, nodup,
            by simp only [List.length_cons]; omega, ?_⟩
          intro i qs hi
          cases i with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
            subst hi
            refine ⟨x, ?_, hd, fun y has => ?_⟩
            · rw [grown', grown, List.append_assoc, Nat.add_zero, List.getElem?_append_left lt]
              exact some_
            · rw [grown']
              exact List.mem_append_left _ (meet_has has things)
          | succ i =>
            simp only [List.getElem?_cons_succ] at hi
            obtain ⟨y, hy, hd', known⟩ := each i qs hi
            exact ⟨y, by rw [← hy]; congr 1; omega, hd', known⟩

theorem reach_extends : {steps k : Nat} → {things out : List Thing} → {all : List (List Piece)} →
    reach describe steps k things = some (out, all) → ∃ more, out = things ++ more
  | 0, _, _, _, _, h => by cases h
  | steps + 1, k, things, out, all, h => by
    simp only [reach] at h
    split at h
    · injection h with h
      injection h with ho _
      exact ⟨[], by simp [ho]⟩
    · rename_i x _
      cases hd : describe x with
      | none => rw [hd] at h; cases h
      | some ps =>
        rw [hd] at h
        cases hr : reach describe steps (k + 1) (meet things ps) with
        | none => simp only [hr, bind, Option.bind] at h; cases h
        | some pair =>
          simp only [hr, bind, Option.bind, pure] at h
          injection h with h
          injection h with ho _
          subst ho
          obtain ⟨more, grown⟩ := meet_extends things ps
          obtain ⟨more', grown'⟩ := reach_extends hr
          exact ⟨more ++ more', by rw [grown', grown, List.append_assoc]⟩

/-! ## One listing carried into the other -/

/-- Place by place held for the same. -/
inductive Pairs (same : Thing → Thing → Prop) : List Thing → List Thing → Prop
  | nil : Pairs same [] []
  | cons {x y : Thing} {xs ys : List Thing} : same x y → Pairs same xs ys →
      Pairs same (x :: xs) (y :: ys)

variable {same : Thing → Thing → Prop}

theorem Pairs.length {xs ys : List Thing} (own : Pairs same xs ys) : xs.length = ys.length := by
  induction own with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem Pairs.push {xs ys : List Thing} {x y : Thing} (own : Pairs same xs ys) (last : same x y) :
    Pairs same (xs ++ [x]) (ys ++ [y]) := by
  induction own with
  | nil => exact .cons last .nil
  | cons first _ ih => exact .cons first ih

theorem Pairs.at {xs ys : List Thing} (own : Pairs same xs ys) (k : Nat) :
    (xs[k]? = none ∧ ys[k]? = none) ∨ ∃ x y, xs[k]? = some x ∧ ys[k]? = some y ∧ same x y := by
  induction own generalizing k with
  | nil => exact .inl ⟨rfl, rfl⟩
  | cons first _ ih =>
    cases k with
    | zero => exact .inr ⟨_, _, rfl, rfl, first⟩
    | succ k => simpa only [List.getElem?_cons_succ] using ih k

/-- One-to-one: what is held for the same stands at one place in both lists. -/
theorem Pairs.idxOf {xs ys : List Thing} {x y : Thing} (own : Pairs same xs ys)
    (one : ∀ x y y', same x y → same x y' → y = y')
      (other : ∀ x x' y, same x y → same x' y → x = x')
    (held : same x y) : xs.idxOf x = ys.idxOf y ∧ (x ∈ xs ↔ y ∈ ys) := by
  induction own with
  | nil => exact ⟨rfl, by simp⟩
  | @cons a b xs ys first _ ih =>
    have heads : a = x ↔ b = y :=
      ⟨fun h => one a b y first (h ▸ held), fun h => other a x b first (h ▸ held)⟩
    refine ⟨?_, by simp only [List.mem_cons, ih.2, eq_comm (a := x), eq_comm (a := y), heads]⟩
    simp only [List.idxOf_cons, ih.1]
    by_cases h : a = x
    · simp [h, heads.mp h]
    · have h' : ¬ b = y := fun e => h (heads.mpr e)
      simp [h, h']

theorem meet_pairs (one : ∀ x y y', same x y → same x y' → y = y')
    (other : ∀ x x' y, same x y → same x' y → x = x') {xs ys : List Thing} {ps qs : List Piece}
    (own : Pairs same xs ys) (alike : AllAlike same ps qs) : Pairs same (meet xs ps) (meet ys qs) :=
      by
  induction alike generalizing xs ys with
  | nil => exact own
  | cons first _ ih =>
    cases first with
    | byte => exact ih own
    | @thing x y held =>
      simp only [meet]
      by_cases h : x ∈ xs
      · rw [ite_eq_left h, ite_eq_left ((own.idxOf one other held).2.mp h)]
        exact ih own
      · rw [ite_eq_right h, ite_eq_right fun h' => h ((own.idxOf one other held).2.mpr h')]
        exact ih (own.push held)

theorem spell_pairs (one : ∀ x y y', same x y → same x y' → y = y')
    (other : ∀ x x' y, same x y → same x' y → x = x') {xs ys : List Thing} {ps qs : List Piece}
    (own : Pairs same xs ys) (alike : AllAlike same ps qs) :
    ps.flatMap (spell xs) = qs.flatMap (spell ys) := by
  induction alike with
  | nil => rfl
  | cons first _ ih =>
    simp only [List.flatMap_cons, ih]
    cases first with
    | byte => rfl
    | thing held => simp only [spell, (own.idxOf one other held).1]

theorem reach_pairs (one : ∀ x y y', same x y → same x y' → y = y')
    (other : ∀ x x' y, same x y → same x' y → x = x')
    (alike : ∀ x y, same x y → ∃ ps qs, describe x = some ps ∧ describe' y = some qs ∧
      AllAlike same ps qs) : {steps k : Nat} → {xs ys out : List Thing} →
        {all : List (List Piece)} →
    Pairs same xs ys → reach describe steps k xs = some (out, all) →
      ∃ out' all', reach describe' steps k ys = some (out', all') ∧ Pairs same out out' ∧
        ∀ zs zs', Pairs same zs zs' → all.flatMap (told zs) = all'.flatMap (told zs')
  | 0, _, _, _, _, _, _, h => by cases h
  | steps + 1, k, xs, ys, out, all, own, h => by
    simp only [reach] at h ⊢
    rcases own.at k with ⟨nx, ny⟩ | ⟨x, y, hx, hy, held⟩
    · simp only [nx] at h
      injection h with h
      injection h with ho ha
      subst ho ha
      exact ⟨ys, [], by simp only [ny], own, fun _ _ _ => rfl⟩
    · obtain ⟨ps, qs, hp, hq, each⟩ := alike x y held
      simp only [hx, hp] at h
      cases hr : reach describe steps (k + 1) (meet xs ps) with
      | none => simp only [hr, bind, Option.bind] at h; cases h
      | some pair =>
        obtain ⟨out₁, all₁⟩ := pair
        simp only [hr, bind, Option.bind, pure] at h
        injection h with h
        injection h with ho ha
        subst ho ha
        obtain ⟨out', all', hr', pairs, same_⟩ :=
          reach_pairs one other alike (meet_pairs one other own each) hr
        refine ⟨out', qs :: all', ?_, pairs, fun zs zs' both => ?_⟩
        · simp only [hy, hq, hr', bind, Option.bind, pure]
        · simp only [List.flatMap_cons, same_ zs zs' both, told, spell_pairs one other both each]

theorem listing_carries {f g : Nat} {things : List Thing} {bytes : List UInt8}
    (own : listing describe f = some (things, bytes)) (code : SameCode describe describe' f g) :
    ∃ things', listing describe' g = some (things', bytes) := by
  obtain ⟨same, held, one, other, alike⟩ := code
  simp only [listing] at own ⊢
  cases hr : reach describe (mostThings + 1) 0 [⟨.function, f⟩] with
  | none => simp only [hr, bind, Option.bind] at own; cases own
  | some pair =>
    obtain ⟨out, all⟩ := pair
    simp only [hr, bind, Option.bind, pure] at own
    split at own
    · rename_i fits
      injection own with own
      injection own with ho hb
      subst ho hb
      obtain ⟨out', all', hr', pairs, texts⟩ :=
        reach_pairs one other alike (.cons held .nil) hr
      have texts : (all.flatMap fun pieces => pieces.flatMap (spell out) ++ [0x02]) =
        all'.flatMap fun pieces => pieces.flatMap (spell out') ++ [0x02] := texts out out' pairs
      refine ⟨out', ?_⟩
      simp only [hr', bind, Option.bind, pure, ← texts]
      exact ite_eq_left fits
    · cases own

/-! ## A listing is read back -/

theorem small_byte {n : Nat} (small : n < 256) : n.toUInt8.toNat = n := by
  simp [Nat.toUInt8, Nat.mod_eq_of_lt small]

/-- No number's bytes begin another one's. -/
theorem short_apart (a : Nat) : ∀ (b : Nat) (xs ys : List UInt8),
    short a ++ xs = short b ++ ys → a = b ∧ xs = ys := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b xs ys h
    rw [short.eq_1 a, short.eq_1 b] at h
    split at h <;> split at h
    · rename_i ha hb
      injection h with h1 h2
      have := congrArg UInt8.toNat h1
      rw [small_byte (by omega), small_byte (by omega)] at this
      exact ⟨this, h2⟩
    · rename_i ha hb
      injection h with h1 _
      have := congrArg UInt8.toNat h1
      rw [small_byte (by omega), small_byte (by omega)] at this
      omega
    · rename_i ha hb
      injection h with h1 _
      have := congrArg UInt8.toNat h1
      rw [small_byte (by omega), small_byte (by omega)] at this
      omega
    · rename_i ha hb
      injection h with h1 h2
      have := congrArg UInt8.toNat h1
      rw [small_byte (by omega), small_byte (by omega)] at this
      obtain ⟨rest, tail⟩ := ih (a / 128) (by omega) _ _ _ h2
      exact ⟨by omega, tail⟩

theorem told_apart {xs ys : List Thing} : (ps qs : List Piece) → (rest rest' : List UInt8) →
    told xs ps ++ rest = told ys qs ++ rest' →
      AllAlike (fun x y => xs.idxOf x = ys.idxOf y) ps qs ∧ rest = rest'
  | [], [], rest, rest', h => ⟨.nil, by simpa [told] using h⟩
  | [], q :: qs, rest, rest', h => by cases q <;> simp [told, spell] at h
  | p :: ps, [], rest, rest', h => by cases p <;> simp [told, spell] at h
  | p :: ps, q :: qs, rest, rest', h => by
    simp only [told, List.flatMap_cons, List.append_assoc] at h
    cases p with
    | byte v =>
      cases q with
      | byte w =>
        simp only [spell, List.cons_append, List.nil_append] at h
        injection h with _ h
        injection h with hv h
        have h : told xs ps ++ rest = told ys qs ++ rest' := by
          simpa only [told, List.append_assoc, List.cons_append, List.nil_append] using h
        obtain ⟨all, tail⟩ := told_apart ps qs rest rest' h
        exact ⟨.cons (hv ▸ .byte v) all, tail⟩
      | thing y => simp [spell] at h
    | thing x =>
      cases q with
      | byte w => simp [spell] at h
      | thing y =>
        simp only [spell, List.cons_append] at h
        injection h with _ h
        obtain ⟨number, h⟩ := short_apart _ _ _ _ h
        have h : told xs ps ++ rest = told ys qs ++ rest' := by
          simpa only [told, List.append_assoc, List.cons_append, List.nil_append] using h
        obtain ⟨all, tail⟩ := told_apart ps qs rest rest' h
        exact ⟨.cons (.thing number) all, tail⟩

theorem all_apart {xs ys : List Thing} : (all all' : List (List Piece)) →
    all.flatMap (told xs) = all'.flatMap (told ys) → all.length = all'.length ∧
      ∀ (i : Nat) (ps qs : List Piece), all[i]? = some ps → all'[i]? = some qs →
        AllAlike (fun x y => xs.idxOf x = ys.idxOf y) ps qs
  | [], [], _ => ⟨rfl, fun i ps qs h _ => by cases h⟩
  | [], q :: _, h => by simp [told] at h
  | p :: _, [], h => by simp [told] at h
  | p :: all, q :: all', h => by
    simp only [List.flatMap_cons] at h
    obtain ⟨first, rest⟩ := told_apart p q _ _ h
    obtain ⟨long, each⟩ := all_apart all all' rest
    refine ⟨by simp [long], fun i ps qs hp hq => ?_⟩
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hp hq
      exact hp ▸ hq ▸ first
    | succ i => exact each i ps qs (by simpa using hp) (by simpa using hq)

theorem AllAlike.mono {other : Thing → Thing → Prop} {ps qs : List Piece}
    (own : AllAlike same ps qs)
    (more : ∀ x y, Piece.thing x ∈ ps → Piece.thing y ∈ qs → same x y → other x y) :
    AllAlike other ps qs := by
  induction own with
  | nil => exact .nil
  | cons first _ ih =>
    refine .cons ?_ (ih fun x y hx hy =>
      more x y (List.mem_cons_of_mem _ hx) (List.mem_cons_of_mem _ hy))
    cases first with
    | byte v => exact .byte v
    | thing held => exact .thing (more _ _ (List.mem_cons_self ..) (List.mem_cons_self ..) held)

theorem listing_parts {f : Nat} {things : List Thing} {bytes : List UInt8}
    (own : listing describe f = some (things, bytes)) :
    ∃ all, reach describe (mostThings + 1) 0 [⟨.function, f⟩] = some (things, all) ∧
      bytes = [0x63, 0x66, 0x31, 0x00] ++ all.flatMap (told things) := by
  simp only [listing] at own
  cases hr : reach describe (mostThings + 1) 0 [⟨.function, f⟩] with
  | none => simp only [hr, bind, Option.bind] at own; cases own
  | some pair =>
    obtain ⟨out, all⟩ := pair
    simp only [hr, bind, Option.bind, pure] at own
    split at own
    · injection own with own
      injection own with ho hb
      subst ho
      exact ⟨all, rfl, hb.symm⟩
    · cases own

/-- Functions with one listing: the things with equal numbers are the same, all the rest follows. -/
theorem listing_same {f g : Nat} {things things' : List Thing} {bytes : List UInt8}
    (own : listing describe f = some (things, bytes))
      (other : listing describe' g = some (things', bytes)) :
    SameCode describe describe' f g := by
  obtain ⟨all, hr, hb⟩ := listing_parts own
  obtain ⟨all', hr', hb'⟩ := listing_parts other
  rw [hb] at hb'
  obtain ⟨long, each⟩ := all_apart all all' (List.append_cancel_left hb')
  obtain ⟨⟨more, start⟩, nodup, size, says⟩ := reach_says (by simp) (by simp) hr
  obtain ⟨⟨more', start'⟩, nodup', size', says'⟩ := reach_says (by simp) (by simp) hr'
  refine ⟨fun x y => ∃ i : Nat, things[i]? = some x ∧ things'[i]? = some y,
    ⟨0, by simp [start], by simp [start']⟩,
    ?_, ?_, ?_⟩
  · rintro x y y' ⟨i, hx, hy⟩ ⟨j, hx', hy'⟩
    have : i = j := (nodup.getElem?_inj (List.getElem?_eq_some_iff.mp hx).1).mp (hx.trans hx'.symm)
    subst this
    exact Option.some.inj (hy.symm.trans hy')
  · rintro x x' y ⟨i, hx, hy⟩ ⟨j, hx', hy'⟩
    have : i = j := (nodup'.getElem?_inj (List.getElem?_eq_some_iff.mp hy).1).mp (hy.trans hy'.symm)
    subst this
    exact Option.some.inj (hx.symm.trans hx')
  · rintro x y ⟨i, hx, hy⟩
    have li := (List.getElem?_eq_some_iff.mp hx).1
    have lj := (List.getElem?_eq_some_iff.mp hy).1
    have ha : i < all.length := by omega
    have ha' : i < all'.length := by omega
    obtain ⟨x₀, hx₀, hd, known⟩ := says i all[i] (List.getElem?_eq_getElem ha)
    obtain ⟨y₀, hy₀, hd', known'⟩ := says' i all'[i] (List.getElem?_eq_getElem ha')
    rw [Nat.zero_add, hx] at hx₀
    rw [Nat.zero_add, hy] at hy₀
    cases hx₀
    cases hy₀
    refine ⟨all[i], all'[i], hd, hd', ?_⟩
    refine AllAlike.mono (each i _ _ (List.getElem?_eq_getElem ha)
      (List.getElem?_eq_getElem ha')) ?_
    intro a b hasA hasB numbers
    have inA := known a hasA
    have inB := known' b hasB
    refine ⟨things.idxOf a, ?_, ?_⟩
    · exact List.getElem?_eq_some_iff.mpr ⟨List.idxOf_lt_length_iff.mpr inA, List.getElem_idxOf _⟩
    · rw [numbers]
      exact List.getElem?_eq_some_iff.mpr ⟨List.idxOf_lt_length_iff.mpr inB, List.getElem_idxOf _⟩

end FvapiProof.Code
