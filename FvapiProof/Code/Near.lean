import Fvapi.Code.Near
import FvapiProof.Json.Access
import FvapiSelf.Code
import Std.Data.String.ToNat

/-! What an entry says is read back, the list of differences is complete, the entries stand in their
order (`FvapiSelf/Code.lean`). -/
namespace FvapiProof.Code

open Fvapi.Json (Value)
open Fvapi.Code

/-! ## Back from JSON -/

theorem get_object (members : List (String × Value)) (name : String) :
    (Value.object members).get? name = (members.find? (·.1 == name)).map (·.2) := by
  obtain ⟨sorted, equal, _, _, stable⟩ := FvapiProof.Json.object_law members
  rw [equal]
  simp only [Value.get?]
  rw [← List.head?_filter, ← List.head?_filter, stable]

theorem letter_read (own : Space) : ∃ letter, own.letter.toList = [letter] ∧ letter ≠ ' ' ∧
    Space.ofLetter letter = some own := by
  cases own <;> exact ⟨_, rfl, by decide, rfl⟩

theorem decimal_repr (n : Nat) : decimal? n.repr.toList = some n := by
  have digits : n.repr.toList.all Char.isDigit = true := by
    rw [Nat.toList_repr, List.all_eq_true]
    exact fun _ has => Nat.isDigit_of_mem_toDigits (by decide) (by decide) has
  rw [decimal?, ite_eq_left digits, String.ofList_toList, Nat.toNat?_repr]

theorem thing_read (own : Thing) : Thing.read own.text = some own := by
  obtain ⟨letter, is, -, read⟩ := letter_read own.space
  simp only [Thing.read, Thing.text, String.toList_append, is, List.singleton_append, read,
    decimal_repr, bind, Option.bind, pure]

theorem thing_whole (own : Thing) : ' ' ∉ own.text.toList := by
  obtain ⟨letter, is, apart, -⟩ := letter_read own.space
  simp only [Thing.text, String.toList_append, is, List.singleton_append, List.mem_cons, not_or]
  refine ⟨Ne.symm apart, fun has => ?_⟩
  rw [Nat.toList_repr] at has
  exact absurd (Nat.isDigit_of_mem_toDigits (by decide) (by decide) has) (by decide)

theorem things_read {things : List Thing} (some_ : things ≠ []) :
    readThings (thingsText things) = some things := by
  have split : ((thingsText things).split ' ').toList.map (·.copy) = things.map Thing.text := by
    have own := String.toList_split_intercalate (c := ' ') (l := things.map Thing.text) (by
      intro text has
      obtain ⟨own, -, rfl⟩ := List.mem_map.mp has
      exact thing_whole own)
    rw [ite_eq_right (by simpa using some_)] at own
    exact own
  simp only [readThings]
  rw [split]
  clear split some_
  induction things with
  | nil => rfl
  | cons first more ih =>
    rw [List.map_cons, List.mapM_cons, thing_read, ih]
    rfl

theorem maybe_find {α : Type} (own name : String) (of : α → Value) (value : Option α) :
    (maybe own of value).find? (·.1 == name) =
      if own == name then value.map fun value => (own, of value) else none := by
  cases value <;> simp only [maybe, List.find?_nil, List.find?_cons, Option.map_none,
    Option.map_some] <;>
    cases own == name <;> rfl

theorem or_none {α : Type} (value : Option α) : value.or none = value := by cases value <;> rfl

theorem optional_is {α : Type} {v : Value} {name : String} {read : Value → Option α}
    {of : α → Value}
    (value : Option α) (at_ : v.get? name = value.map of) (back : ∀ one, read (of one) = some one) :
    optional? v name read = some value := by
  simp only [optional?, at_]
  cases value with
  | none => rfl
  | some one => simp only [Option.map_some, back]

theorem known_read {own : Known} (some_ : own.things ≠ []) : Known.read own.value = some own := by
  obtain ⟨name, fingerprint, things⟩ := own
  have members : ∀ key, (Known.value ⟨name, fingerprint, things⟩).get? key =
      ((maybe "name" Value.str name ++ [("fingerprint", Value.str fingerprint),
        ("things", Value.str (thingsText things))]).find? (·.1 == key)).map (·.2) := get_object _
  have h1 : optional? (Known.value ⟨name, fingerprint, things⟩) "name" Value.text? = some name := by
    refine optional_is (of := Value.str) name ?_ fun _ => rfl
    rw [members, List.find?_append, maybe_find]
    cases name <;> rfl
  have h2 : (Known.value ⟨name, fingerprint, things⟩).get? "fingerprint" =
    some (.str fingerprint) := by
    rw [members, List.find?_append, maybe_find]
    rfl
  have h3 : (Known.value ⟨name, fingerprint, things⟩).get? "things" =
      some (.str (thingsText things)) := by
    rw [members, List.find?_append, maybe_find]
    rfl
  simp only [Known.read, h1, h2, h3, Option.bind_some, Value.text?, things_read some_, bind, pure]

theorem all_read : (all : List Known) → (∀ own ∈ all, own.things ≠ []) →
    (all.map Known.value).mapM Known.read = some all
  | [], _ => rfl
  | first :: more, some_ => by
    rw [List.map_cons, List.mapM_cons, known_read (some_ first (List.mem_cons_self ..)),
      all_read more fun one has => some_ one (List.mem_cons_of_mem _ has)]
    rfl

theorem returns : FvapiSelf.Code.Returns := by
  intro code some_
  obtain ⟨⟨imports, segments, data, start, callCtors, applyDataRelocs, initializer⟩, functions⟩ :=
    code
  generalize whole : Code.value ⟨⟨imports, segments, data, start, callCtors, applyDataRelocs,
    initializer⟩, functions⟩ = v
  have members : ∀ key, v.get? key = ((([("imports", nat imports)] ++
    maybe "segments" Value.str segments ++
      [("data_bytes", nat data)] ++ maybe "start" nat start ++ maybe "call_ctors" nat callCtors ++
      maybe "apply_data_relocs" nat applyDataRelocs ++ maybe "initialize" nat initializer) ++
      [("functions", Value.arr (functions.map Known.value))]).find? (·.1 == key)).map (·.2) :=
    whole ▸ get_object _
  have number : ∀ n : Nat, Value.nat? (nat n) = some n := fun _ => rfl
  have h1 : v.get? "imports" = some (nat imports) := by
    simp only [members, List.find?_append, maybe_find]; rfl
  have h2 : optional? v "segments" Value.text? = some segments := by
    refine optional_is (of := Value.str) segments ?_ fun _ => rfl
    simp only [members, List.find?_append, maybe_find]
    cases segments <;> rfl
  have h3 : v.get? "data_bytes" = some (nat data) := by
    simp only [members, List.find?_append, maybe_find]; rfl
  have h4 : optional? v "start" Value.nat? = some start := by
    refine optional_is (of := nat) start ?_ number
    simp only [members, List.find?_append, maybe_find]
    cases start <;> rfl
  have h5 : optional? v "call_ctors" Value.nat? = some callCtors := by
    refine optional_is (of := nat) callCtors ?_ number
    simp only [members, List.find?_append, maybe_find]
    cases callCtors <;> rfl
  have h6 : optional? v "apply_data_relocs" Value.nat? = some applyDataRelocs := by
    refine optional_is (of := nat) applyDataRelocs ?_ number
    simp only [members, List.find?_append, maybe_find]
    cases applyDataRelocs <;> rfl
  have h7 : optional? v "initialize" Value.nat? = some initializer := by
    refine optional_is (of := nat) initializer ?_ number
    simp only [members, List.find?_append, maybe_find]
    cases initializer <;> rfl
  have h8 : v.get? "functions" = some (.arr (functions.map Known.value)) := by
    simp only [members, List.find?_append, maybe_find]; rfl
  simp only [Code.read, h1, h2, h3, h4, h5, h6, h7, h8, Option.bind_some, number,
    all_read functions some_, bind, pure]

/-! ## As JSON -/

theorem letter_same (own : Space) : own.letter = FvapiSpec.Near.letter own := by cases own <;> rfl

theorem packed_same (things : List Thing) : thingsText things = FvapiSpec.Near.packed things := by
  have each : Thing.text = fun one => FvapiSpec.Near.letter one.space ++ one.index.repr := by
    funext one
    rw [Thing.text, letter_same]
  rw [thingsText, each]
  rfl

theorem known_same (own : Known) : own.value = FvapiSpec.Near.functionRecord own := by
  obtain ⟨name, fingerprint, things⟩ := own
  cases name <;> simp [Known.value, FvapiSpec.Near.functionRecord, FvapiSpec.Near.record, maybe,
    packed_same]

theorem writes : FvapiSelf.Code.Writes := by
  intro code
  obtain ⟨⟨imports, segments, data, start, callCtors, applyDataRelocs, initializer⟩, functions⟩ :=
    code
  have all : functions.map Known.value = functions.map FvapiSpec.Near.functionRecord :=
    List.map_congr_left fun own _ => known_same own
  cases segments <;> cases start <;> cases callCtors <;> cases applyDataRelocs <;>
    cases initializer <;> simp [Code.value, Numbers.members, FvapiSpec.Near.codeRecord,
      FvapiSpec.Near.record, maybe, nat, FvapiSpec.Near.number, all]

/-! ## Differences -/

open FvapiSpec.Near (Earlier LinedUp isDefined)

theorem word_same (own : Space) : own.word = FvapiSpec.Near.word own := by cases own <;> rfl

theorem unlike_nil {b : List (String × Option String)} : unlike [] b = [] := rfl

theorem unlike_cons {what other : String} {a b : Option String}
    {as bs : List (String × Option String)} :
    unlike ((what, a) :: as) ((other, b) :: bs) =
      (if a = b then [] else [⟨what, a, b⟩]) ++ unlike as bs := by
  simp only [unlike, List.zip_cons_cons, List.filterMap_cons]
  split
  · rename_i h
    split at h
    · rename_i same
      simp [same]
    · cases h
  · rename_i h
    split at h
    · cases h
    · rename_i apart
      injection h with h
      simp [apart, h]

/-- The numbers that are not the same, each at its place. -/
def unlikeAt : List (Nat × Nat) → List (String × Option String) → List (String × Option String) →
    List ((Nat × Nat) × Difference)
  | place :: places, (what, a) :: as, (_, b) :: bs =>
    (if a = b then [] else [(place, ⟨what, a, b⟩)]) ++ unlikeAt places as bs
  | _, _, _ => []

theorem unlikeAt_map : (places : List (Nat × Nat)) → (as bs : List (String × Option String)) →
    places.length = as.length → as.length = bs.length →
    (unlikeAt places as bs).map (·.2) = unlike as bs
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, h, _ => by cases h
  | _ :: _, [], _, h, _ => by cases h
  | _ :: _, _ :: _, [], _, h => by cases h
  | _ :: places, (_, _) :: as, (_, _) :: bs, h, h' => by
    rw [unlikeAt, unlike_cons, List.map_append,
      unlikeAt_map places as bs (Nat.succ.inj h) (Nat.succ.inj h')]
    split <;> rfl

theorem unlikeAt_places : (places : List (Nat × Nat)) →
    (as bs : List (String × Option String)) →
    ((unlikeAt places as bs).map (·.1)).Sublist places
  | [], _, _ => by simp [unlikeAt]
  | _ :: _, [], _ => by simp [unlikeAt]
  | _ :: _, _ :: _, [] => by simp [unlikeAt]
  | place :: places, (_, a) :: as, (_, b) :: bs => by
    have ih := unlikeAt_places places as bs
    rw [unlikeAt, List.map_append]
    split
    · exact ih.cons place
    · exact ih.cons_cons place

theorem unlikeAt_append {places' : List (Nat × Nat)} {as' bs' : List (String × Option String)} :
    (places : List (Nat × Nat)) → (as bs : List (String × Option String)) →
    places.length = as.length → as.length = bs.length →
    unlikeAt (places ++ places') (as ++ as') (bs ++ bs') =
      unlikeAt places as bs ++ unlikeAt places' as' bs'
  | [], [], [], _, _ => rfl
  | [], _ :: _, _, h, _ => by cases h
  | [], [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h, _ => by cases h
  | _ :: _, _ :: _, [], _, h => by cases h
  | _ :: places, (_, _) :: as, (_, _) :: bs, h, h' => by
    simp only [List.cons_append, unlikeAt,
      unlikeAt_append places as bs (Nat.succ.inj h) (Nat.succ.inj h'), List.append_assoc]

theorem unlikeAt_one {place place' : Nat × Nat} {one : Difference} {what : String}
    {a b : Option String} :
    (place, one) ∈ (if a = b then [] else [(place', (⟨what, a, b⟩ : Difference))]) ↔
      (place = place' ∧ one = ⟨what, a, b⟩) ∧ one.proven ≠ one.own := by
  split
  · rename_i same
    constructor
    · intro h; cases h
    · rintro ⟨⟨-, rfl⟩, apart⟩; exact absurd same apart
  · rename_i apart
    rw [List.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨⟨rfl, rfl⟩, apart⟩
    · exact And.left

/-- The facts of things from number `k` on. -/
def factsFrom (own : Numbers) (k : Nat) (things : List Thing) : List (String × Option String) :=
  (things.zipIdx k).flatMap fun (thing, k) => thing.facts own.imports k

theorem facts_cons (own : Numbers) (k : Nat) (first : Thing) (more : List Thing) :
    factsFrom own k (first :: more) = first.facts own.imports k ++ factsFrom own (k + 1) more := by
  simp [factsFrom, List.zipIdx_cons]

/-- Their places. -/
def placesFrom (own : Numbers) : (k : Nat) → List Thing → List (Nat × Nat)
  | _, [] => []
  | k, first :: more =>
    (k, 0) :: ((if isDefined own first then [(k, 1)] else []) ++ placesFrom own (k + 1) more)

theorem defined_is (own : Numbers) (a : Thing) :
    (a.space = .function && own.imports ≤ a.index : Bool) = isDefined own a := rfl

theorem places_facts (own : Numbers) : (things : List Thing) → (k : Nat) →
    (placesFrom own k things).length = (factsFrom own k things).length
  | [], _ => rfl
  | first :: more, k => by
    rw [facts_cons, List.length_append, ← places_facts own more (k + 1)]
    simp only [placesFrom, Thing.facts, defined_is, List.length_cons, List.length_append]
    by_cases own_ : isDefined own first = true
    · simp only [own_, ite_true, List.length_cons, List.length_nil]; omega
    · simp only [own_, Bool.false_eq_true, ite_false, List.length_nil]; omega

theorem places_between (own : Numbers) : (things : List Thing) → (k : Nat) →
    ∀ place ∈ placesFrom own k things, k ≤ place.1 ∧ place.1 < k + things.length
  | [], _, _, h => by cases h
  | first :: more, k, place, h => by
    have ih := places_between own more (k + 1) place
    simp only [placesFrom, List.mem_cons, List.mem_append] at h
    simp only [List.length_cons]
    rcases h with rfl | h | h
    · exact ⟨Nat.le_refl k, by simp only; omega⟩
    · split at h
      · rw [List.mem_singleton.mp h]
        exact ⟨Nat.le_refl k, by simp only; omega⟩
      · cases h
    · have := ih h
      omega

theorem places_ascend (own : Numbers) : (things : List Thing) → (k : Nat) →
    (placesFrom own k things).Pairwise Earlier
  | [], _ => .nil
  | first :: more, k => by
    have later : ∀ place ∈ placesFrom own (k + 1) more, k < place.1 :=
      fun place h => (places_between own more (k + 1) place h).1
    rw [placesFrom, List.pairwise_cons, List.pairwise_append]
    refine ⟨?_, ?_, places_ascend own more (k + 1), ?_⟩
    · intro place h
      rcases List.mem_append.mp h with h | h
      · split at h
        · rw [List.mem_singleton.mp h]
          exact .inr ⟨rfl, Nat.zero_lt_one⟩
        · cases h
      · exact .inl (later place h)
    · split
      · exact List.pairwise_singleton _ _
      · exact .nil
    · intro place h place' h'
      split at h
      · rw [List.mem_singleton.mp h]
        exact .inl (later place' h')
      · cases h

/-- A number that two lined up lists name, at its place, things counted from `k`. -/
def At (proven own : Numbers) (theirs ours : List Thing) (k : Nat) (place : Nat × Nat)
    (one : Difference) : Prop :=
  ∃ (j : Nat) (a b : Thing), theirs[j]? = some a ∧ ours[j]? = some b ∧
    ((place = (k + j, 0) ∧ one = ⟨s!"{FvapiSpec.Near.word a.space} {k + j} index",
        some a.index.repr, some b.index.repr⟩) ∨
      isDefined proven a = true ∧ place = (k + j, 1) ∧
        one = ⟨s!"function {k + j} defined index", some (a.index - proven.imports).repr,
          some (b.index - own.imports).repr⟩)

theorem lined_cons {proven own : Numbers} {a b : Thing} {theirs ours : List Thing}
    (h : LinedUp proven (a :: theirs) own (b :: ours)) :
    a.space = b.space ∧ isDefined proven a = isDefined own b ∧ LinedUp proven theirs own ours := by
  have lined : (a.space, isDefined proven a) = (b.space, isDefined own b) ∧
      LinedUp proven theirs own ours := by
    simpa [LinedUp] using h
  exact ⟨congrArg Prod.fst lined.1, congrArg Prod.snd lined.1, lined.2⟩

theorem facts_lined {proven own : Numbers} : (theirs ours : List Thing) → (k : Nat) →
    LinedUp proven theirs own ours →
    (factsFrom proven k theirs).length = (factsFrom own k ours).length
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | a :: theirs, b :: ours, k, h => by
    obtain ⟨-, defs, rest⟩ := lined_cons h
    rw [facts_cons, facts_cons, List.length_append, List.length_append,
      facts_lined theirs ours (k + 1) rest]
    simp only [Thing.facts, defined_is, List.length_cons]
    by_cases own_ : isDefined own b = true
    · simp only [defs.trans own_, own_, ite_true, List.length_cons, List.length_nil]
    · have no : isDefined own b = false := by simpa using own_
      simp only [defs.trans no, no, Bool.false_eq_true, ite_false, List.length_nil]

theorem things_unlike {proven own : Numbers} (place : Nat × Nat) (one : Difference) :
    (theirs ours : List Thing) → (k : Nat) → LinedUp proven theirs own ours →
    ((place, one) ∈ unlikeAt (placesFrom proven k theirs) (factsFrom proven k theirs)
        (factsFrom own k ours) ↔
      At proven own theirs ours k place one ∧ one.proven ≠ one.own)
  | [], [], k, _ => by
    constructor
    · intro h; cases h
    · rintro ⟨⟨j, a, b, h, -⟩, -⟩
      cases h
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | a :: theirs, b :: ours, k, h => by
    obtain ⟨spaces, defs, rest⟩ := lined_cons h
    have ih := things_unlike place one theirs ours (k + 1) rest
    have later : At proven own (a :: theirs) (b :: ours) k place one ↔
        ((place = (k, 0) ∧ one = ⟨s!"{FvapiSpec.Near.word a.space} {k} index", some a.index.repr,
            some b.index.repr⟩) ∨
          isDefined proven a = true ∧ place = (k, 1) ∧
            one = ⟨s!"function {k} defined index", some (a.index - proven.imports).repr,
              some (b.index - own.imports).repr⟩) ∨
          At proven own theirs ours (k + 1) place one := by
      constructor
      · rintro ⟨j, x, y, hx, hy, what⟩
        cases j with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hx hy
          subst hx hy
          exact .inl what
        | succ j =>
          simp only [List.getElem?_cons_succ] at hx hy
          refine .inr ⟨j, x, y, hx, hy, ?_⟩
          rw [show k + 1 + j = k + (j + 1) by omega]
          exact what
      · rintro (what | ⟨j, x, y, hx, hy, what⟩)
        · exact ⟨0, a, b, rfl, rfl, what⟩
        · refine ⟨j + 1, x, y, hx, hy, ?_⟩
          rw [show k + (j + 1) = k + 1 + j by omega]
          exact what
    rw [facts_cons, facts_cons, later]
    simp only [Thing.facts, defined_is, word_same, placesFrom]
    simp only [← defs]
    simp only [← spaces]
    by_cases own_ : isDefined proven a = true
    · simp only [own_, ite_true, List.cons_append, List.nil_append, unlikeAt, List.mem_append,
        unlikeAt_one, ih, true_and, or_and_right, or_assoc]
    · have no : isDefined proven a = false := by simpa using own_
      simp only [no, Bool.false_eq_true, ite_false, List.cons_append, List.nil_append, unlikeAt,
        List.mem_append, unlikeAt_one, ih, false_and, or_false, or_and_right]

/-- The places of the modules' own numbers behind so many things. -/
def modulePlaces (n : Nat) : List (Nat × Nat) :=
  [(n, 0), (n, 1), (n, 2), (n, 3), (n, 4), (n, 5), (n, 6)]

theorem modulePlaces_ascend (n : Nat) : (modulePlaces n).Pairwise Earlier := by
  simp [modulePlaces, Earlier]

theorem modules_unlike (proven own : Numbers) (n : Nat) (place : Nat × Nat) (one : Difference) :
    (place, one) ∈ unlikeAt (modulePlaces n) proven.facts own.facts ↔
      ((place = (n, 0) ∧ one = ⟨"imported functions", some proven.imports.repr,
          some own.imports.repr⟩) ∨
        (place = (n, 1) ∧ one = ⟨"data segments", proven.segments, own.segments⟩) ∨
        (place = (n, 2) ∧ one = ⟨"data bytes", some proven.data.repr, some own.data.repr⟩) ∨
        (place = (n, 3) ∧ one = ⟨"start function", proven.start.map Nat.repr,
          own.start.map Nat.repr⟩) ∨
        (place = (n, 4) ∧ one = ⟨"export __wasm_call_ctors", proven.callCtors.map Nat.repr,
          own.callCtors.map Nat.repr⟩) ∨
        (place = (n, 5) ∧ one = ⟨"export __wasm_apply_data_relocs",
          proven.applyDataRelocs.map Nat.repr, own.applyDataRelocs.map Nat.repr⟩) ∨
        (place = (n, 6) ∧ one = ⟨"export _initialize", proven.initializer.map Nat.repr,
          own.initializer.map Nat.repr⟩)) ∧ one.proven ≠ one.own := by
  simp only [Numbers.facts, modulePlaces, unlikeAt, List.mem_append, unlikeAt_one,
    List.not_mem_nil, or_false, or_and_right]

theorem number_at {proven own : Numbers} {theirs ours : List Thing} {place : Nat × Nat}
    {what : String} {a b : Option String} :
    FvapiSpec.Near.Number proven theirs own ours place what a b ↔
      At proven own theirs ours 0 place ⟨what, a, b⟩ ∨
      ((place = (theirs.length, 0) ∧ (⟨what, a, b⟩ : Difference) = ⟨"imported functions",
          some proven.imports.repr, some own.imports.repr⟩) ∨
        (place = (theirs.length, 1) ∧
          (⟨what, a, b⟩ : Difference) = ⟨"data segments", proven.segments, own.segments⟩) ∨
        (place = (theirs.length, 2) ∧
          (⟨what, a, b⟩ : Difference) = ⟨"data bytes", some proven.data.repr,
            some own.data.repr⟩) ∨
        (place = (theirs.length, 3) ∧
          (⟨what, a, b⟩ : Difference) = ⟨"start function", proven.start.map Nat.repr,
            own.start.map Nat.repr⟩) ∨
        (place = (theirs.length, 4) ∧
          (⟨what, a, b⟩ : Difference) = ⟨"export __wasm_call_ctors",
            proven.callCtors.map Nat.repr, own.callCtors.map Nat.repr⟩) ∨
        (place = (theirs.length, 5) ∧
          (⟨what, a, b⟩ : Difference) = ⟨"export __wasm_apply_data_relocs",
            proven.applyDataRelocs.map Nat.repr, own.applyDataRelocs.map Nat.repr⟩) ∨
        (place = (theirs.length, 6) ∧
          (⟨what, a, b⟩ : Difference) = ⟨"export _initialize", proven.initializer.map Nat.repr,
            own.initializer.map Nat.repr⟩)) := by
  constructor
  · intro h
    cases h with
    | thing ha hb => exact .inl ⟨_, _, _, ha, hb, .inl (by rw [Nat.zero_add]; exact ⟨rfl, rfl⟩)⟩
    | defined ha hb own_ =>
      exact .inl ⟨_, _, _, ha, hb, .inr ⟨own_, by rw [Nat.zero_add]; exact ⟨rfl, rfl⟩⟩⟩
    | imports => exact .inr (.inl ⟨rfl, rfl⟩)
    | segments => exact .inr (.inr (.inl ⟨rfl, rfl⟩))
    | data => exact .inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))
    | start => exact .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))
    | callCtors => exact .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))))
    | applyDataRelocs => exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))))
    | initializer => exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩))))))
  · rintro (⟨j, x, y, hx, hy, what⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ |
      ⟨rfl, h⟩ | ⟨rfl, h⟩)
    · rw [Nat.zero_add] at what
      rcases what with ⟨rfl, h⟩ | ⟨own_, rfl, h⟩
      · cases h; exact .thing hx hy
      · cases h; exact .defined hx hy own_
    · cases h; exact .imports
    · cases h; exact .segments
    · cases h; exact .data
    · cases h; exact .start
    · cases h; exact .callCtors
    · cases h; exact .applyDataRelocs
    · cases h; exact .initializer

theorem differs : FvapiSelf.Code.Differs := by
  intro proven own theirs ours lined
  have h : (placesFrom proven 0 theirs).length = (factsFrom proven 0 theirs).length :=
    places_facts proven theirs 0
  have h' := facts_lined theirs ours 0 lined
  refine ⟨unlikeAt (placesFrom proven 0 theirs ++ modulePlaces theirs.length)
    (factsFrom proven 0 theirs ++ proven.facts) (factsFrom own 0 ours ++ own.facts), ?_, ?_, ?_⟩
  · rw [unlikeAt_append _ _ _ h h', List.map_append, unlikeAt_map _ _ _ h h',
      unlikeAt_map (modulePlaces theirs.length) proven.facts own.facts rfl rfl]
    rfl
  · refine List.pairwise_map.mp ((List.pairwise_append.mpr ⟨places_ascend proven theirs 0,
      modulePlaces_ascend _, fun place h place' h' => .inl ?_⟩).sublist
        (unlikeAt_places _ _ _))
    have := (places_between proven theirs 0 place h).2
    have : place'.1 = theirs.length := by
      simp only [modulePlaces, List.mem_cons, List.not_mem_nil, or_false] at h'
      rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    omega
  · intro place one
    rw [unlikeAt_append _ _ _ h h', List.mem_append, things_unlike place one theirs ours 0 lined,
      modules_unlike, ← or_and_right, number_at]

/-! ## The nearest entry -/

theorem held_is (all : List Own) (key : String) :
    (byFingerprint all).getD key [] = all.filter (·.known.fingerprint == key) := by
  induction all with
  | nil => simp [byFingerprint]
  | cons one more ih =>
    simp only [byFingerprint, List.foldr_cons] at ih ⊢
    rw [Std.HashMap.getD_alter, List.filter_cons]
    by_cases here : one.known.fingerprint == key
    · have same := eq_of_beq here
      subst same
      simp only [beq_self_eq_true, ite_true, Option.getD_some, List.cons.injEq, true_and]
      rw [← ih, Std.HashMap.getD_eq_getD_getElem?]
    · simp only [here, Bool.false_eq_true, ite_false, ih]

theorem lined_same (proven own : Numbers) (theirs ours : List Thing) :
    linedUp proven theirs own ours = decide (FvapiSpec.Near.LinedUp proven theirs own ours) := by
  simp only [linedUp, defined_is, FvapiSpec.Near.LinedUp]
  exact Bool.eq_iff_iff.mpr (beq_iff_eq.trans decide_eq_true_iff.symm)

theorem pairs_same (numbers : Numbers) (own : List Own) (code : Code) :
    pairs numbers (byFingerprint own) code = FvapiSpec.Near.pairs numbers own code := by
  simp only [pairs, FvapiSpec.Near.pairs, held_is, List.filter_filter, lined_same]
  congr 1
  refine List.map_congr_left fun proven _ => ?_
  congr 1
  refine List.filter_congr fun one _ => ?_
  simp only [FvapiSpec.Near.holds, Bool.and_comm]

/-- How long the listing with this fingerprint is, by the pairs. -/
def bytesIn (found : List (Known × List Own)) (text : String) : Nat :=
  ((found.find? (·.1.fingerprint == text)).bind (·.2.head?)).elim 0 (·.bytes)

theorem common_from : (found : List (Known × List Own)) → (seen : List String) →
    common seen found = ((((found.map (·.1.fingerprint)).filter fun text =>
      !seen.contains text).eraseDups).map
      (bytesIn found)).sum
  | [], _ => rfl
  | (proven, own) :: more, seen => by
    have other : ∀ text, text ≠ proven.fingerprint →
        bytesIn ((proven, own) :: more) text = bytesIn more text := by
      intro text apart
      have : (proven.fingerprint == text) = false := beq_eq_false_iff_ne.mpr (Ne.symm apart)
      simp only [bytesIn, List.find?_cons, this]
    unfold common
    by_cases has : seen.contains proven.fingerprint
    · rw [ite_eq_left has, common_from more seen]
      simp only [List.map_cons, List.filter_cons, has, Bool.not_true, Bool.false_eq_true, ite_false]
      congr 1
      refine List.map_congr_left fun text there => (other text ?_).symm
      rintro rfl
      have there := List.mem_eraseDups.mp there
      have := (List.mem_filter.mp there).2
      simp only [has, Bool.not_true, Bool.false_eq_true] at this
    · have no : seen.contains proven.fingerprint = false := by simpa using has
      rw [ite_eq_right has, common_from more (proven.fingerprint :: seen)]
      simp only [List.map_cons, List.filter_cons, no, Bool.not_false, ite_true, List.eraseDups_cons,
        List.sum_cons]
      congr 1
      · simp only [bytesIn, List.find?_cons, beq_self_eq_true, Option.bind_some]
        cases own.head? <;> rfl
      · rw [List.filter_filter]
        have same : ((more.map (·.1.fingerprint)).filter fun text =>
            !(proven.fingerprint :: seen).contains text) =
              (more.map (·.1.fingerprint)).filter fun text =>
              (!(text == proven.fingerprint)) && !seen.contains text := by
          refine List.filter_congr fun text _ => ?_
          simp only [List.contains_cons, Bool.not_or]
        rw [same]
        congr 1
        refine List.map_congr_left fun text there => (other text ?_).symm
        have there := (List.mem_filter.mp (List.mem_eraseDups.mp there)).2
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at there
        exact there.1

theorem common_same (found : List (Known × List Own)) :
    common [] found = FvapiSpec.Near.common found := by
  have all : (found.map (·.1.fingerprint)).filter (fun text => !([] : List String).contains text) =
      found.map (·.1.fingerprint) := List.filter_eq_self.mpr fun _ _ => rfl
  rw [common_from, all]
  rfl

/-- An entry's pairs keep both orders. -/
theorem places_same {numbers : Numbers} {own : List Own} {entries : List Candidate} {one : Match}
    (ascend : FvapiSpec.Near.Ascending (own.map (·.known)))
    (has : ∃ entry, entry ∈ entries ∧ FvapiSpec.Near.matched numbers own entry = some one)
    (ascend' : FvapiSpec.Near.Ascending one.candidate.code.functions) :
    (FvapiSpec.Near.places one.pairs).Pairwise Earlier := by
  obtain ⟨entry, -, is⟩ := has
  simp only [FvapiSpec.Near.matched] at is
  split at is
  · cases is
  · injection is with is
    subst is
    simp only [FvapiSpec.Near.places, FvapiSpec.Near.pairs] at ascend' ⊢
    rw [List.pairwise_flatMap]
    refine ⟨?_, ?_⟩
    · rintro ⟨proven, ours⟩ there
      obtain ⟨other, -, same⟩ := List.mem_map.mp (List.mem_filter.mp there).1
      injection same with _ same
      subst same
      rw [List.pairwise_map]
      refine ((List.pairwise_map.mp ascend).filter _).imp ?_
      exact fun h => .inr ⟨rfl, h⟩
    · refine List.Pairwise.filter _ (List.pairwise_map.mpr (List.Pairwise.imp ?_ ascend'))
      intro proven proven' h x hx y hy
      obtain ⟨_, -, rfl⟩ := List.mem_map.mp hx
      obtain ⟨_, -, rfl⟩ := List.mem_map.mp hy
      exact .inl h

theorem before_is (a b : Match) : a.before b = true ↔ FvapiSpec.Near.Before a b := by
  simp only [Match.before, FvapiSpec.Near.Before, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq,
    beq_iff_eq]

theorem nearest : FvapiSelf.Code.Nearest := by
  intro numbers own entries
  have same : (entries.filterMap fun entry =>
      let found := pairs numbers (byFingerprint own) entry.code
      if found.isEmpty then none else
        some ⟨entry, found, common [] found, apart numbers entry.code found⟩) =
      entries.filterMap (FvapiSpec.Near.matched numbers own) := by
    congr 1
    funext entry
    simp only [FvapiSpec.Near.matched, pairs_same, common_same]
    rfl
  have perm : (Fvapi.Code.nearest numbers own entries).Perm
      (entries.filterMap (FvapiSpec.Near.matched numbers own)) := by
    rw [← same]
    exact List.mergeSort_perm _ _
  refine ⟨perm, ?_, fun ascend one has ascend' =>
    places_same ascend (List.mem_filterMap.mp (perm.mem_iff.mp has)) ascend'⟩
  · refine (List.pairwise_mergeSort (le := Match.before) ?_ ?_ _).imp fun h => (before_is _ _).mp h
    · intro a b c ab bc
      rw [before_is] at ab bc ⊢
      simp only [FvapiSpec.Near.Before] at ab bc ⊢
      rcases ab with ab | ⟨ab, h⟩ <;> rcases bc with bc | ⟨bc, h'⟩
      · exact .inl (by omega)
      · exact .inl (by omega)
      · exact .inl (by omega)
      · refine .inr ⟨by omega, ?_⟩
        rcases h with h | ⟨h, le⟩ <;> rcases h' with h' | ⟨h', le'⟩
        · exact .inl (by omega)
        · exact .inl (by omega)
        · exact .inl (by omega)
        · exact .inr ⟨by omega, String.le_trans le le'⟩
    · intro a b
      simp only [Bool.or_eq_true, before_is, FvapiSpec.Near.Before]
      rcases Nat.lt_trichotomy a.common b.common with h | h | h
      · exact .inr (.inl h)
      · rcases Nat.lt_trichotomy a.apart b.apart with h' | h' | h'
        · exact .inl (.inr ⟨h, .inl h'⟩)
        · rcases String.le_total a.candidate.id b.candidate.id with le | le
          · exact .inl (.inr ⟨h, .inr ⟨h', le⟩⟩)
          · exact .inr (.inr ⟨h.symm, .inr ⟨h'.symm, le⟩⟩)
        · exact .inr (.inr ⟨h.symm, .inl h'⟩)
      · exact .inl (.inl h)

end FvapiProof.Code
