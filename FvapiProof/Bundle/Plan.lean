import FvapiSelf.Bundle

/-! The unpacking plan on a disk. -/
namespace FvapiProof.Bundle

open Fvapi.Bundle
open FvapiSpec.Bundle (Disk Proper Segment Apart lower names)

/-! Ways as letters. -/

theorem letters (path : String) : (way path).map String.toList = names path := by
  rw [way, List.map_map, show String.toList ∘ String.ofList = id from
    funext fun _ => String.toList_ofList, List.map_id]
  rfl

theorem letters_inj {one other : List String}
    (same : one.map String.toList = other.map String.toList) : one = other := by
  have back : ∀ list : List String, (list.map String.toList).map String.ofList = list := by
    intro list
    rw [List.map_map, show String.ofList ∘ String.toList = id from
      funext fun _ => String.ofList_toList, List.map_id]
  rw [← back one, same, back other]

def small (way : List String) : List (List Char) := way.map fun name => lower name.toList

theorem small_letters (way : List String) : small way = (way.map String.toList).map lower := by
  rw [List.map_map]; rfl

theorem small_length {one other : List String} (same : small one = small other) :
    one.length = other.length := by
  have := congrArg List.length same
  rwa [small, small, List.length_map, List.length_map] at this

/-- Two ways that differ in case alone are one + end before their paths part. -/
theorem apart_ways {first second one other : List (List Char)} (apart : Apart first second)
    (here : one <+: first) (there : other <+: second) (same : one.map lower = other.map lower) :
    one = other ∧ one.length < first.length ∧ other.length < second.length := by
  obtain ⟨way, a, b, rest, more, rfl, rfl, differ⟩ := apart
  have long : other.length = one.length := by
    have := congrArg List.length same
    rw [List.length_map, List.length_map] at this
    exact this.symm
  have cut := List.prefix_iff_eq_take.mp here
  have cut_ := List.prefix_iff_eq_take.mp there
  rw [long] at cut_
  by_cases within : one.length ≤ way.length
  · rw [List.take_append_of_le_length within] at cut cut_
    refine ⟨cut.trans cut_.symm, ?_, ?_⟩
    · rw [List.length_append, List.length_cons]; omega
    · rw [long, List.length_append, List.length_cons]; omega
  · exfalso
    obtain ⟨beyond, sum⟩ : ∃ beyond, one.length - way.length = beyond + 1 :=
      ⟨one.length - way.length - 1, by omega⟩
    rw [List.take_append, List.take_of_length_le (by omega), sum, List.take_succ_cons] at cut cut_
    rw [cut, cut_, List.map_append, List.map_append, List.map_cons, List.map_cons] at same
    exact differ (List.cons.inj (List.append_cancel_left same)).1

/-- Two files of a content have one path or part somewhere. -/
theorem either {content : Content} (proper : Proper content) {first second : File}
    (here : first ∈ content) (there : second ∈ content) :
    way first.path = way second.path ∨ Apart (names first.path) (names second.path) := by
  have each : ∀ ⦃one⦄, one ∈ content.map (fun file => names file.path) →
      ∀ ⦃other⦄, other ∈ content.map (fun file => names file.path) →
        one = other ∨ Apart one other := by
    have flip : (content.map fun file => names file.path).Pairwise
        (flip fun one other => one = other ∨ Apart one other) :=
      proper.apart.imp fun ⟨way, a, b, rest, more, h, h_, differ⟩ =>
        .inr ⟨way, b, a, more, rest, h_, h, differ.symm⟩
    exact List.Pairwise.forall_of_forall_of_flip (fun _ _ => .inl rfl)
      (proper.apart.imp .inr) flip
  rcases each (List.mem_map_of_mem here) (List.mem_map_of_mem there) with equal | apart
  · exact .inl (letters_inj (by rw [letters, letters]; exact equal))
  · exact .inr apart

/-- Ways of a content's files that differ in case alone are one. -/
theorem ways_one {content : Content} (proper : Proper content) {first second : File}
    (here : first ∈ content) (there : second ∈ content) {one other : List String}
    (on : one <+: way first.path) (on_ : other <+: way second.path)
    (same : small one = small other) : one = other := by
  have flat : ∀ {way_ : List String} {path : String}, way_ <+: way path →
      way_.map String.toList <+: names path := by
    intro way_ path before
    rw [← letters]
    exact before.map _
  rcases either proper here there with equal | apart
  · rw [equal] at on
    rw [List.prefix_iff_eq_take.mp on, List.prefix_iff_eq_take.mp on_, small_length same]
  · rw [small_letters, small_letters] at same
    exact letters_inj (apart_ways apart (flat on) (flat on_) same).1

/-! The directories. -/

/-- On the way of a file, before its name. -/
def Inside (content : Content) (place : List String) : Prop :=
  ∃ file ∈ content, ∃ name rest, way file.path = place ++ name :: rest

theorem inside_one {content : Content} (proper : Proper content) {one other : List String}
    (here : Inside content one) (there : Inside content other) (same : small one = small other) :
    one = other := by
  obtain ⟨first, first_, _, _, on⟩ := here
  obtain ⟨second, second_, _, _, on_⟩ := there
  exact ways_one proper first_ second_ (on ▸ List.prefix_append _ _)
    (on_ ▸ List.prefix_append _ _) same

theorem runs_append {disk middle last : Disk} {steps more : List Step}
    (first : disk.Runs steps middle) (second : middle.Runs more last) :
    disk.Runs (steps ++ more) last := by
  induction first with
  | done => exact second
  | step does _ next => exact .step does (next second)

structure Laid (content : Content) (known : List (List String)) : Prop where
  runs : Disk.Runs {} (known.map .directory) { directories := [] :: known }
  inside : ∀ place ∈ known, Inside content place
  some_ : ∀ place ∈ known, place ≠ []

def add (known : List (List String)) (way : List String) : List (List String) :=
  if known.contains way then known else known ++ [way]

theorem good_add {content : Content} (proper : Proper content) {known : List (List String)}
    (good : Laid content known) {base : List String} {name : String}
    (parent : base = [] ∨ base ∈ known) (inside : Inside content (base ++ [name])) :
    Laid content (add known (base ++ [name])) ∧
      (∀ place ∈ known, place ∈ add known (base ++ [name])) ∧
        base ++ [name] ∈ add known (base ++ [name]) := by
  rw [add]
  by_cases there : known.contains (base ++ [name]) = true
  · rw [ite_eq_left there]
    exact ⟨good, fun _ member => member, List.contains_iff_mem.mp there⟩
  · rw [ite_eq_right there]
    refine ⟨⟨?_, ?_, ?_⟩, fun _ member => List.mem_append_left _ member,
      List.mem_append_right _ (.head _)⟩
    · rw [List.map_append]
      refine runs_append good.runs (.step (.directory ?_ ?_) .done)
      · rcases parent with rfl | member
        · exact .head _
        · exact .tail _ member
      · intro other member same
        rw [List.map_nil, List.append_nil] at member
        rcases List.mem_cons.mp member with rfl | member
        · have := small_length (one := []) (other := base ++ [name]) same
          rw [List.length_append] at this
          simp at this
        · have one := inside_one proper (good.inside other member) inside same
          exact there (List.contains_iff_mem.mpr (one ▸ member))
    · intro place member
      rcases List.mem_append.mp member with member | member
      · exact good.inside place member
      · rw [List.mem_singleton.mp member]; exact inside
    · intro place member
      rcases List.mem_append.mp member with member | member
      · exact good.some_ place member
      · rw [List.mem_singleton.mp member]; simp

theorem good_above {content : Content} (proper : Proper content) {file : File}
    (member : file ∈ content) : ∀ (rest base : List String) (known : List (List String)),
    Laid content known → (base = [] ∨ base ∈ known) → way file.path = base ++ rest →
      Laid content ((above base rest).foldl add known) ∧
        (∀ place ∈ known, place ∈ (above base rest).foldl add known) ∧
          ∀ place ∈ above base rest, place ∈ (above base rest).foldl add known
  | [], _, _, good, _, _ | [_], _, _, good, _, _ =>
    ⟨good, fun _ there => there, fun _ there => by cases there⟩
  | name :: next :: rest, base, known, good, parent, whole => by
    have on : way file.path = (base ++ [name]) ++ next :: rest := by
      rw [whole, List.append_assoc]; rfl
    obtain ⟨good_, kept, there⟩ := good_add proper good parent ⟨file, member, next, rest, on⟩
    obtain ⟨last, kept_, all⟩ := good_above proper member (next :: rest) (base ++ [name]) _ good_
      (.inr there) on
    rw [above.eq_3 base name (next :: rest) (by simp), List.foldl_cons]
    refine ⟨last, fun place old => kept_ place (kept place old), fun place found => ?_⟩
    rcases List.mem_cons.mp found with rfl | found
    · exact kept_ _ there
    · exact all place found

theorem good_directories {content : Content} (proper : Proper content) :
    Laid content (directories content) ∧
      ∀ file ∈ content, ∀ place ∈ above [] (way file.path), place ∈ directories content := by
  have walk : ∀ (files : Content) (known : List (List String)), (∀ file ∈ files, file ∈ content) →
      Laid content known →
        Laid content ((files.flatMap fun file => above [] (way file.path)).foldl add known) ∧
          (∀ place ∈ known,
            place ∈ (files.flatMap fun file => above [] (way file.path)).foldl add known) ∧
          ∀ file ∈ files, ∀ place ∈ above [] (way file.path),
            place ∈ (files.flatMap fun file => above [] (way file.path)).foldl add known := by
    intro files
    induction files with
    | nil => exact fun known _ good => ⟨good, fun _ there => there, fun _ there => by cases there⟩
    | cons file files more =>
      intro known members good
      rw [List.flatMap_cons, List.foldl_append]
      obtain ⟨good_, kept, all⟩ := good_above proper (members file (.head _)) (way file.path) []
        known good (.inl rfl) rfl
      obtain ⟨last, kept_, all_⟩ := more _ (fun each there => members each (.tail _ there)) good_
      refine ⟨last, fun place old => kept_ place (kept place old), fun each there place found => ?_⟩
      rcases List.mem_cons.mp there with rfl | there
      · exact kept_ place (all place found)
      · exact all_ each there place found
  obtain ⟨good, _, all⟩ := walk content [] (fun _ there => there)
    ⟨.done, fun _ there => (by cases there), fun _ there => (by cases there)⟩
  exact ⟨good, all⟩

theorem above_mem : ∀ (mid base : List String) (name : String) (rest : List String), mid ≠ [] →
    base ++ mid ∈ above base (mid ++ name :: rest)
  | [], _, _, _, some_ => absurd rfl some_
  | [one], base, name, rest, _ => .head _
  | one :: two :: mid, base, name, rest, _ => by
    have next := above_mem (two :: mid) (base ++ [one]) name rest (by simp)
    rw [List.append_assoc] at next
    exact .tail _ next

theorem way_some (path : String) : way path ≠ [] := by
  intro none_
  have := letters path
  rw [none_] at this
  exact List.splitOn_ne_nil _ _ this.symm

theorem directories_iff {content : Content} (proper : Proper content) (place : List String) :
    place ∈ [] :: directories content ↔ Inside content place := by
  obtain ⟨good, all⟩ := good_directories proper
  constructor
  · intro member
    rcases List.mem_cons.mp member with rfl | member
    · cases content with
      | nil => exact absurd proper.first (by simp)
      | cons file rest =>
        refine ⟨file, .head _, (way file.path).head (way_some _), (way file.path).tail, ?_⟩
        rw [List.nil_append, List.cons_head_tail]
    · exact good.inside place member
  · rintro ⟨file, member, name, rest, on⟩
    by_cases empty : place = []
    · exact empty ▸ .head _
    · refine .tail _ (all file member place ?_)
      rw [on]
      exact above_mem place [] name rest empty

/-! The files. -/

theorem files_run {content : Content} (proper : Proper content) : ∀ (rest done : Content),
    content = done ++ rest →
      Disk.Runs { directories := [] :: directories content
                  files := done.map fun file => (way file.path, file.bytes) }
        (rest.map fun file => .file (way file.path) file.bytes)
        { directories := [] :: directories content
          files := content.map fun file => (way file.path, file.bytes) }
  | [], done, split => by
    rw [List.append_nil] at split
    subst split
    exact .done
  | file :: rest, done, split => by
    have here : file ∈ content := split ▸ List.mem_append_right _ (.head _)
    have whole := List.dropLast_concat_getLast (way_some file.path)
    have does : Disk.Does { directories := [] :: directories content
                            files := done.map fun file => (way file.path, file.bytes) }
        (.file (way file.path) file.bytes)
        { directories := [] :: directories content
          files := (done.map fun file => (way file.path, file.bytes)) ++
            [(way file.path, file.bytes)] } := by
      have free : Disk.Free { directories := [] :: directories content
                              files := done.map fun file => (way file.path, file.bytes) }
          (way file.path) := by
        intro other member same
        rcases List.mem_append.mp member with member | member
        · obtain ⟨second, there, name, more, on⟩ := (directories_iff proper other).mp member
          have one := ways_one proper there here (on ▸ List.prefix_append _ _)
            (List.prefix_refl _) same
          subst one
          rcases either proper here there with equal | apart
          · have := congrArg List.length (equal.trans on)
            simp at this
          · have := (apart_ways apart (List.prefix_refl _)
              (by rw [← letters second.path, on, List.map_append, letters]
                  exact List.prefix_append _ _) rfl).2.1
            exact Nat.lt_irrefl _ this
        · obtain ⟨_, there, rfl⟩ := List.mem_map.mp member
          obtain ⟨earlier, old, rfl⟩ := List.mem_map.mp there
          have apart : Apart (names earlier.path) (names file.path) := by
            have parts := proper.apart
            rw [split, List.map_append] at parts
            exact (List.pairwise_append.mp parts).2.2 _ (List.mem_map_of_mem old) _
              (List.mem_map_of_mem (.head _))
          have same_ : (names earlier.path).map lower = (names file.path).map lower := by
            rw [← letters, ← letters, ← small_letters, ← small_letters]
            exact same
          exact Nat.lt_irrefl _
            (apart_ways apart (List.prefix_refl _) (List.prefix_refl _) same_).2.1
      rw [← whole] at free ⊢
      refine .file ((directories_iff proper _).mpr ⟨file, here, _, [], whole.symm⟩) free
    refine .step does ?_
    have next := files_run proper rest (done ++ [file]) (by rw [split, List.append_assoc]; rfl)
    rwa [List.map_append] at next

theorem segments {content : Content} (proper : Proper content) {file : File}
    (member : file ∈ content) {name : String} (on : name ∈ way file.path) :
    Segment name.toList :=
  (proper.paths file member).2 _ (letters file.path ▸ List.mem_map_of_mem on)

namespace Claims

theorem plans : FvapiSelf.Bundle.Plans := by
  intro content proper
  obtain ⟨good, _⟩ := good_directories proper
  refine ⟨⟨_, runs_append good.runs (files_run proper content [] rfl), rfl,
    directories_iff proper⟩, fun step member => ?_⟩
  rcases List.mem_append.mp member with member | member
  · obtain ⟨place, there, rfl⟩ := List.mem_map.mp member
    refine ⟨good.some_ place there, fun name on => ?_⟩
    obtain ⟨file, here, next, rest, whole⟩ := good.inside place there
    exact segments proper here (whole ▸ List.mem_append_left _ on)
  · obtain ⟨file, here, rfl⟩ := List.mem_map.mp member
    exact ⟨way_some file.path, fun name on => segments proper here on⟩

end Claims

end FvapiProof.Bundle
