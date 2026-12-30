import Fvapi.Code.Report
import FvapiProof.Code.Listing
import FvapiProof.Hash
import FvapiSelf.Code

/-! What the program says of a file's functions = what the module holds (`FvapiSelf/Code.lean`). -/
namespace FvapiProof.Code

open FvapiSpec.Near (space thing)
open Fvapi.Code

variable {file : ByteArray}

/-! ## The file -/

theorem source_ok {source : Source} (own : Source.read file = .ok source) :
    ∃ m, Module.read file = .ok m ∧ source = Source.of file m := by
  obtain ⟨m, read, same⟩ := bind_ok own
  injection same with same
  exact ⟨m, read, same.symm⟩

theorem source_of {m : Module} (own : Module.read file = .ok m) :
    Source.read file = .ok (Source.of file m) := by
  simp only [Source.read, own]
  rfl

theorem module_one {m m' : FvapiSpec.Code.Module} (own : FvapiSpec.Code.module m file.data.toList)
    (other : FvapiSpec.Code.module m' file.data.toList) : m = m' := by
  obtain ⟨a, read, rfl⟩ := module_whole own
  obtain ⟨b, read', rfl⟩ := module_whole other
  rw [read] at read'
  injection read' with same
  rw [same]

theorem reads : FvapiSelf.Code.Reads := by
  refine fun file => ⟨fun _ _ => module_one, ?_, ?_⟩
  · rintro ⟨source, own⟩
    obtain ⟨m, read, -⟩ := source_ok own
    exact ⟨_, module_sound read⟩
  · rintro ⟨m, own⟩
    obtain ⟨a, read, -⟩ := module_whole own
    exact ⟨_, source_of read⟩

/-! ## The module's numbers -/

theorem functions_length (m : Module) : (Source.of file m).functions.size =
    (m.imports.toList.filterMap (·.brings.function?)).length + m.functions.size := by
  simp only [Source.of, Module.every, Array.size_append, Array.size_map]
  congr 1
  rw [← Array.length_toList, Array.toList_filterMap]
  induction m.imports.toList with
  | nil => rfl
  | cons one more ih =>
    simp only [List.filterMap_cons]
    cases one.brings.function? <;> simp [ih]

theorem imports_same (m : Module) :
    (Source.of file m).imports = FvapiSpec.Near.imports (moduleIs file m) := by
  have picks : (moduleIs file m).imports.filterMap (·.brings.function?) =
      m.imports.toList.filterMap (·.brings.function?) := by
    simp only [moduleIs, List.filterMap_map]
    congr 1
    funext one
    simp only [Function.comp, importIs]
    cases one.brings <;> rfl
  simp only [Source.imports, functions_length, FvapiSpec.Near.imports, picks]
  exact Nat.add_sub_cancel ..

theorem exported_same (m : Module) (name : String) :
    m.exported name = FvapiSpec.Near.exported (moduleIs file m) name := by
  simp only [Module.exported, FvapiSpec.Near.exported, moduleIs, List.find?_map, Option.map_map,
    ← Array.find?_toList]
  rfl

theorem sizes_same (all : List Nat) : sizesText all = FvapiSpec.Near.sizes all := by
  simp only [sizesText, FvapiSpec.Near.sizes, Bool.or_eq_true, List.isEmpty_iff, decide_eq_true_eq]

theorem numbers_same (m : Module) :
    (Source.of file m).numbers = FvapiSpec.Near.numbers (moduleIs file m) := by
  simp only [Source.numbers, FvapiSpec.Near.numbers, imports_same, Numbers.mk.injEq, true_and]
  refine ⟨sizes_same _, ?_, rfl, exported_same .., exported_same .., exported_same ..⟩
  show m.segments.foldl (· + ·) 0 = m.segments.toList.sum
  rw [← Array.foldl_toList, List.sum_eq_foldl]

/-! ## Names -/

theorem lower_lowest {names : List String} {best : Option String}
    (own : FvapiSpec.Near.Lowest names best) (name : String) :
    FvapiSpec.Near.Lowest (names ++ if 1 ≤ name.utf8ByteSize && name.utf8ByteSize ≤ 256 then [name]
      else []) (lower best name) := by
  unfold lower
  by_cases fits : 1 ≤ name.utf8ByteSize && name.utf8ByteSize ≤ 256
  · have other : (name.utf8ByteSize == 0 || decide (256 < name.utf8ByteSize)) = false := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at fits
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
      omega
    simp only [fits, other, Bool.false_eq_true, ite_false, ite_true]
    cases best with
    | none =>
      have : names = [] := own
      subst this
      exact ⟨by simp, by simp⟩
    | some best =>
      obtain ⟨has, least⟩ := own
      by_cases less : name < best
      · simp only [less, ite_true]
        refine ⟨by simp, fun one there => ?_⟩
        rcases List.mem_append.mp there with there | there
        · intro lt
          exact least one there (String.lt_trans lt less)
        · rw [List.mem_singleton.mp there]
          exact String.lt_irrefl _
      · simp only [less, ite_false]
        refine ⟨by simp [has], fun one there => ?_⟩
        rcases List.mem_append.mp there with there | there
        · exact least one there
        · rw [List.mem_singleton.mp there]
          exact less
  · have other : (name.utf8ByteSize == 0 || decide (256 < name.utf8ByteSize)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at fits
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
      omega
    simp only [fits, other, Bool.false_eq_true, ite_false, ite_true, List.append_nil]
    exact own

/-- The names under which these exports show a function. -/
def shownBy (all : List Export) (function : Nat) : List String :=
  (all.filter fun own => own.kind == 0 && own.index == function &&
    1 ≤ own.name.utf8ByteSize && own.name.utf8ByteSize ≤ 256).map (·.name)

/-- What the table of names holds after these exports. -/
def Named (all : List Export) (size : Nat) (table : Array (Option (Option String))) : Prop :=
  table.size = size ∧ ∀ i, i < size →
    (table[i]?.join).isSome = (all.any fun own => own.kind == 0 && own.index == i) ∧
      FvapiSpec.Near.Lowest (shownBy all i) (table[i]?.join).join

theorem names_from (more : List Export) : ∀ (all : List Export) {size : Nat}
    {table : Array (Option (Option String))}, Named all size table →
    Named (all ++ more) size (more.foldl (fun table own =>
      if own.kind == 0 then table.modify own.index fun best => some (lower best.join own.name)
      else table) table) := by
  induction more with
  | nil => intro all size table own; simpa using own
  | cons one more ih =>
    intro all size table own
    rw [List.foldl_cons, show all ++ one :: more = (all ++ [one]) ++ more by simp]
    refine ih (all ++ [one]) ?_
    by_cases kind : one.kind == 0
    · rw [ite_eq_left kind]
      refine ⟨by rw [Array.size_modify]; exact own.1, fun i small => ?_⟩
      have held : i < table.size := own.1.symm ▸ small
      obtain ⟨some_, lowest⟩ := own.2 i small
      rw [Array.getElem?_modify]
      by_cases here : one.index = i
      · subst here
        have at_ : table[one.index]? = some table[one.index] := Array.getElem?_eq_getElem held
        simp only [ite_true, at_, Option.map_some, Option.join_some, Option.isSome_some]
        rw [at_, Option.join_some] at lowest
        refine ⟨by simp [kind], ?_⟩
        have grown : shownBy (all ++ [one]) one.index = shownBy all one.index ++
            if 1 ≤ one.name.utf8ByteSize && one.name.utf8ByteSize ≤ 256 then [one.name] else [] :=
              by
          simp only [shownBy, List.filter_append, List.map_append, List.filter_cons, kind,
            beq_self_eq_true,
            Bool.true_and, List.filter_nil]
          split <;> rfl
        rw [grown]
        exact lower_lowest lowest one.name
      · have apart : (one.index == i) = false := beq_eq_false_iff_ne.mpr here
        rw [ite_eq_right here]
        refine ⟨by rw [some_]; simp [apart], ?_⟩
        have same : shownBy (all ++ [one]) i = shownBy all i := by
          simp [shownBy, apart]
        rw [same]
        exact lowest
    · rw [ite_eq_right kind]
      refine ⟨own.1, fun i small => ?_⟩
      obtain ⟨some_, lowest⟩ := own.2 i small
      have no : (one.kind == 0) = false := by simpa using kind
      refine ⟨by rw [some_]; simp [no], ?_⟩
      have same : shownBy (all ++ [one]) i = shownBy all i := by simp [shownBy, no]
      rw [same]
      exact lowest

theorem names_are (source : Source) :
    Named source.module_.exports.toList source.functions.size source.names := by
  have start : Named [] source.functions.size (.replicate source.functions.size none) := by
    refine ⟨Array.size_replicate, fun i small => ?_⟩
    simp [small, shownBy, FvapiSpec.Near.Lowest]
  have all := names_from source.module_.exports.toList [] start
  rw [List.nil_append] at all
  simp only [Source.names, ← Array.foldl_toList]
  exact all

theorem shown_same (m : Module) (function : Nat) :
    shownBy m.exports.toList function = FvapiSpec.Near.namesOf (moduleIs file m) function := by
  simp only [shownBy, FvapiSpec.Near.namesOf, moduleIs, List.filter_map, List.map_map]
  rfl

theorem defined_same (m : Module) : (Source.of file m).defined (Source.of file m).names =
    FvapiSpec.Near.defined (moduleIs file m) := by
  have size : (Source.of file m).functions.size =
      FvapiSpec.Near.imports (moduleIs file m) + (moduleIs file m).functions.length := by
    rw [← imports_same, Source.imports, functions_length]
    simp only [Source.of, moduleIs, Array.length_toList]
    omega
  simp only [Source.defined, FvapiSpec.Near.defined, size, imports_same]
  refine List.filter_congr fun i small => ?_
  have small : i < (Source.of file m).functions.size := size ▸ List.mem_range.mp small
  rw [((names_are (Source.of file m)).2 i small).1]
  congr 1
  simp only [moduleIs, List.any_map]
  rfl

theorem described {m : Module} {function : Nat} {things : List FvapiSpec.Code.Thing}
    {bytes : List UInt8}
    (own : FvapiSpec.Code.listing (moduleIs file m).describe function = some (things, bytes)) :
    function < (Source.of file m).functions.size := by
  obtain ⟨all, reach_, -⟩ := listing_parts own
  obtain ⟨⟨more, start⟩, -, long, says⟩ := reach_says (by simp) (by simp) reach_
  have some_ : 0 < all.length := by
    rw [start] at long
    simp at long
    omega
  obtain ⟨x, at_, told_, -⟩ := says 0 all[0] (List.getElem?_eq_getElem some_)
  rw [start] at at_
  simp only [Nat.zero_add, List.singleton_append, List.getElem?_cons_zero, Option.some.injEq] at at_
  subst at_
  refine Nat.lt_of_not_le fun beyond => ?_
  have long := every_length (file := file) m (pick' := FvapiSpec.Code.Brings.function?)
    (pick := Brings.function?) id (fun own => by cases own <;> rfl) m.functions
  simp only [List.map_id] at long
  have none_ : ((moduleIs file m).every FvapiSpec.Code.Brings.function?
      (moduleIs file m).functions)[function]? = none :=
    List.getElem?_eq_none_iff.mpr (by
      rw [show (moduleIs file m).functions = m.functions.toList from rfl, long]
      exact beyond)
  simp only [FvapiSpec.Code.Module.describe, none_, bind, Option.bind] at told_
  cases told_

theorem knows : FvapiSelf.Code.Knows := by
  intro hash file m source own read
  obtain ⟨a, taken, rfl⟩ := source_ok read
  obtain rfl := module_one (module_sound taken) own
  refine ⟨numbers_same a, defined_same a, fun function => ?_⟩
  have is := listing_is (file := file) a function
  simp only [Source.known]
  cases run : (Source.of file a).listing function with
  | error cause =>
    rw [run] at is
    exact ⟨fun _ _ h => (by cases h), fun _ => is.symm, fun _ => ⟨cause, rfl⟩⟩
  | ok l =>
    rw [run] at is
    have is : some (thingsOf l, l.text.data.toList) = _ := is
    refine ⟨fun known bytes h => ?_, fun ⟨_, h⟩ => (by cases h), fun h =>
      (by rw [h] at is; cases is)⟩
    injection h with h
    injection h with hk hb
    subst hk hb
    refine ⟨_, _, is.symm, rfl, (size_is l.text).symm, ?_, ?_⟩
    · have lowest := ((names_are (Source.of file a)).2 function (described is.symm)).2
      rw [show (Source.of file a).module_ = a from rfl, shown_same (file := file)] at lowest
      exact lowest
    · rw [String.toList_append, FvapiProof.Hash.hex_exact]

end FvapiProof.Code
