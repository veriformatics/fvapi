import FvapiProof.Store.Claims
import FvapiProof.Store.CrashObjects
import FvapiProof.Store.N26Inline
import FvapiProof.Store.ReadPages
import FvapiSpec.StoreReads

/-! What a page says (tables V12, V13): the store's names, numbers + texts are the reviewed ones, in
size too; what can be read off them. -/
open private Fvapi.Store.collectionName Fvapi.Store.hexDigits from Fvapi.Store.Read

namespace FvapiProof.Store.ReadTexts

open Fvapi.Json (Value print printSize)
open Fvapi.Store
open FvapiSpec.StoreModel (toState toPage fromCollection fromPurpose toPurpose)
open FvapiSpec.StoreReads

/-! Names. -/

theorem name_is (collection : FvapiSpec.Store.Collection) :
    (fromCollection collection).name = collectionName collection := by
  cases collection <;> rfl

theorem name_injective {one other : FvapiSpec.Store.Collection}
    (same : collectionName one = collectionName other) : one = other := by
  cases one <;> cases other <;> first | rfl | exact absurd same (by decide)

theorem purpose_is (collection : FvapiSpec.Store.Collection) :
    purposeOfCollection (collectionName collection) =
      (FvapiSpec.Store.collectionPurpose collection).map fromPurpose := by
  cases collection <;> rfl

theorem purpose_named {collection : FvapiSpec.Store.Collection} {purpose : Purpose}
    (is : purposeOfCollection (collectionName collection) = some purpose) :
    Fvapi.Store.collectionName purpose = collectionName collection := by
  cases collection <;> cases is <;> rfl

/-! Numbers. -/

theorem digits_are : ∀ width n, Fvapi.Store.hexDigits width n =
    (List.range width).map fun place =>
      "0123456789abcdef".toList.getD (n / 16 ^ (width - 1 - place) % 16) '0'
  | 0, _ => rfl
  | width + 1, n => by
    rw [Fvapi.Store.hexDigits, digits_are width, List.range_succ, List.map_append]
    congr 1
    · refine List.map_congr_left fun place inside => ?_
      have less := List.mem_range.mp inside
      have next : width + 1 - 1 - place = (width - 1 - place) + 1 := by omega
      rw [next, Nat.pow_succ, Nat.mul_comm, Nat.div_div_eq_div_mul]
    · simp [List.getD_eq_getElem?_getD]

theorem numeral_is (n : Nat) : fixedHex n = numeral n := by
  unfold fixedHex numeral
  rw [digits_are]

theorem digits_injective : ∀ {width a b : Nat}, a < 16 ^ width → b < 16 ^ width →
    Fvapi.Store.hexDigits width a = Fvapi.Store.hexDigits width b → a = b
  | 0, a, b, first, second, _ => by
    rw [Nat.pow_zero] at first second
    omega
  | width + 1, a, b, first, second, same => by
    have alike : ∀ x y : Fin 16, ("0123456789abcdef".toList[x.val]?).getD '0' =
        ("0123456789abcdef".toList[y.val]?).getD '0' → x = y := by decide
    unfold Fvapi.Store.hexDigits at same
    obtain ⟨front, last⟩ := List.append_inj' same rfl
    rw [Nat.pow_succ] at first second
    have front := digits_injective (width := width) (by omega) (by omega) front
    have last := congrArg Fin.val (alike ⟨a % 16, Nat.mod_lt _ (by decide)⟩
      ⟨b % 16, Nat.mod_lt _ (by decide)⟩ (List.cons.inj last).1)
    dsimp only at last
    omega

theorem numeral_injective {a b : Nat} (first : a ≤ maxNumber) (second : b ≤ maxNumber)
    (same : numeral a = numeral b) : a = b := by
  rw [← numeral_is, ← numeral_is] at same
  have small : maxNumber < 16 ^ 32 := by decide
  exact digits_injective (by omega) (by omega) (String.ofList_injective same)

theorem numeral_hex (n : Nat) : Hex 32 (numeral n) := by
  have each : ∀ c ∈ (List.range 32).map (fun place =>
      "0123456789abcdef".toList.getD (n / 16 ^ (31 - place) % 16) '0'), lowerHex c = true := by
    intro c inside
    obtain ⟨place, -, rfl⟩ := List.mem_map.mp inside
    have digit : ∀ x : Fin 16, lowerHex ("0123456789abcdef".toList.getD x.val '0') = true := by
      decide
    exact digit ⟨_, Nat.mod_lt _ (by decide)⟩
  refine ⟨?_, ?_⟩
  · unfold numeral
    rw [FvapiProof.Store.N22Fixture.Split.utf8ByteSize_ofList, CrashObjects.hex_width each]
    simp
  · rw [numeral, String.toList_ofList]
    exact List.all_eq_true.mpr each

/-! Sizes. -/

theorem print_size (value : Value) :
    (print value).size = (FvapiSpec.Json.canonical value).length := by
  rw [← FvapiProof.Json.Size.printSize_eq, FvapiProof.Json.Size.printSize_canonical]

theorem name_wide {name : String} (named : FvapiSpec.Store.Hex 32 name) :
    printSize (.str name) = 34 := by
  rw [FvapiProof.Json.Size.printSize_canonical, FvapiProof.Store.Formats.hex_string_length 32 name
    named]

/-- Which number + which cursor a page tells does not change its size. -/
theorem text_width (state : FvapiSpec.Store.State) (query : FvapiSpec.Store.Query)
    (engine : String) (position total : Nat) (items : List Value) {number other : String}
    {next next' : Option Nat} {handle handle' : Option String}
    (one : FvapiSpec.Store.Hex 32 number) (two : FvapiSpec.Store.Hex 32 other)
    (same : handle.isSome = handle'.isSome)
    (wide : ∀ text, handle = some text → FvapiSpec.Store.Hex 32 text)
    (wide' : ∀ text, handle' = some text → FvapiSpec.Store.Hex 32 text) :
    (FvapiSpec.Json.canonical (cursorText state query engine number position ⟨items, next, total⟩
      handle)).length = (FvapiSpec.Json.canonical (cursorText state query engine other position
        ⟨items, next', total⟩ handle')).length := by
  rw [← FvapiProof.Json.Size.printSize_canonical, ← FvapiProof.Json.Size.printSize_canonical]
  show printSize (Value.object _) = printSize (Value.object _)
  rw [FvapiProof.Json.Size.printSize_object, FvapiProof.Json.Size.printSize_object]
  cases handle with
  | none =>
    cases handle' with
    | some _ => cases same
    | none =>
      simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons,
        List.length_append, List.length_cons, FvapiProof.Json.Size.memberSize, name_wide one,
        name_wide two]
  | some text =>
    cases handle' with
    | none => cases same
    | some text' =>
      simp only [FvapiSpec.Store.optionalValue, Option.toList_some, List.map_append, List.map_cons,
        List.map_nil, List.sum_append, List.sum_cons, List.length_append, List.length_cons,
        FvapiProof.Json.Size.memberSize, name_wide one, name_wide two, name_wide (wide text rfl),
        name_wide (wide' text' rfl)]

/-! Texts. -/

theorem list_text (state : State) (collection : FvapiSpec.Store.Collection) (caller : String)
    (filters : Value) (position total : Nat) (items : List Value) (more : Bool) :
    plainPageValue state caller (collectionName collection) filters position total items
        items.getLast? items.length more =
      listText (toState state) ⟨collection, caller, filters⟩ position
        ⟨items, if more then some (position + items.length) else none, total⟩ := by
  have changes : (collectionName collection = "changes") ↔ collection = .changes :=
    ⟨fun same => name_injective same, fun same => same ▸ rfl⟩
  unfold plainPageValue listText
  by_cases is : collection = .changes
  · rw [ite_eq_left (changes.mpr is), ite_eq_left is]
    cases more <;> rfl
  · rw [ite_eq_right (fun same => is (changes.mp same)), ite_eq_right is]
    cases more <;> rfl

theorem cursor_text {bound : BoundCollection} {collection : FvapiSpec.Store.Collection}
    (named : Fvapi.Store.collectionName bound.context.purpose = collectionName collection)
    (position : Nat) (items : List Value) (next : Option Nat) (handle : Option String) :
    cursorPageValue bound position items handle =
      cursorText (toState bound.root.state)
        ⟨collection, bound.context.caller, bound.context.filters⟩ bound.context.instanceId
        bound.context.collectionId position ⟨items, next, bound.members.size⟩ handle := by
  unfold cursorPageValue
  rw [named]
  refine FvapiProof.Store.N26Inline.object_perm (.append_right _ (.cons _ ?_)) ?_
  · exact List.perm_append_comm (l₁ := [("instance_id", _), ("collection_id", _)])
      (l₂ := [("collection", _), ("caller", _), ("filter", _)]) |>.append_right _
  · cases handle <;> simp [optionalValue]

end FvapiProof.Store.ReadTexts
