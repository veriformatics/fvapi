import FvapiProof.Bundle.Archive

/-! The rules of a content: the checks of the program = the reviewed text's words. -/
namespace FvapiProof.Bundle

open Fvapi.Bundle
open Fvapi.Bundle.Archive
open FvapiSpec.Ustar (Octets)
open FvapiSpec.Bundle (PathChar Segment Path Apart Proper blocks)

/-! ## Paths -/

theorem pathChar_iff (char : Char) : pathChar char = true ↔ PathChar char := by
  simp only [pathChar, PathChar, Char.isAlphanum, Char.isAlpha, Char.isUpper, Char.isLower,
    Char.isDigit, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Char.le_def,
    UInt32.le_iff_toNat_le, ge_iff_le, or_assoc]
  constructor
  · rintro (h | h | h | h | h | h)
    · exact .inr (.inl h)
    · exact .inl h
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr (.inl h))))
    · exact .inr (.inr (.inr (.inr (.inr h))))
  · rintro (h | h | h | h | h | h)
    · exact .inr (.inl h)
    · exact .inl h
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr (.inl h))))
    · exact .inr (.inr (.inr (.inr (.inr h))))

theorem device_iff (name : List Char) :
    devices.contains name = true ↔ String.ofList name ∈ FvapiSpec.Bundle.devices := by
  rw [List.contains_iff_mem, show devices = FvapiSpec.Bundle.devices.map String.toList from rfl,
    List.mem_map]
  constructor
  · rintro ⟨device, member, rfl⟩; rwa [String.ofList_toList]
  · intro member; exact ⟨_, member, String.toList_ofList⟩

theorem segmentFine_iff (name : List Char) : segmentFine name = true ↔ Segment name := by
  have before : name.takeWhile (· != '.') = name.takeWhile fun char => decide (char ≠ '.') := by
    congr 1
  simp only [segmentFine, Bool.and_eq_true, List.all_eq_true, pathChar_iff, Bool.not_eq_true',
    bne_iff_ne, ← Bool.not_eq_true, device_iff, before, and_assoc]
  exact ⟨fun ⟨chars, some_, dot, dash, stop, file⟩ => ⟨chars, some_, ⟨dot, dash⟩, stop, file⟩,
    fun fine => ⟨fine.chars, fine.some_, fine.start.1, fine.start.2, fine.stop, fine.file⟩⟩

theorem pathFine_iff (path : String) : pathFine path = true ↔ Path path := by
  rw [pathFine, Bool.and_eq_true, List.all_eq_true]
  exact and_congr ⟨of_decide_eq_true, decide_eq_true⟩
    ⟨fun all name among => (segmentFine_iff name).mp (all name among),
      fun all name among => (segmentFine_iff name).mpr (all name among)⟩

/-- Each character of a text stands in one of its pieces or is what parts them. -/
theorem mem_split {char parts : Char} {list : List Char} (member : char ∈ list) :
    char = parts ∨ ∃ piece ∈ list.splitOn parts, char ∈ piece := by
  induction list with
  | nil => cases member
  | cons first rest more =>
    rw [List.splitOn_cons_eq_ite_modifyHead]
    split
    · rename_i same
      rcases List.mem_cons.mp member with rfl | later
      · exact .inl (by simpa using same)
      · rcases more later with is | ⟨piece, among, inside⟩
        · exact .inl is
        · exact .inr ⟨piece, .tail _ among, inside⟩
    · cases split : rest.splitOn parts with
      | nil => exact absurd split (List.splitOn_ne_nil parts rest)
      | cons head tail =>
        rw [List.modifyHead_cons]
        rcases List.mem_cons.mp member with rfl | later
        · exact .inr ⟨_, .head _, .head _⟩
        · rcases more later with is | ⟨piece, among, inside⟩
          · exact .inl is
          · rw [split] at among
            rcases List.mem_cons.mp among with rfl | deeper
            · exact .inr ⟨_, .head _, .tail _ inside⟩
            · exact .inr ⟨piece, .tail _ deeper, inside⟩

theorem path_chars {path : String} (fine : Path path) :
    ∀ char ∈ path.toList, 45 ≤ char.toNat ∧ char.toNat < 128 := by
  intro char member
  rcases mem_split (parts := '/') member with rfl | ⟨piece, among, inside⟩
  · exact ⟨by decide, by decide⟩
  · rcases (fine.2 piece among).chars char inside with h | h | h | rfl | rfl | rfl
    · simp only [Char.le_def, UInt32.le_iff_toNat_le] at h
      exact ⟨Nat.le_trans (by decide) h.1, Nat.lt_of_le_of_lt h.2 (by decide)⟩
    · simp only [Char.le_def, UInt32.le_iff_toNat_le] at h
      exact ⟨Nat.le_trans (by decide) h.1, Nat.lt_of_le_of_lt h.2 (by decide)⟩
    · simp only [Char.le_def, UInt32.le_iff_toNat_le] at h
      exact ⟨Nat.le_trans (by decide) h.1, Nat.lt_of_le_of_lt h.2 (by decide)⟩
    · exact ⟨by decide, by decide⟩
    · exact ⟨by decide, by decide⟩
    · exact ⟨by decide, by decide⟩

theorem oct_path (path : String) :
    oct path.toUTF8 = path.toList.flatMap String.utf8EncodeChar := by
  conv => lhs; rw [← String.ofList_toList (s := path)]
  show (String.ofList path.toList).toByteArray.data.toList = _
  rw [String.toByteArray_ofList, List.utf8Encode, List.toList_data_toByteArray]

theorem path_octets {path : String} (fine : Path path) :
    (∀ octet ∈ oct path.toUTF8, octet ≠ 0) ∧ oct path.toUTF8 ≠ [] := by
  have one : ∀ char ∈ path.toList,
      String.utf8EncodeChar char = [char.toNat.toUInt8] := by
    intro char member
    have low : char.toNat ≤ 127 := by have := (path_chars fine char member).2; omega
    simp [String.utf8EncodeChar, low]
  rw [oct_path]
  constructor
  · intro octet member
    obtain ⟨char, among, inside⟩ := List.mem_flatMap.mp member
    rw [one char among, List.mem_singleton] at inside
    obtain ⟨some_, small⟩ := path_chars fine char among
    intro none_
    rw [inside] at none_
    have := congrArg UInt8.toNat none_
    simp [Nat.toUInt8] at this
    omega
  · intro none_
    have empty : path.toList = [] := by
      cases is : path.toList with
      | nil => rfl
      | cons first rest =>
        rw [is, List.flatMap_cons, one first (is ▸ .head _)] at none_
        cases none_
    have segment := fine.2 [] (by
      rw [FvapiSpec.Bundle.names, empty, List.splitOn_nil]; exact .head _)
    exact segment.some_ rfl

/-! ## Order -/

theorem ascending_iff : ∀ list : List String,
    ascending list = true ↔ list.Pairwise (· < ·)
  | [] => by simp [ascending]
  | [_] => by simp [ascending]
  | first :: second :: rest => by
    rw [ascending, Bool.and_eq_true, decide_eq_true_eq, ascending_iff (second :: rest),
      List.pairwise_cons (a := first)]
    refine and_congr_left fun sorted => ⟨fun less later member => ?_, fun all => all _ (.head _)⟩
    rcases List.mem_cons.mp member with rfl | member
    · exact less
    · exact String.lt_trans less (List.rel_of_pairwise_cons sorted member)

/-- A name beside itself in small letters. -/
def beside (name : List Char) : List Char × List Char := (name, lower name)

theorem apart_iff (first second : List (List Char)) :
    apart (first.map beside) (second.map beside) = true ↔ Apart first second := by
  induction first generalizing second with
  | nil =>
    refine ⟨fun wrong => by simp [apart] at wrong, ?_⟩
    rintro ⟨way, one, other, rest, more, own, -, -⟩
    exact absurd own (by simp)
  | cons one first step =>
    cases second with
    | nil =>
      refine ⟨fun wrong => by simp [apart] at wrong, ?_⟩
      rintro ⟨way, one, other, rest, more, -, own, -⟩
      exact absurd own (by simp)
    | cons other second =>
      rw [List.map_cons, List.map_cons, beside, beside, apart]
      split
      · rename_i same
        subst same
        rw [step second]
        constructor
        · rintro ⟨way, name, else_, rest, more, rfl, rfl, differ⟩
          exact ⟨one :: way, name, else_, rest, more, rfl, rfl, differ⟩
        · rintro ⟨way, name, else_, rest, more, here, there, differ⟩
          cases way with
          | nil =>
            rw [List.nil_append, List.cons.injEq] at here there
            exact absurd (by rw [← here.1, ← there.1]) differ
          | cons head way =>
            rw [List.cons_append, List.cons.injEq] at here there
            exact ⟨way, name, else_, rest, more, here.2, there.2, differ⟩
      · rename_i differs
        rw [bne_iff_ne]
        constructor
        · intro small
          exact ⟨[], one, other, first, second, rfl, rfl, small⟩
        · rintro ⟨way, name, else_, rest, more, here, there, differ⟩
          cases way with
          | nil =>
            rw [List.nil_append, List.cons.injEq] at here there
            rw [here.1, there.1]; exact differ
          | cons head way =>
            rw [List.cons_append, List.cons.injEq] at here there
            exact absurd (here.1.trans there.1.symm) differs

theorem pairs_map {α β : Type} (test : β → β → Bool) (view : α → β) (list : List α) :
    pairs test (list.map view) =
      pairs (fun first second => test (view first) (view second)) list := by
  induction list with
  | nil => rfl
  | cons first rest more => rw [List.map_cons, pairs, pairs, more, List.all_map]; rfl

theorem pairs_iff {α : Type} {test : α → α → Bool} {rule : α → α → Prop}
    (same : ∀ first second, test first second = true ↔ rule first second) (list : List α) :
    pairs test list = true ↔ list.Pairwise rule := by
  induction list with
  | nil => simp [pairs]
  | cons first rest more =>
    simp only [pairs, Bool.and_eq_true, List.all_eq_true, same, more, List.pairwise_cons]

/-! ## Size -/

theorem flat_length {content : Content} (good : ∀ file ∈ content, Good file) :
    (flat content).length =
      (content.map fun file => 512 + blocks file.bytes.size).sum := by
  induction content with
  | nil => rfl
  | cons file rest more =>
    rw [flat_cons, List.length_append, entry_length (good file (.head _)),
      more fun each member => good each (.tail _ member), List.map_cons, List.sum_cons]

theorem write_size {content : Content} (good : ∀ file ∈ content, Good file) :
    (write content).size =
      (content.map fun file => 512 + blocks file.bytes.size).sum + 1024 := by
  rw [← oct_length, oct_write, List.length_append, final_length, flat_length good]

theorem blocks_most (size : Nat) : size ≤ blocks size := by simp only [blocks]; omega

theorem sum_of_mem {number : Nat} {list : List Nat} (member : number ∈ list) :
    number ≤ list.sum := by
  induction list with
  | nil => cases member
  | cons first rest more =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp member with rfl | later
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (more later) (Nat.le_add_left _ _)

theorem proper_good {content : Content} (proper : Proper content) :
    ∀ file ∈ content, Good file := by
  intro file member
  obtain ⟨clean, some_⟩ := path_octets (proper.paths file member)
  have one : 512 + blocks file.bytes.size ≤
      (content.map fun file => 512 + blocks file.bytes.size).sum :=
    sum_of_mem (List.mem_map_of_mem (f := fun file : File => 512 + blocks file.bytes.size) member)
  have all := proper.size
  have own := blocks_most file.bytes.size
  exact ⟨(proper.paths file member).1, clean, some_, by omega⟩

theorem length_sum (content : Content) : Archive.length content =
    (content.map fun file => 512 + blocks file.bytes.size).sum + 1024 := by
  suffices ∀ sum : Nat, content.foldl (fun sum file =>
      sum + (512 + (file.bytes.size + padding file.bytes.size))) sum =
        sum + (content.map fun file => 512 + blocks file.bytes.size).sum by
    rw [Archive.length, this, Nat.zero_add]
  induction content with
  | nil => intro sum; rfl
  | cons file rest more =>
    intro sum
    rw [List.foldl_cons, more, List.map_cons, List.sum_cons, padding_blocks]
    omega

theorem ruled_iff (content : Content) : ruled content = .ok () ↔ Proper content := by
  have all : (content.map (·.path)).all pathFine = true ↔ ∀ file ∈ content, Path file.path := by
    simp only [List.all_eq_true, List.mem_map, pathFine_iff, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
  have folded : (content.map (·.path)).map names =
      (content.map fun file => FvapiSpec.Bundle.names file.path).map (List.map beside) := by
    rw [List.map_map, List.map_map]; rfl
  simp only [ruled]
  rw [folded, pairs_map, List.head?_map, ← List.map_tail, length_sum]
  split
  · rename_i bad
    refine ⟨fun wrong => (by cases wrong), fun right => ?_⟩
    have count := right.count
    have size := right.size
    simp only [Bool.or_eq_true, decide_eq_true_eq] at bad
    simp only [most, limit] at bad
    omega
  · rename_i bounds
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at bounds
    simp only [most, limit] at bounds
    split
    · rename_i bad
      rw [Bool.not_eq_true', ← Bool.not_eq_true, all] at bad
      exact ⟨fun wrong => (by cases wrong), fun right => absurd right.paths bad⟩
    · rename_i fine
      rw [Bool.not_eq_true', ← Bool.not_eq_true, Classical.not_not, all] at fine
      split
      · rename_i bad
        refine ⟨fun wrong => (by cases wrong), fun right => ?_⟩
        have order := right.order
        have apart_ := right.apart
        rw [← ascending_iff] at order
        rw [← pairs_iff apart_iff] at apart_
        rw [right.first, order, apart_] at bad
        simp at bad
      · rename_i right
        simp only [Bool.or_eq_true, bne_iff_ne, Bool.not_eq_true', ← Bool.not_eq_true, not_or,
          Classical.not_not, ascending_iff, pairs_iff apart_iff, ne_eq] at right
        exact ⟨fun _ => ⟨bounds.1, right.1.1, right.1.2, fine, right.2, bounds.2⟩, fun _ => rfl⟩

end FvapiProof.Bundle
