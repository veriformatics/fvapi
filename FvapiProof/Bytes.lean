import Fvapi.Store.Packed

/-! Packed buffers read as byte lists (the reviewed form): sizes, slices, equality, borrowed
runs. -/
namespace FvapiProof.Bytes

@[simp] theorem of_toList (b : ByteArray) : (⟨⟨b.data.toList⟩⟩ : ByteArray) = b := rfl

/-- The native comparison decides equality. -/
instance : LawfulBEq ByteArray where
  eq_of_beq {a b} same :=
    ByteArray.ext (eq_of_beq (α := Array UInt8) (a := a.data) (b := b.data) same)
  rfl {a} := beq_self_eq_true a.data

theorem toList_inj {a b : ByteArray} : a.data.toList = b.data.toList ↔ a = b := by
  constructor
  · intro same
    obtain ⟨⟨a⟩⟩ := a
    obtain ⟨⟨b⟩⟩ := b
    exact congrArg (fun l => (⟨⟨l⟩⟩ : ByteArray)) same
  · rintro rfl
    rfl

@[simp] theorem toList_toByteArray (b : ByteArray) : b.data.toList.toByteArray = b :=
  toList_inj.mp List.toList_data_toByteArray

theorem size_toList (b : ByteArray) : b.size = b.data.toList.length := by
  rw [Array.length_toList]
  rfl

theorem toList_extract (b : ByteArray) (i j : Nat) :
    (b.extract i j).data.toList = (b.data.toList.take j).drop i := by
  rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop, List.drop_take]

theorem toList_get (b : ByteArray) (i : Nat) (h : i < b.size) :
    b[i] = b.data.toList[i]'(by rw [← size_toList]; exact h) := by
  rw [ByteArray.getElem_eq_getElem_data, Array.getElem_toList]

/-- The bytes from `i` on: the byte there, then the rest. -/
theorem toList_drop (b : ByteArray) (i : Nat) (h : i < b.size) :
    b.data.toList.drop i = b[i] :: b.data.toList.drop (i + 1) := by
  rw [toList_get b i h]
  exact List.drop_eq_getElem_cons (by rw [← size_toList]; exact h)

theorem toList_drop_end (b : ByteArray) (i : Nat) (h : b.size ≤ i) : b.data.toList.drop i = [] :=
  List.drop_eq_nil_of_le (by rw [← size_toList]; exact h)

/-- A borrowed run's bytes: its buffer's from `start` on. -/
def listOf (t : Fvapi.Store.Tail) : List UInt8 := t.source.data.toList.drop t.start

theorem listOf_whole (b : ByteArray) : listOf ⟨b, 0⟩ = b.data.toList := rfl

theorem listOf_drop (t : Fvapi.Store.Tail) (n : Nat) : listOf (t.drop n) = (listOf t).drop n := by
  rw [listOf, listOf, List.drop_drop]
  rfl

theorem take_toList (t : Fvapi.Store.Tail) (n : Nat) :
    (t.take n).data.toList = (listOf t).take n := by
  rw [Fvapi.Store.Tail.take, toList_extract, List.drop_take, Nat.add_sub_cancel_left, listOf]

theorem take_size (t : Fvapi.Store.Tail) (n : Nat) :
    (t.take n).size = min n (listOf t).length := by
  rw [size_toList, take_toList, List.length_take]

end FvapiProof.Bytes
