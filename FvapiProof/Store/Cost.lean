import FvapiRef.Store.Cost

/-! E-A40 slice 1a: closed object bound for the compiled `extend` charge. -/
namespace FvapiProof.Store.Cost

open Fvapi.Json Fvapi.Store Fvapi.Store.Cost

@[simp] theorem add_objects (a b : Charge) : (a + b).objects = a.objects + b.objects := rfl

@[simp] theorem times_objects (n : Nat) (c : Charge) : (times n c).objects = n * c.objects := rfl

@[simp] theorem ctor_objects (fields : Nat) : (ctor fields).objects = 1 := rfl

@[simp] theorem cell_objects : cell.objects = 1 := rfl

@[simp] theorem empty_objects : ({} : Charge).objects = 0 := rfl

@[simp] theorem libc_objects (bytes : Nat) : (libc bytes).objects = 0 := rfl

@[simp] theorem stdStringCopy_objects (n : Nat) : (stdStringCopy n).objects = 0 := by
  unfold stdStringCopy
  split <;> rfl

@[simp] theorem vectorGrowth_objects (c : Nat) : (vectorGrowth c).objects = 0 := by
  unfold vectorGrowth
  split <;> rfl

theorem sum_objects (charges : List Charge) : (sum charges).objects =
    (charges.map Charge.objects).foldl (· + ·) 0 := by
  unfold sum
  suffices h : ∀ (acc : Charge), (charges.foldl (· + ·) acc).objects =
      (charges.map Charge.objects).foldl (· + ·) acc.objects from h {}
  induction charges with
  | nil => intro acc; rfl
  | cons c rest ih => intro acc; exact ih (acc + c)

/-- Linear in the copied state and the new records: every grown or unchanged spine is copied
once (`appendTR` over a shared list), the 8-family root join copies prefixes ≤ 7 times. -/
theorem extendCost_objects_le (s : State) (audits : List Audit) (origins : List Origin)
    (rows : List Row) (entries : List Entry) (answers : List Answer)
    (admissions : List (EntryId × Value)) (deliveries : List Value)
    (descriptors : List AnyRecordRef) :
    (extendCost s audits origins rows entries answers admissions deliveries descriptors).objects ≤
      stateSize s + 11 * (audits.length + origins.length + rows.length + entries.length +
        answers.length + admissions.length + deliveries.length + descriptors.length) + 4 := by
  simp only [extendCost, add_objects, sum_objects, List.map, List.foldl, mapTR, append,
    joinPrefixes, times_objects, ctor_objects, cell_objects, stateSize]
  omega

#print axioms extendCost_objects_le

end FvapiProof.Store.Cost
