import Fvapi.Json.Emit
import FvapiProof.Json.Print.Builder
import FvapiProof.Json.Size
import FvapiProof.Bytes

/-! JSON text on demand (`Fvapi.Json.Emit`): a producer's bytes = the canonical text of the value it
prints (`Prints`: `prints_object`, `prints_array` + the `Lists` lemmas), its counted size = their
number (`size_eq`), and a writer's stream writes, in order, are those bytes (`write_eq` +
`chunks_text`, over the IO writer itself). -/

namespace FvapiProof.Json.Emit

open Fvapi.Json FvapiSpec.Json FvapiProof.Json

/-- The bytes they are. -/
def text : Blocks → List UInt8
  | .done => []
  | .byte b rest => b :: text (rest ())
  | .bytes b rest => b.data.toList ++ text (rest ())
  | .value v rest => canonical v ++ text (rest ())
  | .slice b i n rest => (b.data.toList.drop i).take n ++ text (rest ())

open FvapiProof.Bytes (size_toList)

theorem print_text (v : Value) : (print v).data.toList = canonical v := by
  rw [print, printTo_exact]
  rfl

@[simp] theorem fresh_data (n : Nat) : (ByteArray.emptyWithCapacity n).data = #[] := rfl

theorem size_eq : ∀ (b : Blocks) (total : Nat), b.size total = total + (text b).length
  | .done, _ => rfl
  | .byte _ rest, total => by
    simp only [Blocks.size, text, List.length_cons, size_eq (rest ())]
    omega
  | .bytes b rest, total => by
    simp only [Blocks.size, text, List.length_append, size_eq (rest ()), size_toList]
    omega
  | .value v rest, total => by
    simp only [Blocks.size, text, List.length_append, size_eq (rest ()), size_toList, print_text]
    omega
  | .slice b i n rest, total => by
    simp only [Blocks.size, text, List.length_append, size_eq (rest ()), List.length_take,
      List.length_drop, size_toList]
    omega

/-! ## The stream writes -/

/-- The arrays `Blocks.writeSlice` hands to the stream + the bytes it leaves pending. -/
def sliceChunks (limit : Nat) : List UInt8 → Nat → ByteArray → List ByteArray × ByteArray
  | b :: l, n + 1, out =>
    if limit ≤ (out.push b).size then
      (out.push b :: (sliceChunks limit l n (ByteArray.emptyWithCapacity limit)).1,
        (sliceChunks limit l n (ByteArray.emptyWithCapacity limit)).2)
    else sliceChunks limit l n (out.push b)
  | _, _, out => ([], out)

/-- The arrays `Blocks.write` hands to the stream, in order. -/
def chunks (limit : Nat) : Blocks → ByteArray → List ByteArray
  | .done, out => [out]
  | .byte b rest, out => pending (out.push b) (chunks limit (rest ()))
  | .bytes b rest, out => pending (out ++ b) (chunks limit (rest ()))
  | .value v rest, out => pending (printTo out v) (chunks limit (rest ()))
  | .slice b i n rest, out =>
    (sliceChunks limit (b.data.toList.drop i) n out).1 ++
      chunks limit (rest ()) (sliceChunks limit (b.data.toList.drop i) n out).2
where
  pending (out : ByteArray) (k : ByteArray → List ByteArray) : List ByteArray :=
    if limit ≤ out.size then out :: k (ByteArray.emptyWithCapacity limit) else k out

theorem io_assoc {α β γ : Type} (x : IO α) (f : α → IO β) (g : β → IO γ) :
    (x >>= f) >>= g = x >>= fun a => f a >>= g := by
  funext s
  show EST.bind (EST.bind x f) g s = EST.bind x (fun a => EST.bind (f a) g) s
  unfold EST.bind
  cases x s <;> rfl

theorem io_pure {α β : Type} (a : α) (f : α → IO β) : (pure a : IO α) >>= f = f a := rfl

theorem io_unit (x : IO Unit) : (x >>= fun _ => pure ()) = x := by
  funext s
  show EST.bind x (fun _ => pure ()) s = x s
  unfold EST.bind
  cases x s <;> rfl

theorem forM_append (f : ByteArray → IO Unit) : ∀ xs ys : List ByteArray,
    (xs ++ ys).forM f = xs.forM f >>= fun _ => ys.forM f
  | [], ys => (io_pure () fun _ => ys.forM f).symm
  | x :: xs, ys => by
    rw [List.cons_append]
    show (f x >>= fun _ => (xs ++ ys).forM f) = (f x >>= fun _ => xs.forM f) >>= _
    rw [forM_append f xs ys, io_assoc]

theorem flushed_bind {α : Type} (output : IO.FS.Stream) (limit : Nat) (out : ByteArray)
    (k : ByteArray → IO α) : Blocks.flushed output limit out >>= k =
      if limit ≤ out.size then output.write out >>= fun _ => k (ByteArray.emptyWithCapacity limit)
      else k out := by
  unfold Blocks.flushed
  by_cases h : limit ≤ out.size
  · simp only [h, ↓reduceIte]
    exact io_assoc _ _ _
  · simp only [h, ↓reduceIte]
    exact io_pure _ _

theorem writeSlice_eq (output : IO.FS.Stream) (limit : Nat) (b : ByteArray) :
    ∀ (n i : Nat) (out : ByteArray), Blocks.writeSlice output limit b i n out =
      (sliceChunks limit (b.data.toList.drop i) n out).1.forM output.write >>= fun _ =>
        pure (sliceChunks limit (b.data.toList.drop i) n out).2
  | 0, i, out => by
    have none : sliceChunks limit (b.data.toList.drop i) 0 out = ([], out) := by
      cases b.data.toList.drop i <;> rfl
    rw [none, Blocks.writeSlice]
    exact (io_pure () fun _ => pure _).symm
  | n + 1, i, out => by
    rw [Blocks.writeSlice]
    by_cases inside : i < b.size
    · rw [FvapiProof.Bytes.toList_drop b i inside, dite_eq_left inside, flushed_bind, sliceChunks]
      by_cases h : limit ≤ (out.push b[i]).size
      · simp only [h, ↓reduceIte, writeSlice_eq output limit b n (i + 1)]
        exact (io_assoc _ _ _).symm
      · simp only [h, ↓reduceIte, writeSlice_eq output limit b n (i + 1)]
    · rw [FvapiProof.Bytes.toList_drop_end b i (by omega), dite_eq_right inside]
      exact (io_pure () fun _ => pure _).symm

/-- The writer = its stream writes, in order. -/
theorem write_eq (output : IO.FS.Stream) (limit : Nat) : ∀ (b : Blocks) (out : ByteArray),
    b.write output limit out = (chunks limit b out).forM output.write
  | .done, out => (io_unit (output.write out)).symm
  | .byte b rest, out => by
    rw [Blocks.write, flushed_bind, chunks, chunks.pending]
    split <;> simp only [write_eq output limit (rest ())] <;> rfl
  | .bytes b rest, out => by
    rw [Blocks.write, flushed_bind, chunks, chunks.pending]
    split <;> simp only [write_eq output limit (rest ())] <;> rfl
  | .value v rest, out => by
    rw [Blocks.write, flushed_bind, chunks, chunks.pending]
    split <;> simp only [write_eq output limit (rest ())] <;> rfl
  | .slice b i n rest, out => by
    rw [Blocks.write, writeSlice_eq, chunks, forM_append, io_assoc]
    simp only [write_eq output limit (rest ())]
    rfl

theorem sliceChunks_text (limit : Nat) : ∀ (l : List UInt8) (n : Nat) (out : ByteArray),
    (sliceChunks limit l n out).1.flatMap (·.data.toList) ++
        (sliceChunks limit l n out).2.data.toList = out.data.toList ++ l.take n
  | [], _, _ => by simp [sliceChunks]
  | _ :: _, 0, _ => by simp [sliceChunks]
  | b :: l, n + 1, out => by
    rw [sliceChunks]
    split
    · have h := sliceChunks_text limit l n (ByteArray.emptyWithCapacity limit)
      simp only [List.flatMap_cons, List.append_assoc, h]
      simp
    · rw [sliceChunks_text limit l n (out.push b)]
      simp

/-- The stream writes, concatenated = the pending bytes, then the blocks'. -/
theorem chunks_text (limit : Nat) : ∀ (b : Blocks) (out : ByteArray),
    (chunks limit b out).flatMap (·.data.toList) = out.data.toList ++ text b
  | .done, out => by simp [chunks, text]
  | .byte b rest, out => by
    rw [chunks, chunks.pending]
    split <;> simp [chunks_text limit (rest ()), text]
  | .bytes b rest, out => by
    rw [chunks, chunks.pending]
    split <;> simp [chunks_text limit (rest ()), text]
  | .value v rest, out => by
    rw [chunks, chunks.pending]
    split <;> simp [chunks_text limit (rest ()), text, printTo_exact]
  | .slice b i n rest, out => by
    rw [chunks, List.flatMap_append, chunks_text limit (rest ()), ← List.append_assoc,
      sliceChunks_text, List.append_assoc, text]

/-! ## What a producer prints -/

/-- `e` writes exactly `t`, then the rest. -/
def Shows (e : Emit) (t : List UInt8) : Prop := ∀ rest, text (e rest) = t ++ text (rest ())

/-- Texts joined by commas, the first after a comma too when one is already out. -/
def joined : Bool → List (List UInt8) → List UInt8
  | _, [] => []
  | false, t :: ts => t ++ joined true ts
  | true, t :: ts => 0x2C :: t ++ joined true ts

/-- `xs` writes the elements `ts`, comma-separated, and tells the rest whether one is out. -/
def Joins (xs : Items) (ts : List (List UInt8)) : Prop :=
  ∀ out rest, text (xs out rest) = joined out ts ++ text (rest (out || !ts.isEmpty))

def Prints (e : Emit) (v : Value) : Prop := Shows e (canonical v)

def Lists (xs : Items) (vs : List Value) : Prop := Joins xs (vs.map canonical)

theorem joined_append : ∀ (out : Bool) (xs ys : List (List UInt8)),
    joined out (xs ++ ys) = joined out xs ++ joined (out || !xs.isEmpty) ys
  | out, [], ys => by simp [joined]
  | false, x :: xs, ys => by
    simp [joined, joined_append true xs ys]
  | true, x :: xs, ys => by
    simp [joined, joined_append true xs ys]

theorem joins_one {e : Emit} {t : List UInt8} (h : Shows e t) : Joins (.one e) [t] := by
  intro out rest
  cases out with
  | false => simpa [Items.one, joined] using h fun _ => rest true
  | true => simpa [Items.one, joined, text] using h fun _ => rest true

theorem joins_list {α : Type} {f : α → Items} {g : α → List (List UInt8)} :
    ∀ (l : List α), (∀ x ∈ l, Joins (f x) (g x)) → Joins (.list f l) (l.flatMap g)
  | [], _ => by
    intro out rest
    simp [Items.list, joined]
  | x :: xs, h => by
    intro out rest
    rw [Items.list, h x List.mem_cons_self,
      joins_list xs (fun y hy => h y (List.mem_cons_of_mem _ hy)), List.flatMap_cons,
      joined_append, List.append_assoc]
    cases g x <;> simp

theorem joins_iter {α β : Type} [Std.Iterator α Id β] [Std.Iterators.Finite α Id]
    {f : β → Items} {g : β → List (List UInt8)} (h : ∀ x, Joins (f x) (g x))
    (it : Std.Iter (α := α) β) : Joins (.iter f it) (it.toList.flatMap g) := by
  induction it using Std.Iter.inductSteps with
  | step it ihy ihs =>
    intro out rest
    rw [Items.iter, Std.Iter.toList_eq_match_step]
    simp only [text]
    show [] ++ _ = _
    rw [List.nil_append]
    cases it.step using Std.PlausibleIterStep.casesOn with
    | yield it' x hp =>
      simp only [List.flatMap_cons, joined_append, List.append_assoc]
      rw [h x, ihy hp]
      cases g x <;> simp
    | skip it' hp => exact ihs hp out rest
    | done hp => simp [joined]

theorem canonicalList_joined : ∀ vs : List Value,
    canonicalList vs = joined false (vs.map canonical)
  | [] => rfl
  | [v] => by simp [canonicalList, joined]
  | v :: w :: vs => by
    show canonical v ++ 0x2C :: canonicalList (w :: vs) = _
    rw [canonicalList_joined (w :: vs)]
    simp [joined]

theorem canonicalMembers_joined : ∀ ms : List (String × Value), canonicalMembers ms =
    joined false (ms.map fun m => strText m.1 ++ 0x3A :: canonical m.2)
  | [] => rfl
  | [(k, v)] => by simp [canonicalMembers, joined]
  | (k, v) :: m :: ms => by
    show strText k ++ 0x3A :: canonical v ++ 0x2C :: canonicalMembers (m :: ms) = _
    rw [canonicalMembers_joined (m :: ms)]
    simp [joined]

theorem prints_val (v : Value) : Prints (.val v) v := fun _ => rfl

theorem lists_one {e : Emit} {v : Value} (h : Prints e v) : Lists (.one e) [v] := joins_one h

theorem lists_list {α : Type} {f : α → Items} {g : α → List Value} (l : List α)
    (h : ∀ x ∈ l, Lists (f x) (g x)) : Lists (.list f l) (l.flatMap g) := by
  unfold Lists
  rw [List.map_flatMap]
  exact joins_list l h

theorem lists_iter {α β : Type} [Std.Iterator α Id β] [Std.Iterators.Finite α Id]
    {f : β → Items} {g : β → List Value} (h : ∀ x, Lists (f x) (g x))
    (it : Std.Iter (α := α) β) : Lists (.iter f it) (it.toList.flatMap g) := by
  unfold Lists
  rw [List.map_flatMap]
  exact joins_iter h it

theorem prints_array {xs : Items} {vs : List Value} (h : Lists xs vs) :
    Prints (.array xs) (.arr vs) := by
  intro rest
  simp only [Emit.array, text, h false, canonical, canonicalList_joined]
  simp

/-- Members that print values under the same keys. -/
inductive Members : List (String × Emit) → List (String × Value) → Prop
  | nil : Members [] []
  | cons (key : String) {e : Emit} {v : Value} {es vs} (h : Prints e v) (t : Members es vs) :
    Members ((key, e) :: es) ((key, v) :: vs)

theorem Members.paired {es : List (String × Emit)} {vs : List (String × Value)}
    (h : Members es vs) : ∃ ps : List (String × { p : Emit × Value // Prints p.1 p.2 }),
      es = ps.map (fun p => (p.1, p.2.1.1)) ∧ vs = ps.map fun p => (p.1, p.2.1.2) := by
  induction h with
  | nil => exact ⟨[], rfl, rfl⟩
  | @cons key e v es vs h _ ih =>
    obtain ⟨ps, he, hv⟩ := ih
    exact ⟨(key, ⟨(e, v), h⟩) :: ps, by rw [he]; rfl, by rw [hv]; rfl⟩

theorem sort_map {α β : Type} (f : α → β) (l : List (String × α)) :
    (l.map fun p => (p.1, f p.2)).mergeSort (fun a b => decide (a.1 ≤ b.1)) =
      (l.mergeSort fun a b => decide (a.1 ≤ b.1)).map fun p => (p.1, f p.2) :=
  (List.map_mergeSort (r := fun a b : String × α => decide (a.1 ≤ b.1))
    (s := fun a b : String × β => decide (a.1 ≤ b.1))
    (f := fun p : String × α => (p.1, f p.2)) fun _ _ _ _ => rfl).symm

theorem list_map {α β : Type} (f : β → Items) (h : α → β) : ∀ l : List α,
    Items.list f (l.map h) = Items.list (fun x => f (h x)) l
  | [] => rfl
  | x :: xs => by
    funext out rest
    rw [List.map_cons, Items.list, Items.list, list_map f h xs]

theorem shows_member (key : String) {e : Emit} {v : Value} (h : Prints e v) :
    Shows (.member key e) (strText key ++ 0x3A :: canonical v) := by
  intro rest
  simp only [Emit.member, text, h rest, canonical, List.append_assoc, List.cons_append]

theorem joins_member (key : String) (e : Emit) (v : Value) (h : Prints e v) :
    Joins (.one (.member key e)) [strText key ++ 0x3A :: canonical v] :=
  joins_one (shows_member key h)

theorem prints_object {es : List (String × Emit)} {vs : List (String × Value)}
    (h : Members es vs) : Prints (.object es) (Value.object vs) := by
  obtain ⟨ps, rfl, rfl⟩ := h.paired
  intro rest
  rw [Emit.object, Value.object, Value.sortMembers, sort_map (fun p => p.1.1) ps,
    sort_map (fun p => p.1.2) ps]
  generalize ps.mergeSort (fun a b => decide (a.1 ≤ b.1)) = sorted
  have shown : Joins (.list (fun p => .one (.member p.1 p.2.1.1)) sorted)
      (sorted.flatMap fun p => [strText p.1 ++ 0x3A :: canonical p.2.1.2]) :=
    joins_list sorted fun p _ => joins_member p.1 p.2.1.1 p.2.1.2 p.2.2
  rw [← List.map_eq_flatMap] at shown
  rw [list_map, text, shown false, canonical, canonicalMembers_joined, List.map_map, text]
  simp [Function.comp_def]

#print axioms size_eq
#print axioms write_eq
#print axioms chunks_text
#print axioms prints_array
#print axioms prints_object

end FvapiProof.Json.Emit
