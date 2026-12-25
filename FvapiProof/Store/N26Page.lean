import FvapiProof.Json.Size
import FvapiProof.Store.SurfacePrivate
import FvapiProof.Hash
import FvapiSpec.Store.Formats
import Fvapi.Store.DevTransfer
import Fvapi.Store.DevRender
import Fvapi.Store.ObservePage
import FvapiProof.Store.N26Pages

/-! Store walks SW-N26b/s (c1): a page's exact frame cost from counts alone. The canonical size of
a code-built object is the sum of its members' sizes (order-free: `Value.object` only permutes),
so a page's completed header = the empty page's + its items' list size + its blobs' list size —
`fitPage`'s per-item estimate is exact and its re-check never has to build the page. -/

namespace FvapiProof.Store.N26Page

open Fvapi.Json

/-- One member's printed size inside an object (key, colon, value). -/
def memberSize (m : String × Value) : Nat := strSize m.1 + 1 + printSize m.2

theorem listSize_closed : ∀ xs : List Value, listSize xs = (xs.map printSize).sum + (xs.length - 1)
  | [] => rfl
  | [v] => by simp [listSize]
  | v :: w :: vs => by
    have ih := listSize_closed (w :: vs)
    show printSize v + 1 + listSize (w :: vs) = _
    rw [ih]
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem membersSize_closed : ∀ ms : List (String × Value),
    membersSize ms = (ms.map memberSize).sum + (ms.length - 1)
  | [] => rfl
  | [(k, v)] => by simp [membersSize, memberSize]
  | (k, v) :: m :: ms => by
    have ih := membersSize_closed (m :: ms)
    show strSize k + 1 + printSize v + 1 + membersSize (m :: ms) = _
    rw [ih]
    simp only [List.map_cons, List.sum_cons, List.length_cons, memberSize]
    omega

/-- A code-built object's size: braces + its members' sizes + the commas between them (any
order: `Value.object` sorts, a permutation). -/
theorem printSize_object (ms : List (String × Value)) :
    printSize (Value.object ms) = 2 + (ms.map memberSize).sum + (ms.length - 1) := by
  have perm : (Value.sortMembers ms).Perm ms := List.mergeSort_perm _ _
  show membersSize (Value.sortMembers ms) + 2 = _
  rw [membersSize_closed, (perm.map memberSize).sum_nat, perm.length_eq]
  omega

theorem printSize_arr (xs : List Value) : printSize (.arr xs) = listSize xs + 2 := rfl

open Fvapi.Store

open private Fvapi.Store.DevProtocol.attachmentMeta from Fvapi.Store.DevProtocol
open private Fvapi.Store.DevTransfer.metaSize from Fvapi.Store.DevTransfer

/-- A code-built object's completed header: the same members (no `blobs` among them) + the blobs
list. -/
theorem completeHeader_object (ms : List (String × Value))
    (atts : List DevProtocol.Attachment) :
    DevProtocol.completeHeader (Value.object ms) atts =
      .ok (Value.object ((Value.sortMembers ms).filter (fun field => field.1 != "blobs") ++
        [("blobs", .arr (atts.map Fvapi.Store.DevProtocol.attachmentMeta))])) := rfl

/-- The completed header of a wrapped page: a constant + the page's size + the blobs list's. -/
theorem pageHeader_size (page : Value) (atts : List DevProtocol.Attachment) :
    DevProtocol.completeHeader (DevRender.ok "diagnostic-page" page) atts =
      .ok (Value.object ((Value.sortMembers [("op", .str "diagnostic-page"),
        ("decision", .str "ok"), ("result", page)]).filter (fun field => field.1 != "blobs") ++
        [("blobs", .arr (atts.map Fvapi.Store.DevProtocol.attachmentMeta))])) := rfl

/-- The wrapped page header's size without its page and blobs list. -/
def pageHeaderBase : Nat :=
  2 + (strSize "op" + 1 + printSize (.str "diagnostic-page")) +
    (strSize "decision" + 1 + printSize (.str "ok")) + (strSize "result" + 1) +
    (strSize "blobs" + 1 + 2) + 3

theorem pageHeader_printSize (page : Value) (atts : List DevProtocol.Attachment) :
    printSize (Value.object ((Value.sortMembers [("op", .str "diagnostic-page"),
        ("decision", .str "ok"), ("result", page)]).filter (fun field => field.1 != "blobs") ++
        [("blobs", .arr (atts.map Fvapi.Store.DevProtocol.attachmentMeta))])) =
      pageHeaderBase + printSize page +
        listSize (atts.map Fvapi.Store.DevProtocol.attachmentMeta) := by
  have perm : (Value.sortMembers [("op", Value.str "diagnostic-page"),
      ("decision", Value.str "ok"), ("result", page)]).Perm
      [("op", .str "diagnostic-page"), ("decision", .str "ok"), ("result", page)] :=
    List.mergeSort_perm _ _
  have filt : (Value.sortMembers [("op", Value.str "diagnostic-page"),
      ("decision", Value.str "ok"), ("result", page)]).filter (fun field => field.1 != "blobs") =
      Value.sortMembers [("op", Value.str "diagnostic-page"),
      ("decision", Value.str "ok"), ("result", page)] := by
    apply List.filter_eq_self.mpr
    intro f hf
    have hm := perm.mem_iff.mp hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> rfl
  rw [filt, printSize_object, List.map_append, List.sum_append, List.length_append,
    (perm.map memberSize).sum_nat, perm.length_eq]
  simp only [memberSize, printSize_arr, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, List.length_cons, List.length_nil, pageHeaderBase]
  omega

/-- A page's size = the same page with no items + its items' list size. -/
theorem pageValue_printSize (t : DevTransfer.Transfer) (sect : DevTransfer.Section)
    (pos c : Nat) (xs : List Value) :
    printSize (DevTransfer.pageValue t sect pos c (some xs)) =
      printSize (DevTransfer.pageValue t sect pos c (some [])) + listSize xs := by
  unfold DevTransfer.pageValue
  rw [printSize_object, printSize_object]
  split <;> simp [memberSize, printSize_arr, listSize] <;> omega

/-- The frozen page cost of a wrapped page: the header base + the page + the blobs list; the data
bytes = the attachments' sizes. -/
theorem pageCost_eq (page : Value) (atts : List DevProtocol.Attachment) :
    DevTransfer.pageCost (DevRender.ok "diagnostic-page" page) atts =
      some (pageHeaderBase + printSize page +
          listSize (atts.map Fvapi.Store.DevProtocol.attachmentMeta),
        (atts.map fun attachment => attachment.data.size).sum) := by
  unfold DevTransfer.pageCost
  rw [pageHeader_size]
  simp only [← FvapiProof.Json.Size.printSize_eq, pageHeader_printSize]

theorem charSize_alpha : ∀ n < 16, charSize (FvapiSpec.Hash.hexAlphabet.getD n '?') = 1 := by
  decide

theorem foldl_charSize_sum (cs : List Char) (n : Nat) :
    cs.foldl (fun total c => total + charSize c) n = n + (cs.map charSize).sum := by
  induction cs generalizing n with
  | nil => simp
  | cons c cs ih =>
    rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]
    omega

theorem hexChars_charSize : ∀ xs : List UInt8,
    ((FvapiSpec.Hash.hexChars xs).map charSize).sum = 2 * xs.length
  | [] => rfl
  | x :: xs => by
    have h1 := charSize_alpha (x.toNat / 16) (by have := x.toNat_lt; omega)
    have h2 := charSize_alpha (x.toNat % 16) (Nat.mod_lt _ (by omega))
    have ih := hexChars_charSize xs
    simp only [FvapiSpec.Hash.hexChars, List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons] at ih ⊢
    rw [h1, h2]
    omega

/-- A hex rendering's printed size: two characters per byte + the quotes. -/
theorem strSize_hex (b : ByteArray) : strSize (Fvapi.Hash.hex b) = 2 + 2 * b.size := by
  unfold strSize
  rw [String.foldl_eq_foldl_toList, foldl_charSize_sum, FvapiProof.Hash.hex_exact,
    hexChars_charSize, Array.length_toList, ByteArray.size]

theorem strSize_zeros : strSize (String.ofList (List.replicate 64 '0')) = 66 := by
  unfold strSize
  rw [String.foldl_eq_foldl_toList, foldl_charSize_sum, String.toList_ofList, List.map_replicate]
  have h : charSize '0' = 1 := by decide
  rw [h]
  rfl

/-- An attachment's blobs entry prints exactly as `fitPage`'s fixed-width estimate (the digest
is 64 hex characters whatever the bytes: the E-A28 native output shape). -/
theorem attachmentMeta_printSize (shape : FvapiSpec.Store.Formats.Sha256Output32)
    (attachment : DevProtocol.Attachment) (h : attachment.data.size ≤ Fvapi.Store.maxNumber) :
    printSize (Fvapi.Store.DevProtocol.attachmentMeta attachment) =
      Fvapi.Store.DevTransfer.metaSize attachment.id attachment.data.size := by
  unfold Fvapi.Store.DevProtocol.attachmentMeta Fvapi.Store.DevTransfer.metaSize
  rw [← FvapiProof.Json.Size.printSize_eq, printSize_object, printSize_object]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
    List.length_nil, memberSize]
  rw [show printSize (Value.str (Fvapi.Hash.hex (Fvapi.Hash.sha256 attachment.data))) =
      strSize (Fvapi.Hash.hex (Fvapi.Hash.sha256 attachment.data)) from rfl,
    show printSize (Value.str (String.ofList (List.replicate 64 '0'))) =
      strSize (String.ofList (List.replicate 64 '0')) from rfl,
    strSize_hex, shape _ h, strSize_zeros]

open Fvapi.Store.ObservePage

/-- A window page's size = the same page with no items + its items' list size. -/
theorem pageValueOf_printSize (id name : String) (total position count : Nat) (xs : List Value) :
    printSize (pageValueOf id name total position count xs) =
      printSize (pageValueOf id name total position count []) + listSize xs := by
  unfold pageValueOf
  rw [printSize_object, printSize_object]
  split <;> simp [memberSize, printSize_arr, listSize] <;> omega

theorem headerBase_eq (id name : String) (total position count : Nat) :
    headerBase id name total position count =
      pageHeaderBase + printSize (pageValueOf id name total position count []) := by
  unfold headerBase
  rw [pageHeader_size]
  show printSize _ = _
  rw [pageHeader_printSize]
  rfl

/-- A window page's exact frame cost: its counted header base + its items' list size + its blobs
list's size; the data bytes = the attachments' sizes. -/
theorem windowPageCost (id name : String) (total position count : Nat) (xs : List Value)
    (atts : List DevProtocol.Attachment) :
    DevTransfer.pageCost
      (DevRender.ok "diagnostic-page" (pageValueOf id name total position count xs)) atts =
      some (headerBase id name total position count + listSize xs +
        listSize (atts.map Fvapi.Store.DevProtocol.attachmentMeta),
        (atts.map fun attachment => attachment.data.size).sum) := by
  rw [pageCost_eq, pageValueOf_printSize, headerBase_eq]
  congr 2
  omega

/-- The counted fit at count `j` of a window `W` with parts `P` (sums over the first j). -/
def fitsW (id name : String) (total position limit : Nat) (attached : Bool) (W : List Value)
    (P : List DevTransfer.Part) (j : Nat) : Bool :=
  let c := costAt id name total position attached j ((W.take j).map printSize).sum
    (((P.take j).zipIdx).map fun e => metaBytes (position + e.2 + 1) e.1.2).sum
    ((P.take j).map (·.2)).sum
  decide (c.1 ≤ limit ∧ c.1 + c.2 ≤ limit)

theorem zipIdx_append_single {α : Type} (l : List α) (a : α) :
    (l ++ [a]).zipIdx = l.zipIdx ++ [(a, l.length)] := by
  simp [List.zipIdx_append]

/-- The scan from any processed prefix: the last count (so far) whose counted page fits. -/
theorem scan_eq (id name : String) (total position limit : Nat) (attached : Bool) :
    ∀ (W' : List Value) (P' : List DevTransfer.Part) (pre : List Value)
      (preP : List DevTransfer.Part) (best : Option Nat),
    (preP.length = pre.length ∨ P' = []) → preP.length ≤ pre.length →
    scan id name total position limit attached (pre.length + 1) (pre.map printSize).sum
        ((preP.zipIdx).map fun e => metaBytes (position + e.2 + 1) e.1.2).sum
        (preP.map (·.2)).sum best W' P' =
      (List.range' (pre.length + 1) W'.length).foldl (fun b j =>
        if fitsW id name total position limit attached (pre ++ W') (preP ++ P') j then some j
        else b) best
  | [], _, _, _, _, _, _ => by simp [scan]
  | w :: W', P', pre, preP, best, aligned, hle => by
    have tw : (pre ++ w :: W').take (pre.length + 1) = pre ++ [w] := by
      rw [List.take_append, List.take_of_length_le (by omega)]
      simp
    match P', aligned with
    | [], _ =>
      have tp : (preP ++ []).take (pre.length + 1) = preP := by
        rw [List.append_nil, List.take_of_length_le (by omega)]
      have ih := scan_eq id name total position limit attached W' [] (pre ++ [w]) preP
        (if fitsW id name total position limit attached (pre ++ w :: W') (preP ++ [])
          (pre.length + 1) then some (pre.length + 1) else best) (Or.inr rfl)
        (by simp; omega)
      simp only [List.length_append, List.length_singleton, List.map_append, List.map_cons,
        List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero,
        List.append_assoc, List.singleton_append] at ih
      simp only [scan, List.length_cons, List.range'_succ, List.foldl_cons]
      rw [← ih]
      simp only [fitsW, tw, tp, List.map_append, List.map_cons, List.map_nil, List.sum_append,
        List.sum_cons, List.sum_nil, Nat.add_zero, decide_eq_true_eq]
    | p :: P'', aligned =>
      have hl : preP.length = pre.length := by
        rcases aligned with h | h
        · exact h
        · cases h
      have tp : (preP ++ p :: P'').take (pre.length + 1) = preP ++ [p] := by
        rw [List.take_append, List.take_of_length_le (by omega), hl]
        simp
      have ih := scan_eq id name total position limit attached W' P'' (pre ++ [w]) (preP ++ [p])
        (if fitsW id name total position limit attached (pre ++ w :: W') (preP ++ p :: P'')
          (pre.length + 1) then some (pre.length + 1) else best) (Or.inl (by simp [hl]))
        (by simp [hl])
      simp only [List.length_append, List.length_singleton, List.map_append, List.map_cons,
        List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero,
        List.append_assoc, List.singleton_append, zipIdx_append_single] at ih
      simp only [scan, List.length_cons, List.range'_succ, List.foldl_cons]
      rw [hl] at ih
      rw [← ih]
      simp only [fitsW, tw, tp, List.map_append, List.map_cons, List.map_nil, List.sum_append,
        List.sum_cons, List.sum_nil, Nat.add_zero, zipIdx_append_single, hl, decide_eq_true_eq,
        Nat.add_assoc]

/-- The page count over a window: 0 at the terminal page, else the last count in 1…n whose
counted page fits (n = the window's items up to the page's bound). -/
theorem pageCount_eq (id name : String) (total position limit : Nat) (W : List Value)
    (P : List DevTransfer.Part) :
    pageCount id name total position limit W P =
      if total ≤ position then some 0
      else (List.range' 1 (W.take (min (total - position) DevTransfer.pageItems)).length).foldl
        (fun b j => if fitsW id name total position limit (!P.isEmpty)
          (W.take (min (total - position) DevTransfer.pageItems)) P j then some j else b) none := by
  unfold pageCount
  split
  · rfl
  · have h := scan_eq id name total position limit (!P.isEmpty)
      (W.take (min (total - position) DevTransfer.pageItems)) P [] [] none
      (by cases P <;> simp) (by simp)
    simp only [List.length_nil, Nat.zero_add, List.map_nil, List.sum_nil, List.zipIdx_nil,
      List.nil_append] at h
    exact h

/-- A last-fit fold's result: a fitting count with no fitting count after it, or no fitting count
at all. -/
theorem lastFit_spec (p : Nat → Bool) : ∀ (s n : Nat) (b : Option Nat),
    ((List.range' s n).foldl (fun b j => if p j then some j else b) b = none →
      b = none ∧ ∀ j, s ≤ j → j < s + n → p j = false) ∧
    (∀ k, (List.range' s n).foldl (fun b j => if p j then some j else b) b = some k →
      (b = some k ∧ ∀ j, s ≤ j → j < s + n → p j = false) ∨
      (s ≤ k ∧ k < s + n ∧ p k = true ∧ ∀ j, k < j → j < s + n → p j = false))
  | s, 0, b => by
    simp only [List.range'_zero, List.foldl_nil, Nat.add_zero]
    exact ⟨fun h => ⟨h, fun j h1 h2 => absurd h2 (by omega)⟩,
      fun k h => Or.inl ⟨h, fun j h1 h2 => absurd h2 (by omega)⟩⟩
  | s, n + 1, b => by
    rw [List.range'_succ, List.foldl_cons]
    obtain ⟨ihn, ihs⟩ := lastFit_spec p (s + 1) n (if p s then some s else b)
    refine ⟨fun h => ?_, fun k h => ?_⟩
    · obtain ⟨hb, hall⟩ := ihn h
      by_cases hs : p s
      · simp [hs] at hb
      · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hb
        refine ⟨hb, fun j hj1 hj2 => ?_⟩
        by_cases e : j = s
        · subst e; simpa using hs
        · exact hall j (by omega) (by omega)
    · rcases ihs k h with ⟨hb, hall⟩ | ⟨h1, h2, h3, h4⟩
      · by_cases hs : p s
        · simp only [hs, ↓reduceIte, Option.some.injEq] at hb
          subst hb
          right
          exact ⟨Nat.le_refl _, by omega, hs, fun j hj1 hj2 => hall j (by omega) (by omega)⟩
        · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hb
          left
          refine ⟨hb, fun j hj1 hj2 => ?_⟩
          by_cases e : j = s
          · subst e; simpa using hs
          · exact hall j (by omega) (by omega)
      · right
        exact ⟨by omega, by omega, h3, fun j hj1 hj2 => h4 j hj1 (by omega)⟩

theorem partBytes_go_size : ∀ (l : List UInt8) (n : Nat) (out : ByteArray),
    (DevTransfer.partBytes.go l n out).size = out.size + min n l.length
  | _, 0, out => by simp [DevTransfer.partBytes.go]
  | [], _ + 1, out => by simp [DevTransfer.partBytes.go]
  | b :: l, n + 1, out => by
    rw [DevTransfer.partBytes.go, partBytes_go_size l n (out.push b)]
    simp only [ByteArray.size_push, List.length_cons]
    omega

theorem partBytes_size (part : DevTransfer.Part) :
    (DevTransfer.partBytes part).size = min part.2 part.1.length := by
  unfold DevTransfer.partBytes
  rw [partBytes_go_size]
  have h0 : (ByteArray.emptyWithCapacity part.2).size = 0 := rfl
  rw [h0, Nat.zero_add]

theorem metaBytes_eq (n bytes : Nat) :
    metaBytes n bytes = Fvapi.Store.DevTransfer.metaSize (DevTransfer.hex32 n) bytes := by
  unfold metaBytes Fvapi.Store.DevTransfer.metaSize
  rw [FvapiProof.Json.Size.printSize_eq]

/-- The blobs list of a window page's attachments: their fixed-width entries + the commas. -/
theorem metas_listSize (shape : FvapiSpec.Store.Formats.Sha256Output32) (position : Nat) :
    ∀ (ps : List (DevTransfer.Part × Nat)),
    (∀ e ∈ ps, e.1.2 ≤ e.1.1.length ∧ e.1.2 ≤ Fvapi.Store.maxNumber) →
    ((ps.map fun e => (⟨DevTransfer.hex32 (position + e.2 + 1), DevTransfer.partBytes e.1⟩ :
        DevProtocol.Attachment)).map Fvapi.Store.DevProtocol.attachmentMeta).map printSize =
      ps.map fun e => metaBytes (position + e.2 + 1) e.1.2
  | [], _ => rfl
  | e :: ps, h => by
    have he := h e List.mem_cons_self
    have hsz : (DevTransfer.partBytes e.1).size = e.1.2 := by
      rw [partBytes_size]
      omega
    simp only [List.map_cons]
    rw [metas_listSize shape position ps fun e' h' => h e' (List.mem_cons_of_mem _ h'),
      attachmentMeta_printSize shape _ (by simp only [hsz]; exact he.2), hsz, metaBytes_eq]

/-- A window page's attachments: its first `j` parts, ids from the page position. -/
def windowAtts (position : Nat) (P : List DevTransfer.Part) (j : Nat) :
    List DevProtocol.Attachment :=
  ((P.take j).zipIdx).map fun e =>
    ⟨DevTransfer.hex32 (position + e.2 + 1), DevTransfer.partBytes e.1⟩

/-- The counted cost at count `j` = the exact frame cost of the window page with its first `j`
items and parts (`pageCount` decides on the page's real header + data bytes). -/
theorem windowCost_counted (shape : FvapiSpec.Store.Formats.Sha256Output32) (id name : String)
    (total position : Nat) (W : List Value) (P : List DevTransfer.Part) (j : Nat) (hj : 1 ≤ j)
    (hW : j ≤ W.length)
    (hP : P = [] ∨ (j ≤ P.length ∧
      ∀ part ∈ P.take j, part.2 ≤ part.1.length ∧ part.2 ≤ Fvapi.Store.maxNumber)) :
    DevTransfer.pageCost
      (DevRender.ok "diagnostic-page" (pageValueOf id name total position j (W.take j)))
      (windowAtts position P j) =
      some (costAt id name total position (!P.isEmpty) j ((W.take j).map printSize).sum
        (((P.take j).zipIdx).map fun e => metaBytes (position + e.2 + 1) e.1.2).sum
        ((P.take j).map (·.2)).sum) := by
  rw [windowPageCost, listSize_closed, List.length_take, Nat.min_eq_left hW]
  unfold costAt windowAtts
  rcases hP with rfl | ⟨hlen, hparts⟩
  · simp [listSize]
    omega
  · have hne : P ≠ [] := by
      intro h; subst h; simp at hlen; omega
    have hzip : ∀ e ∈ (P.take j).zipIdx, e.1.2 ≤ e.1.1.length ∧ e.1.2 ≤ Fvapi.Store.maxNumber :=
      fun e he => hparts e.1 (FvapiProof.Store.N26Pages.mem_zipIdx_fst he)
    rw [List.map_map, listSize_closed, List.map_map]
    have hm := metas_listSize shape position (P.take j).zipIdx hzip
    simp only [List.map_map] at hm
    rw [hm]
    simp only [List.length_map, List.length_zipIdx, List.length_take, Nat.min_eq_left hlen]
    have hd : ((P.take j).zipIdx.map fun e =>
        (DevTransfer.partBytes e.1).size) = (P.take j).map (·.2) := by
      rw [← FvapiProof.Store.N26Pages.zipIdx_map_fst (·.2) (P.take j) 0]
      apply List.map_congr_left
      intro e he
      rw [partBytes_size]
      have := hzip e he
      omega
    have hb : (!P.isEmpty) = true := by
      cases P with
      | nil => exact absurd rfl hne
      | cons _ _ => rfl
    simp only [hb, ↓reduceIte, List.map_map, Function.comp_def]
    rw [hd]
    simp only [Option.some.injEq, Prod.mk.injEq]
    exact ⟨by omega, trivial⟩

end FvapiProof.Store.N26Page
