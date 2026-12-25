import Fvapi.Store.CostPut
import FvapiProof.Store.CostTree
import FvapiProof.Store.CostRead
import FvapiProof.Store.CostDecode
import FvapiProof.Store.SurfacePrivate

/-! E-A40 putRecord slice (iv): the twin erases to `putRecord`; its charge fits `putRecordBound` of
the encoded size + the map's entry count. Printed cells ≤ printed bytes for every value (not only
decoded ones: `encodeRecord` prints a code-built envelope); the decode re-read = 2a's record bound;
the insert path = the TreeMap slice's bound, on the actual object map. -/

namespace FvapiProof.Store.CostPut

open Fvapi.Json FvapiSpec.Json Fvapi.Store Fvapi.Store.Cost
open FvapiProof.Store.Cost FvapiProof.Store.CostJson FvapiProof.Store.CostGraph
open FvapiProof.Store.CostBound FvapiProof.Store.CostPrint FvapiProof.Store.CostRead
open FvapiProof.Store.CostDecode FvapiProof.Store.CostTree

theorem putRecordTwin_fst (nodes : Nat) (data : CandidateData) (kind : Kind) (p : Value) :
    (putRecordTwin nodes data kind p).1 = data.putRecord sha256 kind p := rfl

/-! ### Printed cells ≤ printed bytes, any value -/

theorem strCells_le (s : String) : strCells s + 2 ≤ (strText s).length := by
  have h : ∀ cs : List Char, (cs.map pushCharCells).sum ≤ (cs.flatMap escapeChar).length := by
    intro cs
    induction cs with
    | nil => simp
    | cons c cs ih =>
      have h₁ := pushCharCells_le c
      have h₂ := escape_length_ge c
      simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append]
      omega
  have := h s.toList
  simp only [strCells, strText, List.length_cons, List.length_append, List.length_nil]
  omega

theorem canonicalList_cons_ge (v : Value) (vs : List Value) :
    (canonical v).length + (canonicalList vs).length ≤ (canonicalList (v :: vs)).length := by
  cases vs with
  | nil => simp [canonicalList]
  | cons w ws => simp [canonicalList] <;> omega

theorem canonicalMembers_cons_ge (k : String) (v : Value) (ms : List (String × Value)) :
    (strText k).length + (canonical v).length + (canonicalMembers ms).length ≤
      (canonicalMembers ((k, v) :: ms)).length := by
  cases ms with
  | nil => simp [canonicalMembers] <;> omega
  | cons m ms' => obtain ⟨k', v'⟩ := m; simp [canonicalMembers] <;> omega

mutual
theorem cells_le_canonical : ∀ v : Value, cells v ≤ (canonical v).length
  | .null => by simp [cells]
  | .bool _ => by simp [cells]
  | .int n => by
    simp only [cells, canonical, intText, List.length_append, List.length_map]
    omega
  | .str s => by
    have := strCells_le s
    simp only [cells, canonical]
    omega
  | .arr xs => by
    have := cellsList_le_canonical xs
    simp only [cells, canonical, List.length_cons, List.length_append, List.length_nil]
    omega
  | .obj ms => by
    have := cellsMembers_le_canonical ms
    simp only [cells, canonical, List.length_cons, List.length_append, List.length_nil]
    omega
theorem cellsList_le_canonical : ∀ xs : List Value, cellsList xs ≤ (canonicalList xs).length
  | [] => by simp [cellsList]
  | v :: vs => by
    have h₁ := cells_le_canonical v
    have h₂ := cellsList_le_canonical vs
    have h₃ := canonicalList_cons_ge v vs
    simp only [cellsList]
    omega
theorem cellsMembers_le_canonical :
    ∀ ms : List (String × Value), cellsMembers ms ≤ (canonicalMembers ms).length
  | [] => by simp [cellsMembers]
  | (k, v) :: ms => by
    have h₁ := strCells_le k
    have h₂ := cells_le_canonical v
    have h₃ := cellsMembers_le_canonical ms
    have h₄ := canonicalMembers_cons_ge k v ms
    simp only [cellsMembers]
    omega
end

theorem print_size (v : Value) : (print v).size = (canonical v).length := by
  have := congrArg List.length (FvapiProof.Json.print_exact v)
  rw [Array.length_toList] at this
  exact this

theorem cells_le_print (v : Value) : cells v ≤ (print v).size :=
  print_size v ▸ cells_le_canonical v

theorem encode_length (kind : Kind) (p : Value) :
    (encodeRecord kind p).length = (print (makeEnvelope kind p)).size := by
  simp only [encodeRecord, Array.length_toList]
  rfl

/-! ### The region's parts -/

theorem encodeRecordCharge_le (kind : Kind) (p : Value) :
    encodeRecordCharge kind p ≤ encodeBound (encodeRecord kind p).length := by
  have hc := cells_le_print (makeEnvelope kind p)
  have hb := bigs_le (makeEnvelope kind p)
  have hx := printExtra_le (makeEnvelope kind p)
  rw [encode_length]
  simp only [encodeRecordCharge, encodeBound, printCharge]
  simp only [le_def, add_objects, add_others, add_bytes, times_objects, times_others, times_bytes,
    cell_objects, cell_others, cell_bytes] at hx ⊢
  omega

theorem refValid_le (r : AnyRecordRef) : refValidCharge (.record r) ≤ validBound := by
  unfold refValidCharge validBound
  refine add_le_add' ?_ ?_
  · unfold hexCheckCharge
    split
    · next h => exact stringData_cap (Nat.le_of_eq h)
    · exact empty_le _
  · split
    · exact le_rfl' _
    · exact empty_le _

theorem insertObjectCharge_le (nodes : Nat) (data : CandidateData) (ref : ObjectRef)
    (bytes : List UInt8) (hnodes : times nodes treeNode ≤ insertBound data.objectCount) :
    insertObjectCharge nodes data ref bytes ≤ insertObjectBound data.objectCount := by
  unfold insertObjectCharge insertObjectBound
  refine add_le_add' (le_rfl' _) ?_
  split
  · refine le_trans' ?_ (le_add_left' _ _)
    refine add_le_add' (le_rfl' _) ?_
    split
    · exact le_rfl' _
    · exact empty_le _
  · refine le_trans' ?_ (le_add_right' _ _)
    exact add_le_add' (add_le_add' (add_le_add' hnodes (le_rfl' _)) (le_rfl' _)) (le_rfl' _)

/-- The putRecord region fits its bound, given the insert path's tree bound. -/
theorem putRecord_le_bound (nodes : Nat) (data : CandidateData) (kind : Kind) (p : Value)
    (hnodes : times nodes treeNode ≤ insertBound data.objectCount) :
    putRecordCharge nodes data kind p ≤
      putRecordBound kind (encodeRecord kind p).length data.objectCount := by
  have he := encodeRecordCharge_le kind p
  have hv := refValid_le ⟨kind, sha256 (encodeRecord kind p), (encodeRecord kind p).length⟩
  dsimp only [putRecordCharge, putRecordBound]
  refine add_le_add' (add_le_add' (add_le_add' (add_le_add' he (le_rfl' _)) (le_rfl' _)) hv) ?_
  split
  · exact empty_le _
  · rw [add_assoc' (recordReadBound kind _) box1]
    refine add_le_add' (le_trans' (le_add_right' _ _) (recordRead_le decode_le kind _)) ?_
    split
    · exact add_le_add' (le_rfl' _) (insertObjectCharge_le nodes data _ _ hnodes)
    · exact empty_le _
    · exact le_add_right' _ _

/-! ### The actual object map -/

open private Fvapi.Store.CandidateData.objects Fvapi.Store.objectAddress
  Fvapi.Store.objectCompare from Fvapi.Store.Candidates

/-- The insert path of `ref` on the actual object map (the TreeMap slice's twin). -/
def insertNodes (data : CandidateData) (ref : ObjectRef) (bytes : List UInt8) : Nat :=
  (@insertTwin _ (fun _ => List UInt8) ⟨Fvapi.Store.objectCompare⟩
    (Fvapi.Store.objectAddress (objectKey ref)) bytes
    (Fvapi.Store.CandidateData.objects data).inner.inner).2

theorem insertNodes_le (data : CandidateData) (ref : ObjectRef) (bytes : List UInt8) :
    times (insertNodes data ref bytes) treeNode ≤ insertBound data.objectCount :=
  (treeMap_insert (Fvapi.Store.CandidateData.objects data) _ bytes).2

/-- E-A40 putRecord region: the compiled charge on the actual object map fits the bound of the
encoded size + the map's entry count alone. -/
theorem putRecord_bound (data : CandidateData) (kind : Kind) (p : Value) :
    putRecordCharge (insertNodes data (.record ⟨kind, sha256 (encodeRecord kind p),
        (encodeRecord kind p).length⟩) (encodeRecord kind p)) data kind p ≤
      putRecordBound kind (encodeRecord kind p).length data.objectCount :=
  putRecord_le_bound _ data kind p (insertNodes_le _ _ _)

/-! ### Monotonicity in the encoded size + the map's entry count

C20: a preaccept envelope stays flat across the queue sequence only when charged at class maxima of
`m` and `n` (the insert term steps at n = 4, 16, 64, …); these make that charge sound. -/

open FvapiProof.Store.CostEdges

theorem max_mono' {a b c d : Charge} (h₁ : a ≤ c) (h₂ : b ≤ d) : a.max b ≤ c.max d :=
  max_le' (le_trans' h₁ (le_max_left' c d)) (le_trans' h₂ (le_max_right' c d))

theorem minDiv_mono (hi d : Nat) {n m : Nat} (h : n ≤ m) :
    Nat.min hi (n / d) ≤ Nat.min hi (m / d) :=
  Nat.le_min.mpr ⟨Nat.min_le_left _ _,
    Nat.le_trans (Nat.min_le_right _ _) (Nat.div_le_div_right h)⟩

/-- Splits sums + maxima of charges and closes each leaf by reflexivity or a size step in
context; reducible transparency keeps the leaf checks off the well-founded charge definitions
(default transparency hits the recursion limit). -/
local macro "charge_mono" : tactic => `(tactic| repeat' (with_reducible first
  | exact le_rfl' _
  | assumption
  | exact times_le_times (by assumption) _
  | exact rateAt_mono _ (by assumption)
  | exact zipIdxCharge_mono (by assumption)
  | exact toByteArrayCharge_mono (by assumption)
  | apply max_mono'
  | apply add_le_add'))

theorem targetsBound_mono {n m : Nat} (h : n ≤ m) : targetsBound n ≤ targetsBound m :=
  targets_mono (minDiv_mono _ _ h)

theorem localBound_mono (kind : Kind) {n m : Nat} (h : n ≤ m) :
    localBound kind n ≤ localBound kind m := by
  have hk := minDiv_mono 1024 (minValid segmentItem + 1) h
  have hc := minDiv_mono 1024 (minValid edgeSchema + 1) h
  have ht := targetsBound_mono h
  cases kind <;> simp only [localBound] <;> charge_mono

theorem printBound_mono {n m : Nat} (h : n ≤ m) : printBound n ≤ printBound m := by
  have hp : printedBound n ≤ printedBound m := by unfold printedBound; omega
  unfold printBound
  charge_mono

theorem recordReadBound_mono (kind : Kind) {n m : Nat} (h : n ≤ m) :
    recordReadBound kind n ≤ recordReadBound kind m := by
  have hp := printBound_mono h
  have hl := localBound_mono kind h
  unfold recordReadBound
  charge_mono

theorem encodeBound_mono {n m : Nat} (h : n ≤ m) : encodeBound n ≤ encodeBound m := by
  have hd : n / 10 ≤ m / 10 := Nat.div_le_div_right h
  have ha : arrayObj n ≤ arrayObj m := by
    simp only [arrayObj, le_def]
    omega
  unfold encodeBound
  charge_mono

theorem sha256Charge_mono {n m : Nat} (h : n ≤ m) : sha256Charge n ≤ sha256Charge m := by
  unfold sha256Charge
  charge_mono

theorem heightBound_mono {n m : Nat} (h : n ≤ m) : heightBound n ≤ heightBound m := by
  have hl : Nat.log2 n ≤ Nat.log2 m := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [Nat.log2_zero]
      exact Nat.zero_le _
    · exact (Nat.le_log2 (by omega)).2 (Nat.le_trans (Nat.log2_self_le (by omega)) h)
  have := Nat.div_le_div_right (c := 2) hl
  unfold heightBound
  omega

theorem insertBound_mono {n m : Nat} (h : n ≤ m) : insertBound n ≤ insertBound m := by
  have := heightBound_mono h
  exact times_le_times (by omega) _

theorem insertObjectBound_mono {n m : Nat} (h : n ≤ m) :
    insertObjectBound n ≤ insertObjectBound m := by
  have hi := insertBound_mono h
  unfold insertObjectBound
  charge_mono

/-- `putRecordBound` is monotone in the encoded size and in the map's entry count. -/
theorem putRecordBound_mono (kind : Kind) {m m' n n' : Nat} (hm : m ≤ m') (hn : n ≤ n') :
    putRecordBound kind m n ≤ putRecordBound kind m' n' := by
  have he := encodeBound_mono hm
  have hs := sha256Charge_mono hm
  have hr := recordReadBound_mono kind hm
  have hi := insertObjectBound_mono hn
  unfold putRecordBound
  charge_mono

end FvapiProof.Store.CostPut
