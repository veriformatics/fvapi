import FvapiProof.Json.Stream
import FvapiProof.Store.N26Page
import FvapiProof.Store.N26Lazy
import FvapiProof.Store.N26Rows
import FvapiProof.Store.N26Writer
import Fvapi.Store.ObservePage

/-! Store walks SW-N26s c1 + c2: the frame generator `ObserveEmit.step`, drained, = the bytes its
pieces owe (`drainP_eq`) and every run ends (`step_spec`); a page plan's drained bytes = the bytes
the frozen `writeFrame` writes for the page it denotes (`pageBytes_eq`: E-A58 premise S with
bounded chunks + E-A28 + its parts' `PartOK` + uniform row parts (all or none), all theorem
arguments). `pageBytes` and `frameBytes` are pure transcriptions of the two IO writers
(`ObservePage.write`'s drain loop, `DevProtocol.writeFrame`'s writes): their IO binding rests on
tests, never on these theorems. -/

namespace FvapiProof.Store.N26Emit

open Fvapi.Json Fvapi.Json.Stream FvapiProof.Json.Stream FvapiSpec.Json FvapiProof.Json
open Fvapi.Store Fvapi.Store.ObserveEmit

/-! ## What a planned frame owes -/

/-- The parts among the first `n` rows, as the attachments numbered from `ord`. -/
def partsOf : Nat → Nat → List ObserveRows.Row → List Sourced
  | 0, _, _ => []
  | _ + 1, _, [] => []
  | n + 1, ord, r :: rs =>
    match r.part? with
    | some part => sourcedOf ord part :: partsOf n (ord + 1) rs
    | none => partsOf n ord rs

theorem partsOf_next : ∀ (n ord : Nat) (rs : List ObserveRows.Row),
    partsOf n ord rs = match nextPart n rs with
      | none => []
      | some (part, n', rs') => sourcedOf ord part :: partsOf n' (ord + 1) rs'
  | 0, _, _ => rfl
  | _ + 1, _, [] => rfl
  | n + 1, ord, r :: rs => by
    cases hp : r.part? with
    | some part => simp only [partsOf, nextPart, hp]
    | none =>
      simp only [partsOf, nextPart, hp]
      exact partsOf_next n ord rs

/-! ## Batched pieces (SW-N26s c4): what a batched read owes, premise-free -/

/-- The rows a batched piece reads: `[q, q + n)` in batches of `src.size`, each batch's first `m`
(the reads as the generator makes them). -/
def srcRows (src : BatchSrc) (q n : Nat) : List ObserveRows.Row :=
  if _h : n = 0 then []
  else
    (readRows q (src.size n) src).take (src.size n) ++
      srcRows src (q + src.size n) (n - src.size n)
termination_by n
decreasing_by
  have h1 := src.size_pos _h
  have h2 := src.size_le n
  omega

theorem srcRows_zero (src : BatchSrc) (q : Nat) : srcRows src q 0 = [] := by
  rw [srcRows]
  simp

theorem srcRows_pos (src : BatchSrc) (q n : Nat) (h : n ≠ 0) :
    srcRows src q n = (readRows q (src.size n) src).take (src.size n) ++
      srcRows src (q + src.size n) (n - src.size n) := by
  rw [srcRows]
  simp [h]

/-- The parts a batched piece reads, ids from `ord`: each batch's `partsOf`, the ordinal advanced by
the batch's part count. -/
def srcParts (src : BatchSrc) (q n ord : Nat) : List Sourced :=
  if _h : n = 0 then []
  else
    partsOf (src.size n) ord (readRows q (src.size n) src) ++
      srcParts src (q + src.size n) (n - src.size n)
        (ord + partsIn (src.size n) (readRows q (src.size n) src))
termination_by n
decreasing_by
  have h1 := src.size_pos _h
  have h2 := src.size_le n
  omega

theorem srcParts_zero (src : BatchSrc) (q ord : Nat) : srcParts src q 0 ord = [] := by
  rw [srcParts]
  simp

theorem srcParts_pos (src : BatchSrc) (q n ord : Nat) (h : n ≠ 0) :
    srcParts src q n ord = partsOf (src.size n) ord (readRows q (src.size n) src) ++
      srcParts src (q + src.size n) (n - src.size n)
        (ord + partsIn (src.size n) (readRows q (src.size n) src)) := by
  rw [srcParts]
  simp [h]

/-- A list's elements after its opening bracket: comma-separated with the first bare (`true`), or
each after a comma. -/
def elemsFrom : Bool → List Value → List UInt8
  | true, [] => []
  | true, v :: vs => canonical v ++ restF (.elems vs)
  | false, vs => restF (.elems vs)

theorem elemsFrom_true (vs : List Value) : elemsFrom true vs = canonicalList vs := by
  cases vs with
  | nil => rfl
  | cons v vs =>
    rw [canonicalList_cons]
    rfl

theorem canonical_arr (vs : List Value) :
    canonical (.arr vs) = 0x5B :: (canonicalList vs ++ [0x5D]) := by
  simp only [canonical, List.cons_append]

theorem push1 (x : UInt8) : (ByteArray.empty.push x).data.toList = [x] := rfl

theorem elems_append (xs ys : List Value) :
    restF (.elems (xs ++ ys)) = restF (.elems xs) ++ restF (.elems ys) := by
  simp [restF, List.flatMap_append]

/-- A batched plan's rows as the generator reads them: the cache's first `count` or the batches. -/
def planRows (bp : BatchPlan) : List ObserveRows.Row :=
  match bp.cache with
  | some rows => rows.take bp.count
  | none => srcRows bp.src bp.position bp.count

/-- A batched plan's parts as the generator reads them, ids from the page position + 1. -/
def planParts (bp : BatchPlan) : List Sourced :=
  match bp.cache with
  | some rows => partsOf bp.count (bp.position + 1) rows
  | none => srcParts bp.src bp.position bp.count (bp.position + 1)

/-- The page's items: its first `count` rows, each as printed. -/
def itemsV (pp : PagePlan) : Value := .arr ((pp.rows.take pp.count).map emit)

/-- The page's `blobs` list: its parts' entries. -/
def blobsV (pp : PagePlan) : Value :=
  .arr ((partsOf pp.count (pp.position + 1) pp.rows).map metaOf)

/-- A page-value member as planned: `items` = the page's items, else itself. -/
def substP (pp : PagePlan) (m : String × Value) : String × Value :=
  (m.1, if m.1 == "items" then itemsV pp else m.2)

/-- The header's `result` as planned: an object's members through `substP`. -/
def resultV (pp : PagePlan) : Value → Value
  | .obj ms => .obj (ms.map (substP pp))
  | v => v

/-- A member's value as planned at a level. -/
def substV : Level → PagePlan → String → Value → Value
  | .header, pp, k, v =>
    if k == "blobs" then blobsV pp else if k == "result" then resultV pp v else v
  | .page, pp, k, v => if k == "items" then itemsV pp else v

/-- A member as planned at a level. -/
def subst (lv : Level) (pp : PagePlan) (m : String × Value) : String × Value :=
  (m.1, substV lv pp m.1 m.2)

theorem subst_page (pp : PagePlan) : subst .page pp = substP pp := rfl

/-- A batched page's items as planned. -/
def itemsVB (bp : BatchPlan) : Value := .arr ((planRows bp).map emit)

/-- A batched page's `blobs` list as planned: none without parts. -/
def blobsVB (bp : BatchPlan) : Value :=
  if bp.atts == 0 then .arr [] else .arr ((planParts bp).map metaOf)

/-- A batched page-value member as planned. -/
def substPB (bp : BatchPlan) (m : String × Value) : String × Value :=
  (m.1, if m.1 == "items" then itemsVB bp else m.2)

/-- A batched header's `result` as planned. -/
def resultVB (bp : BatchPlan) : Value → Value
  | .obj ms => .obj (ms.map (substPB bp))
  | v => v

/-- A batched member's value as planned at a level. -/
def substVB : Level → BatchPlan → String → Value → Value
  | .header, bp, k, v =>
    if k == "blobs" then blobsVB bp else if k == "result" then resultVB bp v else v
  | .page, bp, k, v => if k == "items" then itemsVB bp else v

/-- A batched member as planned at a level. -/
def substB (lv : Level) (bp : BatchPlan) (m : String × Value) : String × Value :=
  (m.1, substVB lv bp m.1 m.2)

theorem substB_page (bp : BatchPlan) : substB .page bp = substPB bp := rfl

/-- A lazy list read in batches owes one read step per batch beyond its frame: `3·n + 2` covers
them; the cache's pieces owe none. -/
def lazySlack (bp : BatchPlan) : Nat :=
  match bp.cache with
  | some _ => 0
  | none => 3 * bp.count + 2

/-- A page-value member's slack: the batched items list. -/
def pageSlack (bp : BatchPlan) (m : String × Value) : Nat :=
  if m.1 == "items" then lazySlack bp else 0

/-- A header member's slack: the batched `blobs` list, the result's items. -/
def headerSlack (bp : BatchPlan) (m : String × Value) : Nat :=
  if m.1 == "blobs" then (if bp.atts == 0 then 0 else lazySlack bp)
  else if m.1 == "result" then
    match m.2 with
    | .obj ms => (ms.map (pageSlack bp)).sum
    | _ => 0
  else 0

/-- A member's slack at a level. -/
def memberSlack : Level → BatchPlan → String × Value → Nat
  | .header, bp, m => headerSlack bp m
  | .page, bp, m => pageSlack bp m

/-- A member list's slack. -/
def slackB (lv : Level) (bp : BatchPlan) (ms : List (String × Value)) : Nat :=
  (ms.map (memberSlack lv bp)).sum

/-- The bytes a piece still owes. -/
def restP : Piece → List UInt8
  | .json f => restF f
  | .obj lv ms pp => canonical (.obj (ms.map (subst lv pp)))
  | .members lv ms pp => restF (.members (ms.map (subst lv pp)))
  | .items n rs => canonical (.arr ((rs.take n).map emit))
  | .itemsRest n rs => restF (.elems ((rs.take n).map emit))
  | .blobs n ord rs => canonical (.arr ((partsOf n ord rs).map metaOf))
  | .metas n ord rs => restF (.elems ((partsOf n ord rs).map metaOf))
  | .raw b => b.data.toList
  | .atts n ord rs =>
    (partsOf n ord rs).flatMap fun a => (line a).data.toList ++ a.bytes.take a.length
  | .body l n => l.take n
  | .objB lv ms bp => canonical (.obj (ms.map (substB lv bp)))
  | .membersB lv ms bp => restF (.members (ms.map (substB lv bp)))
  | .itemsB n q src => canonical (.arr ((srcRows src q n).map emit))
  | .itemsSrc n q first src => elemsFrom first ((srcRows src q n).map emit)
  | .blobsB n q ord src => canonical (.arr ((srcParts src q n ord).map metaOf))
  | .metasSrc n q ord first src => elemsFrom first ((srcParts src q n ord).map metaOf)
  | .attsSrc n q ord src =>
    (srcParts src q n ord).flatMap fun a => (line a).data.toList ++ a.bytes.take a.length

/-- The bytes a piece stack still owes. -/
def restAll (ps : List Piece) : List UInt8 := ps.flatMap restP

/-- A piece's measure: a printer piece's frame measure; an attachment's bytes + its pieces. -/
def measureP : Piece → Nat
  | .json f => measure [f]
  | .obj lv ms pp => measure [.val (.obj (ms.map (subst lv pp)))]
  | .members lv ms pp => measure [.members (ms.map (subst lv pp))]
  | .items n rs => measure [.val (.arr ((rs.take n).map emit))]
  | .itemsRest n rs => measure [.elems ((rs.take n).map emit)]
  | .blobs n ord rs => measure [.val (.arr ((partsOf n ord rs).map metaOf))]
  | .metas n ord rs => measure [.elems ((partsOf n ord rs).map metaOf)]
  | .raw _ => 1
  | .atts n ord rs => ((partsOf n ord rs).map fun a => a.length + 3).sum + 1
  | .body _ n => n + 1
  | .objB lv ms bp => measure [.val (.obj (ms.map (substB lv bp)))] + slackB lv bp ms
  | .membersB lv ms bp => measure [.members (ms.map (substB lv bp))] + slackB lv bp ms
  | .itemsB n q src => measure [.val (.arr ((srcRows src q n).map emit))] + 3 * n + 2
  | .itemsSrc n q first src =>
    3 * (elemsFrom first ((srcRows src q n).map emit)).length + 3 * n + 2
  | .blobsB n q ord src => measure [.val (.arr ((srcParts src q n ord).map metaOf))] + 3 * n + 2
  | .metasSrc n q ord first src =>
    3 * (elemsFrom first ((srcParts src q n ord).map metaOf)).length + 3 * n + 2
  | .attsSrc n q ord src => ((srcParts src q n ord).map fun a => a.length + 3).sum + 3 * n + 2

def measureAll (ps : List Piece) : Nat := (ps.map measureP).sum

theorem rest_append (fs gs : List Frame) : rest (fs ++ gs) = rest fs ++ rest gs := by
  simp [rest, List.flatMap_append]

theorem measure_append (fs gs : List Frame) : measure (fs ++ gs) = measure fs + measure gs := by
  simp only [FvapiProof.Json.Stream.measure, rest_append, List.length_append]
  omega

theorem measure_cons (f : Frame) (fs : List Frame) : measure (f :: fs) = measure [f] + measure fs :=
  measure_append [f] fs

theorem restAll_append (ps qs : List Piece) : restAll (ps ++ qs) = restAll ps ++ restAll qs := by
  simp [restAll, List.flatMap_append]

theorem measureAll_append (ps qs : List Piece) :
    measureAll (ps ++ qs) = measureAll ps + measureAll qs := by
  simp [measureAll, List.map_append, List.sum_append]

/-- Piece-wise equal debts + measures ⇒ equal stacks. -/
theorem stack_eq : ∀ (ps : List Piece) (fs : List Frame),
    ps.map restP = fs.map restF → ps.map measureP = fs.map (fun f => measure [f]) →
    restAll ps = rest fs ∧ measureAll ps = measure fs
  | [], [], _, _ => ⟨rfl, rfl⟩
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | p :: ps, f :: fs, h, m => by
    simp only [List.map_cons, List.cons.injEq] at h m
    obtain ⟨r, m'⟩ := stack_eq ps fs h.2 m.2
    refine ⟨?_, ?_⟩
    · show restP p ++ restAll ps = restF f ++ rest fs
      rw [h.1, r]
    · show measureP p + measureAll ps = measure (f :: fs)
      rw [measure_cons f fs, m.1, m']


theorem restP_json (f : Frame) : restP (.json f) = restF f := rfl

theorem measureP_json (f : Frame) : measureP (.json f) = measure [f] := rfl

theorem restP_members (lv : Level) (ms : List (String × Value)) (pp : PagePlan) :
    restP (.members lv ms pp) = restF (.members (ms.map (subst lv pp))) := rfl

theorem measureP_members (lv : Level) (ms : List (String × Value)) (pp : PagePlan) :
    measureP (.members lv ms pp) = measure [.members (ms.map (subst lv pp))] := rfl

theorem restP_member (lv : Level) (k : String) (v : Value) (pp : PagePlan) :
    restP (memberPiece lv k v pp) = restF (.val (substV lv pp k v)) := by
  cases lv with
  | header =>
    by_cases h1 : (k == "blobs") = true
    · simp [memberPiece, substV, h1, restP, restF, blobsV]
    · by_cases h2 : (k == "result") = true
      · cases v <;> simp [memberPiece, substV, h1, h2, restP, restF, resultV, subst_page]
      · simp [memberPiece, substV, h1, h2, restP, restF]
  | page =>
    by_cases h1 : (k == "items") = true
    · simp [memberPiece, substV, h1, restP, restF, itemsV]
    · simp [memberPiece, substV, h1, restP, restF]

theorem measureP_member (lv : Level) (k : String) (v : Value) (pp : PagePlan) :
    measureP (memberPiece lv k v pp) = measure [.val (substV lv pp k v)] := by
  cases lv with
  | header =>
    by_cases h1 : (k == "blobs") = true
    · simp [memberPiece, substV, h1, measureP, blobsV]
    · by_cases h2 : (k == "result") = true
      · cases v <;> simp [memberPiece, substV, h1, h2, measureP, resultV, subst_page]
      · simp [memberPiece, substV, h1, h2, measureP]
  | page =>
    by_cases h1 : (k == "items") = true
    · simp [memberPiece, substV, h1, measureP, itemsV]
    · simp [memberPiece, substV, h1, measureP]

/-- A step of a piece stack that a printer stack's step mirrors pays the same debt, lowers the
measure. -/
theorem sim {pre post : List Piece} {fs fs' : List Frame} {b : ByteArray}
    (h : Stream.step fs = some (b, fs'))
    (hpre : restAll pre = rest fs ∧ measureAll pre = measure fs)
    (hpost : restAll post = rest fs' ∧ measureAll post = measure fs') (tail : List Piece) :
    b.data.toList ++ restAll (post ++ tail) = restAll (pre ++ tail) ∧
      measureAll (post ++ tail) < measureAll (pre ++ tail) := by
  have r := step_rest fs b fs' h
  have m := step_measure fs b fs' h
  refine ⟨?_, ?_⟩
  · rw [restAll_append, restAll_append, hpre.1, hpost.1, ← List.append_assoc, r]
  · rw [measureAll_append, measureAll_append, hpre.2, hpost.2]
    omega

/-- `sim` with an additive slack carried unchanged across the step (a batched member's read
steps). -/
theorem simSlack {pre post : List Piece} {fs fs' : List Frame} {b : ByteArray} {s : Nat}
    (h : Stream.step fs = some (b, fs'))
    (hpre : restAll pre = rest fs ∧ measureAll pre = measure fs + s)
    (hpost : restAll post = rest fs' ∧ measureAll post = measure fs' + s) (tail : List Piece) :
    b.data.toList ++ restAll (post ++ tail) = restAll (pre ++ tail) ∧
      measureAll (post ++ tail) < measureAll (pre ++ tail) := by
  have r := step_rest fs b fs' h
  have m := step_measure fs b fs' h
  refine ⟨?_, ?_⟩
  · rw [restAll_append, restAll_append, hpre.1, hpost.1, ← List.append_assoc, r]
  · rw [measureAll_append, measureAll_append, hpre.2, hpost.2]
    omega

theorem measure_one (f : Frame) : measure [f] = 3 * (restF f).length + 1 := by
  simp [FvapiProof.Json.Stream.measure, rest]

theorem measure_four (a b c d : Frame) :
    measure [a, b, c, d] = measure [a] + measure [b] + measure [c] + measure [d] := by
  simp only [measure_one]
  simp only [FvapiProof.Json.Stream.measure, rest, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.length_append, List.length_cons, List.length_nil]
  omega

theorem measure_five (a b c d e : Frame) :
    measure [a, b, c, d, e] =
      measure [a] + measure [b] + measure [c] + measure [d] + measure [e] := by
  simp only [measure_one]
  simp only [FvapiProof.Json.Stream.measure, rest, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.length_append, List.length_cons, List.length_nil]
  omega

theorem memberSlack_page (bp : BatchPlan) : memberSlack .page bp = pageSlack bp := rfl

theorem restP_membersB (lv : Level) (ms : List (String × Value)) (bp : BatchPlan) :
    restP (.membersB lv ms bp) = restF (.members (ms.map (substB lv bp))) := rfl

theorem measureP_membersB (lv : Level) (ms : List (String × Value)) (bp : BatchPlan) :
    measureP (.membersB lv ms bp) =
      measure [.members (ms.map (substB lv bp))] + slackB lv bp ms := rfl

theorem restP_memberB (lv : Level) (k : String) (v : Value) (bp : BatchPlan) :
    restP (memberPieceB lv k v bp) = restF (.val (substVB lv bp k v)) := by
  cases lv with
  | header =>
    by_cases h1 : (k == "blobs") = true
    · by_cases h0 : (bp.atts == 0) = true
      · simp [memberPieceB, substVB, h1, h0, restP, restF, blobsVB]
      · cases hc : bp.cache <;>
          simp [memberPieceB, substVB, h1, h0, hc, restP, restF, blobsVB, planParts]
    · by_cases h2 : (k == "result") = true
      · cases v <;> simp [memberPieceB, substVB, h1, h2, restP, restF, resultVB, substB_page]
      · simp [memberPieceB, substVB, h1, h2, restP, restF]
  | page =>
    by_cases h1 : (k == "items") = true
    · cases hc : bp.cache <;>
        simp [memberPieceB, substVB, h1, hc, restP, restF, itemsVB, planRows]
    · simp [memberPieceB, substVB, h1, restP, restF]

theorem measureP_memberB (lv : Level) (k : String) (v : Value) (bp : BatchPlan) :
    measureP (memberPieceB lv k v bp) =
      measure [.val (substVB lv bp k v)] + memberSlack lv bp (k, v) := by
  cases lv with
  | header =>
    by_cases h1 : (k == "blobs") = true
    · by_cases h0 : (bp.atts == 0) = true
      · simp [memberPieceB, substVB, h1, h0, measureP, blobsVB, memberSlack, headerSlack]
      · cases hc : bp.cache <;>
          simp [memberPieceB, substVB, h1, h0, hc, measureP, blobsVB, planParts, memberSlack,
            headerSlack, lazySlack, Nat.add_assoc]
    · by_cases h2 : (k == "result") = true
      · cases v <;> simp [memberPieceB, substVB, h1, h2, measureP, resultVB, substB_page,
          memberSlack, headerSlack, slackB, memberSlack_page]
      · simp [memberPieceB, substVB, h1, h2, measureP, memberSlack, headerSlack]
  | page =>
    by_cases h1 : (k == "items") = true
    · cases hc : bp.cache <;>
        simp [memberPieceB, substVB, h1, hc, measureP, itemsVB, planRows, memberSlack, pageSlack,
          lazySlack, Nat.add_assoc]
    · simp [memberPieceB, substVB, h1, measureP, memberSlack, pageSlack]

theorem restAll_json : ∀ fs : List Frame, restAll (fs.map Piece.json) = rest fs
  | [] => rfl
  | f :: fs => by
    show restF f ++ restAll (fs.map Piece.json) = restF f ++ rest fs
    rw [restAll_json fs]

theorem measureAll_json : ∀ fs : List Frame, measureAll (fs.map Piece.json) = measure fs
  | [] => rfl
  | f :: fs => by
    show measure [f] + measureAll (fs.map Piece.json) = measure (f :: fs)
    rw [measureAll_json fs, measure_cons f fs]

theorem takeBlock_spec : ∀ (l : List UInt8) (k : Nat) (out : ByteArray),
    (takeBlock l k out).1.data.toList = out.data.toList ++ l.take k ∧
      (takeBlock l k out).2 = l.drop k
  | l, 0, out => by simp [takeBlock]
  | [], k + 1, out => by simp [takeBlock]
  | b :: l, k + 1, out => by
    obtain ⟨h1, h2⟩ := takeBlock_spec l k (out.push b)
    refine ⟨?_, ?_⟩
    · show (takeBlock l k (out.push b)).1.data.toList = _
      rw [h1, ByteArray.data_push, Array.toList_push]
      simp
    · show (takeBlock l k (out.push b)).2 = _
      rw [h2]
      rfl

theorem nextBlock_spec (l : List UInt8) (n : Nat) :
    (nextBlock l n).1.data.toList = l.take (min n DevProtocol.blockBytes) ∧
      (nextBlock l n).2 = l.drop (min n DevProtocol.blockBytes) := by
  have := takeBlock_spec l (min n DevProtocol.blockBytes)
    (ByteArray.emptyWithCapacity DevProtocol.blockBytes)
  exact ⟨by rw [nextBlock, this.1]; rfl, by rw [nextBlock, this.2]⟩

theorem size_toList (b : ByteArray) : b.size = b.data.toList.length := by
  rw [← ByteArray.size_data, Array.length_toList]

/-- A block of `k ≤ n` requested bytes, then the rest's first `n` − (its size) = the first `n`. -/
theorem take_block (l : List UInt8) (n k : Nat) (hk : k ≤ n) :
    l.take k ++ (l.drop k).take (n - (l.take k).length) = l.take n := by
  by_cases h : k ≤ l.length
  · rw [List.length_take, Nat.min_eq_left h, ← List.take_add, Nat.add_sub_cancel' hk]
  · have h' : l.length ≤ k := by omega
    rw [List.drop_eq_nil_of_le h', List.take_nil, List.append_nil, List.take_of_length_le h',
      List.take_of_length_le (by omega)]


theorem nextPart_some : ∀ {n : Nat} {rs : List ObserveRows.Row} {part : DevTransfer.Part}
    {n' : Nat} {rs' : List ObserveRows.Row}, nextPart n rs = some (part, n', rs') → n' < n
  | 0, _, _, _, _, h => by simp [nextPart] at h
  | _ + 1, [], _, _, _, h => by simp [nextPart] at h
  | n + 1, r :: rs, part, n', rs', h => by
    cases hp : r.part? with
    | some p =>
      simp only [nextPart, hp, Option.some.injEq, Prod.mk.injEq] at h
      omega
    | none =>
      simp only [nextPart, hp] at h
      have := nextPart_some h
      omega

/-- One step of the frame generator pays its bytes off the stack's debt and lowers its measure. -/
theorem step_spec : ∀ (ps : List Piece) (b : ByteArray) (ps' : List Piece),
    ObserveEmit.step ps = some (b, ps') →
      b.data.toList ++ restAll ps' = restAll ps ∧ measureAll ps' < measureAll ps := by
  intro ps b ps' h
  match ps, h with
  | .json f :: ps, h =>
    simp only [ObserveEmit.step] at h
    cases hs : Stream.step [f] with
    | none => rw [hs] at h; cases h
    | some r =>
      rw [hs] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact sim (pre := [.json f]) (fs := [f]) hs ⟨rfl, rfl⟩
        ⟨restAll_json r.2, measureAll_json r.2⟩ ps
  | .obj lv [] pp :: ps, h =>
    simp only [ObserveEmit.step, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact sim (pre := [.obj lv [] pp]) (post := []) (fs := [.val (.obj [])]) (fs' := []) rfl
      ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ps
  | .obj lv ((k, v) :: ms) pp :: ps, h =>
    simp only [ObserveEmit.step, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact sim (pre := [.obj lv ((k, v) :: ms) pp])
      (post := [.json (.str k.toSlice), .json (.byte 0x3A), memberPiece lv k v pp,
        .members lv ms pp, .json (.byte 0x7D)])
      (fs := [.val (.obj ((k, substV lv pp k v) :: ms.map (subst lv pp)))])
      (fs' := [.str k.toSlice, .byte 0x3A, .val (substV lv pp k v), .members (ms.map (subst lv pp)),
        .byte 0x7D]) rfl ⟨rfl, rfl⟩
      (stack_eq _ _
        (by simp only [List.map_cons, List.map_nil, restP_json, restP_member, restP_members])
        (by simp only [List.map_cons, List.map_nil, measureP_json, measureP_member,
          measureP_members])) ps
  | .members lv [] pp :: ps, h =>
    simp only [ObserveEmit.step, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact sim (pre := [.members lv [] pp]) (post := []) (fs := [.members []]) (fs' := []) rfl
      ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ps
  | .members lv ((k, v) :: ms) pp :: ps, h =>
    simp only [ObserveEmit.step, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact sim (pre := [.members lv ((k, v) :: ms) pp])
      (post := [.json (.str k.toSlice), .json (.byte 0x3A), memberPiece lv k v pp,
        .members lv ms pp])
      (fs := [.members ((k, substV lv pp k v) :: ms.map (subst lv pp))])
      (fs' := [.str k.toSlice, .byte 0x3A, .val (substV lv pp k v),
        .members (ms.map (subst lv pp))])
      rfl ⟨rfl, rfl⟩
      (stack_eq _ _
        (by simp only [List.map_cons, List.map_nil, restP_json, restP_member, restP_members])
        (by simp only [List.map_cons, List.map_nil, measureP_json, measureP_member,
          measureP_members])) ps
  | .items 0 rs :: ps, h =>
    simp only [ObserveEmit.step, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact sim (pre := [.items 0 rs]) (post := []) (fs := [.val (.arr [])]) (fs' := []) rfl
      ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ps
  | .items (n + 1) [] :: ps, h =>
    simp only [ObserveEmit.step, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact sim (pre := [.items (n + 1) []]) (post := []) (fs := [.val (.arr [])]) (fs' := []) rfl
      ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ps
  | .items (n + 1) (r :: rs) :: ps, h =>
    simp only [ObserveEmit.step, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact sim (pre := [.items (n + 1) (r :: rs)])
      (post := [.json (.val (emit r)), .itemsRest n rs, .json (.byte 0x5D)])
      (fs := [.val (.arr (emit r :: (rs.take n).map emit))])
      (fs' := [.val (emit r), .elems ((rs.take n).map emit), .byte 0x5D]) rfl ⟨rfl, rfl⟩
      (stack_eq _ _ (by simp [restP]) (by simp [measureP])) ps
  | .itemsRest 0 rs :: ps, h =>
    simp only [ObserveEmit.step, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact sim (pre := [.itemsRest 0 rs]) (post := []) (fs := [.elems []]) (fs' := []) rfl
      ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ps
  | .itemsRest (n + 1) [] :: ps, h =>
    simp only [ObserveEmit.step, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact sim (pre := [.itemsRest (n + 1) []]) (post := []) (fs := [.elems []]) (fs' := []) rfl
      ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ps
  | .itemsRest (n + 1) (r :: rs) :: ps, h =>
    simp only [ObserveEmit.step, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact sim (pre := [.itemsRest (n + 1) (r :: rs)])
      (post := [.json (.val (emit r)), .itemsRest n rs])
      (fs := [.elems (emit r :: (rs.take n).map emit)])
      (fs' := [.val (emit r), .elems ((rs.take n).map emit)])
      rfl ⟨rfl, rfl⟩ (stack_eq _ _ (by simp [restP]) (by simp [measureP])) ps
  | .blobs n ord rs :: ps, h =>
    simp only [ObserveEmit.step] at h
    cases hn : nextPart n rs with
    | none =>
      rw [hn] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have he : partsOf n ord rs = [] := by rw [partsOf_next, hn]
      exact sim (pre := [.blobs n ord rs]) (post := []) (fs := [.val (.arr [])]) (fs' := []) rfl
        ⟨by simp [restAll, restP, he, rest, restF],
          by simp [measureAll, measureP, he]⟩ ⟨rfl, rfl⟩ ps
    | some q =>
      obtain ⟨part, n', rs'⟩ := q
      rw [hn] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have he : partsOf n ord rs = sourcedOf ord part :: partsOf n' (ord + 1) rs' := by
        rw [partsOf_next, hn]
      exact sim (pre := [.blobs n ord rs])
        (post := [.json (.val (metaOf (sourcedOf ord part))), .metas n' (ord + 1) rs',
          .json (.byte 0x5D)])
        (fs := [.val (.arr (metaOf (sourcedOf ord part) ::
          (partsOf n' (ord + 1) rs').map metaOf))])
        (fs' := [.val (metaOf (sourcedOf ord part)), .elems ((partsOf n' (ord + 1) rs').map metaOf),
          .byte 0x5D]) rfl
        ⟨by simp [restAll, restP, he, rest, restF],
          by simp [measureAll, measureP, he]⟩
        (stack_eq _ _ (by simp [restP]) (by simp [measureP])) ps
  | .metas n ord rs :: ps, h =>
    simp only [ObserveEmit.step] at h
    cases hn : nextPart n rs with
    | none =>
      rw [hn] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have he : partsOf n ord rs = [] := by rw [partsOf_next, hn]
      exact sim (pre := [.metas n ord rs]) (post := []) (fs := [.elems []]) (fs' := []) rfl
        ⟨by simp [restAll, restP, he, rest, restF],
          by simp [measureAll, measureP, he]⟩ ⟨rfl, rfl⟩ ps
    | some q =>
      obtain ⟨part, n', rs'⟩ := q
      rw [hn] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have he : partsOf n ord rs = sourcedOf ord part :: partsOf n' (ord + 1) rs' := by
        rw [partsOf_next, hn]
      exact sim (pre := [.metas n ord rs])
        (post := [.json (.val (metaOf (sourcedOf ord part))), .metas n' (ord + 1) rs'])
        (fs := [.elems (metaOf (sourcedOf ord part) :: (partsOf n' (ord + 1) rs').map metaOf)])
        (fs' := [.val (metaOf (sourcedOf ord part)),
          .elems ((partsOf n' (ord + 1) rs').map metaOf)])
        rfl ⟨by simp [restAll, restP, he, rest, restF],
          by simp [measureAll, measureP, he]⟩
        (stack_eq _ _ (by simp [restP]) (by simp [measureP])) ps
  | .raw c :: ps, h =>
    simp only [ObserveEmit.step, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨rfl, ?_⟩
    show measureAll ps < 1 + measureAll ps
    omega
  | .atts n ord rs :: ps, h =>
    simp only [ObserveEmit.step] at h
    cases hn : nextPart n rs with
    | none =>
      rw [hn] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have he : partsOf n ord rs = [] := by rw [partsOf_next, hn]
      refine ⟨by simp [restAll, restP, he], ?_⟩
      show measureAll ps < measureP (.atts n ord rs) + measureAll ps
      simp only [measureP, he, List.map_nil, List.sum_nil]
      omega
    | some q =>
      obtain ⟨part, n', rs'⟩ := q
      rw [hn] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have he : partsOf n ord rs = sourcedOf ord part :: partsOf n' (ord + 1) rs' := by
        rw [partsOf_next, hn]
      refine ⟨?_, ?_⟩
      · show (line (sourcedOf ord part)).data.toList ++ (part.1.take part.2 ++
          (restP (.atts n' (ord + 1) rs') ++ restAll ps)) = restP (.atts n ord rs) ++ restAll ps
        simp [restP, he, sourcedOf, List.append_assoc]
      · show part.2 + 1 + (measureP (.atts n' (ord + 1) rs') + measureAll ps) <
          measureP (.atts n ord rs) + measureAll ps
        simp only [measureP, he, List.map_cons, List.sum_cons, sourcedOf]
        omega
  | .body l n :: ps, h =>
    obtain ⟨hb, hr⟩ := nextBlock_spec l n
    simp only [ObserveEmit.step] at h
    have hk : min n DevProtocol.blockBytes ≤ n := Nat.min_le_left _ _
    by_cases h0 : (nextBlock l n).1.size = 0
    · simp only [h0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hl : (l.take (min n DevProtocol.blockBytes)).length = 0 := by
        rw [← hb, ← size_toList, h0]
      have hn : l.take n = [] := by
        simp only [List.length_take] at hl
        rcases Nat.min_eq_zero_iff.mp hl with h1 | h1
        · have : n = 0 := by
            simp only [DevProtocol.blockBytes] at h1
            omega
          rw [this, List.take_zero]
        · rw [List.length_eq_zero_iff.mp h1, List.take_nil]
      refine ⟨?_, ?_⟩
      · show [] ++ restAll ps = l.take n ++ restAll ps
        rw [hn]
      · show measureAll ps < n + 1 + measureAll ps
        omega
    · simp only [h0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hs : (nextBlock l n).1.size = (l.take (min n DevProtocol.blockBytes)).length := by
        rw [size_toList, hb]
      refine ⟨?_, ?_⟩
      · show (nextBlock l n).1.data.toList ++
          ((nextBlock l n).2.take (n - (nextBlock l n).1.size) ++ restAll ps) =
          l.take n ++ restAll ps
        rw [hb, hr, hs, ← List.append_assoc, take_block l n _ hk]
      · show n - (nextBlock l n).1.size + 1 + measureAll ps < n + 1 + measureAll ps
        have : (nextBlock l n).1.size ≤ n := by
          rw [hs, List.length_take]
          omega
        omega
  | .objB lv [] bp :: ps, h =>
    simp only [ObserveEmit.step, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact sim (pre := [.objB lv [] bp]) (post := []) (fs := [.val (.obj [])]) (fs' := []) rfl
      ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ps
  | .objB lv ((k, v) :: ms) bp :: ps, h =>
    simp only [ObserveEmit.step, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine simSlack (pre := [.objB lv ((k, v) :: ms) bp])
      (post := [.json (.str k.toSlice), .json (.byte 0x3A), memberPieceB lv k v bp,
        .membersB lv ms bp, .json (.byte 0x7D)])
      (fs := [.val (.obj ((k, substVB lv bp k v) :: ms.map (substB lv bp)))])
      (fs' := [.str k.toSlice, .byte 0x3A, .val (substVB lv bp k v),
        .members (ms.map (substB lv bp)), .byte 0x7D])
      (s := memberSlack lv bp (k, v) + slackB lv bp ms) rfl ⟨rfl, ?_⟩ ⟨?_, ?_⟩ ps
    · simp only [measureAll, measureP, slackB, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, substB]
      omega
    · simp only [restAll, rest, List.flatMap_cons, List.flatMap_nil, restP_json, restP_memberB,
        restP_membersB]
    · simp only [measureAll, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        measureP_json, measureP_memberB, measureP_membersB, measure_five]
      omega
  | .membersB lv [] bp :: ps, h =>
    simp only [ObserveEmit.step, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact sim (pre := [.membersB lv [] bp]) (post := []) (fs := [.members []]) (fs' := []) rfl
      ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ps
  | .membersB lv ((k, v) :: ms) bp :: ps, h =>
    simp only [ObserveEmit.step, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine simSlack (pre := [.membersB lv ((k, v) :: ms) bp])
      (post := [.json (.str k.toSlice), .json (.byte 0x3A), memberPieceB lv k v bp,
        .membersB lv ms bp])
      (fs := [.members ((k, substVB lv bp k v) :: ms.map (substB lv bp))])
      (fs' := [.str k.toSlice, .byte 0x3A, .val (substVB lv bp k v),
        .members (ms.map (substB lv bp))])
      (s := memberSlack lv bp (k, v) + slackB lv bp ms) rfl ⟨rfl, ?_⟩ ⟨?_, ?_⟩ ps
    · simp only [measureAll, measureP, slackB, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, substB]
      omega
    · simp only [restAll, rest, List.flatMap_cons, List.flatMap_nil, restP_json, restP_memberB,
        restP_membersB]
    · simp only [measureAll, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        measureP_json, measureP_memberB, measureP_membersB, measure_four]
      omega
  | .itemsB n q src :: ps, h =>
    simp only [ObserveEmit.step, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨?_, ?_⟩
    · simp only [restAll, List.flatMap_cons, push1, restP, restF, elemsFrom_true, canonical_arr]
      simp
    · simp only [measureAll, List.map_cons, List.sum_cons, measureP, elemsFrom_true, measure_one,
        restF, canonical_arr, List.length_cons, List.length_append, List.length_nil]
      omega
  | .itemsSrc 0 q first src :: ps, h =>
    simp only [ObserveEmit.step, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨?_, ?_⟩
    · cases first <;> simp [restAll, restP, srcRows_zero, elemsFrom, restF]
    · show measureAll ps < measureP (.itemsSrc 0 q first src) + measureAll ps
      simp only [measureP]
      omega
  | .itemsSrc (n + 1) q first src :: ps, h =>
    have hm1 : 0 < src.size (n + 1) := src.size_pos (by omega)
    have hm2 := src.size_le (n + 1)
    have hrows := srcRows_pos src q (n + 1) (Nat.succ_ne_zero n)
    simp only [ObserveEmit.step] at h
    cases first with
    | true =>
      cases hb : readRows q (src.size (n + 1)) src with
      | nil =>
        rw [hb] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [hb, List.take_nil, List.nil_append] at hrows
        refine ⟨?_, ?_⟩
        · simp only [restAll, List.flatMap_cons, empty_data, List.nil_append, restP, hrows]
        · simp only [measureAll, List.map_cons, List.sum_cons, measureP, hrows]
          omega
      | cons r rs =>
        rw [hb] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have ht : (r :: rs).take (src.size (n + 1)) = r :: rs.take (src.size (n + 1) - 1) := by
          obtain ⟨j, hj⟩ : ∃ j, src.size (n + 1) = j + 1 := ⟨src.size (n + 1) - 1, by omega⟩
          rw [hj]
          simp
        rw [hb, ht] at hrows
        refine ⟨?_, ?_⟩
        · simp only [restAll, List.flatMap_cons, empty_data, List.nil_append, restP, restF, hrows,
            List.cons_append, List.map_cons, List.map_append, elemsFrom, List.flatMap_append,
            List.append_assoc]
        · simp only [measureAll, List.map_cons, List.sum_cons, measureP, hrows, List.cons_append,
            List.map_cons, List.map_append, elemsFrom, List.flatMap_append, List.length_append,
            measure_one, restF]
          omega
    | false =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨?_, ?_⟩
      · simp only [restAll, List.flatMap_cons, empty_data, List.nil_append, restP, hrows,
          List.map_append, elemsFrom, elems_append, List.append_assoc]
      · simp only [measureAll, List.map_cons, List.sum_cons, measureP, hrows, List.map_append,
          elemsFrom, elems_append, List.length_append, measure_one]
        omega
  | .blobsB n q ord src :: ps, h =>
    simp only [ObserveEmit.step, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨?_, ?_⟩
    · simp only [restAll, List.flatMap_cons, push1, restP, restF, elemsFrom_true, canonical_arr]
      simp
    · simp only [measureAll, List.map_cons, List.sum_cons, measureP, elemsFrom_true, measure_one,
        restF, canonical_arr, List.length_cons, List.length_append, List.length_nil]
      omega
  | .metasSrc 0 q ord first src :: ps, h =>
    simp only [ObserveEmit.step, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨?_, ?_⟩
    · cases first <;> simp [restAll, restP, srcParts_zero, elemsFrom, restF]
    · show measureAll ps < measureP (.metasSrc 0 q ord first src) + measureAll ps
      simp only [measureP]
      omega
  | .metasSrc (n + 1) q ord first src :: ps, h =>
    have hm1 : 0 < src.size (n + 1) := src.size_pos (by omega)
    have hm2 := src.size_le (n + 1)
    have hparts := srcParts_pos src q (n + 1) ord (Nat.succ_ne_zero n)
    simp only [ObserveEmit.step] at h
    cases first with
    | true =>
      simp only [↓reduceIte] at h
      cases hn : nextPart (src.size (n + 1)) (readRows q (src.size (n + 1)) src) with
      | none =>
        rw [hn] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have he : partsOf (src.size (n + 1)) ord (readRows q (src.size (n + 1)) src) = [] := by
          rw [partsOf_next, hn]
        rw [he, List.nil_append] at hparts
        refine ⟨?_, ?_⟩
        · simp only [restAll, List.flatMap_cons, empty_data, List.nil_append, restP, hparts]
        · simp only [measureAll, List.map_cons, List.sum_cons, measureP, hparts]
          omega
      | some x =>
        obtain ⟨part, n', rs'⟩ := x
        rw [hn] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have he : partsOf (src.size (n + 1)) ord (readRows q (src.size (n + 1)) src) =
            sourcedOf ord part :: partsOf n' (ord + 1) rs' := by
          rw [partsOf_next, hn]
        rw [he] at hparts
        refine ⟨?_, ?_⟩
        · simp only [restAll, List.flatMap_cons, empty_data, List.nil_append, restP, restF, hparts,
            List.cons_append, List.map_cons, List.map_append, elemsFrom, List.flatMap_append,
            List.append_assoc]
        · simp only [measureAll, List.map_cons, List.sum_cons, measureP, hparts, List.cons_append,
            List.map_cons, List.map_append, elemsFrom, List.flatMap_append, List.length_append,
            measure_one, restF]
          omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨?_, ?_⟩
      · simp only [restAll, List.flatMap_cons, empty_data, List.nil_append, restP, hparts,
          List.map_append, elemsFrom, elems_append, List.append_assoc]
      · simp only [measureAll, List.map_cons, List.sum_cons, measureP, hparts, List.map_append,
          elemsFrom, elems_append, List.length_append, measure_one]
        omega
  | .attsSrc 0 q ord src :: ps, h =>
    simp only [ObserveEmit.step, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨?_, ?_⟩
    · simp [restAll, restP, srcParts_zero]
    · show measureAll ps < measureP (.attsSrc 0 q ord src) + measureAll ps
      simp only [measureP]
      omega
  | .attsSrc (n + 1) q ord src :: ps, h =>
    have hm1 : 0 < src.size (n + 1) := src.size_pos (by omega)
    have hm2 := src.size_le (n + 1)
    have hparts := srcParts_pos src q (n + 1) ord (Nat.succ_ne_zero n)
    simp only [ObserveEmit.step, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨?_, ?_⟩
    · simp only [restAll, List.flatMap_cons, empty_data, List.nil_append, restP, hparts,
        List.flatMap_append, List.append_assoc]
    · simp only [measureAll, List.map_cons, List.sum_cons, measureP, hparts, List.map_append,
        List.sum_append]
      omega

theorem step_cons_some (p : Piece) (ps : List Piece) : (ObserveEmit.step (p :: ps)).isSome := by
  match p with
  | .json f =>
    simp only [ObserveEmit.step]
    have := FvapiProof.Json.Stream.step_cons_some f []
    cases hs : Stream.step [f] with
    | none => rw [hs] at this; cases this
    | some r => rfl
  | .obj _ [] _ => rfl
  | .obj _ ((_, _) :: _) _ => rfl
  | .members _ [] _ => rfl
  | .members _ ((_, _) :: _) _ => rfl
  | .items 0 _ => rfl
  | .items (_ + 1) [] => rfl
  | .items (_ + 1) (_ :: _) => rfl
  | .itemsRest 0 _ => rfl
  | .itemsRest (_ + 1) [] => rfl
  | .itemsRest (_ + 1) (_ :: _) => rfl
  | .blobs n _ rs =>
    simp only [ObserveEmit.step]
    split <;> rfl
  | .metas n _ rs =>
    simp only [ObserveEmit.step]
    split <;> rfl
  | .raw _ => rfl
  | .atts n _ rs =>
    simp only [ObserveEmit.step]
    split <;> rfl
  | .body l n =>
    simp only [ObserveEmit.step]
    split <;> rfl
  | .objB _ [] _ => rfl
  | .objB _ ((_, _) :: _) _ => rfl
  | .membersB _ [] _ => rfl
  | .membersB _ ((_, _) :: _) _ => rfl
  | .itemsB _ _ _ => rfl
  | .itemsSrc 0 _ _ _ => rfl
  | .itemsSrc (_ + 1) _ first _ =>
    cases first <;> simp only [ObserveEmit.step] <;> (try split) <;> rfl
  | .blobsB _ _ _ _ => rfl
  | .metasSrc 0 _ _ _ _ => rfl
  | .metasSrc (_ + 1) _ _ first _ =>
    cases first
    · simp [ObserveEmit.step]
    · simp only [ObserveEmit.step, ↓reduceIte]
      split <;> rfl
  | .attsSrc 0 _ _ _ => rfl
  | .attsSrc (_ + 1) _ _ _ => rfl

/-- Every step's bytes in order until the frame is complete (the writer drains the same steps). -/
def drainP (ps : List Piece) : List UInt8 :=
  match _h : ObserveEmit.step ps with
  | none => []
  | some (b, ps') => b.data.toList ++ drainP ps'
termination_by measureAll ps
decreasing_by exact (step_spec ps b ps' _h).2

theorem drainP_lt : ∀ (n : Nat) (ps : List Piece), measureAll ps < n → drainP ps = restAll ps
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, ps, hn => by
    unfold drainP
    split
    · rename_i h
      cases ps with
      | nil => rfl
      | cons p ps =>
        have := step_cons_some p ps
        rw [h] at this
        cases this
    · rename_i b ps' h
      have := step_spec ps b ps' h
      rw [drainP_lt n ps' (by omega), this.1]

/-- A drained plan's bytes = its debt. -/
theorem drainP_eq (ps : List Piece) : drainP ps = restAll ps :=
  drainP_lt (measureAll ps + 1) ps (Nat.lt_succ_self _)

/-- The blocks `digestGo` folds. -/
def blocks : List UInt8 → Nat → Nat → List ByteArray
  | _, _, 0 => []
  | l, n, fuel + 1 =>
    if (nextBlock l n).1.size = 0 then []
    else (nextBlock l n).1 :: blocks (nextBlock l n).2 (n - (nextBlock l n).1.size) fuel

theorem digestGo_blocks : ∀ (fuel : Nat) (s : Fvapi.Hash.Sha256.State) (l : List UInt8) (n : Nat),
    digestGo s l n fuel = (blocks l n fuel).foldl Fvapi.Hash.Sha256.update s
  | 0, _, _, _ => rfl
  | fuel + 1, s, l, n => by
    simp only [digestGo, blocks]
    split
    · rfl
    · rw [digestGo_blocks fuel]
      rfl

theorem blocks_bytes : ∀ (fuel : Nat) (l : List UInt8) (n : Nat), n ≤ fuel →
    (blocks l n fuel).flatMap (·.data.toList) = l.take n
  | 0, l, n, h => by
    have : n = 0 := by omega
    rw [this, List.take_zero]
    rfl
  | fuel + 1, l, n, h => by
    obtain ⟨hb, hr⟩ := nextBlock_spec l n
    have hk : min n DevProtocol.blockBytes ≤ n := Nat.min_le_left _ _
    have hs : (nextBlock l n).1.size = (l.take (min n DevProtocol.blockBytes)).length := by
      rw [size_toList, hb]
    simp only [blocks]
    by_cases h0 : (nextBlock l n).1.size = 0
    · simp only [h0, ↓reduceIte, List.flatMap_nil]
      have hl : (l.take (min n DevProtocol.blockBytes)).length = 0 := by rw [← hs, h0]
      simp only [List.length_take] at hl
      rcases Nat.min_eq_zero_iff.mp hl with h1 | h1
      · have : n = 0 := by
          simp only [DevProtocol.blockBytes] at h1
          omega
        rw [this, List.take_zero]
      · rw [List.length_eq_zero_iff.mp h1, List.take_nil]
    · simp only [h0, ↓reduceIte, List.flatMap_cons]
      have hle : (nextBlock l n).1.size ≤ n := by
        rw [hs, List.length_take]
        omega
      rw [blocks_bytes fuel _ _ (by omega), hb, hr, hs, take_block l n _ hk]

theorem partBytes_go_data : ∀ (l : List UInt8) (n : Nat) (out : ByteArray),
    (DevTransfer.partBytes.go l n out).data.toList = out.data.toList ++ l.take n
  | _, 0, out => by simp [DevTransfer.partBytes.go]
  | [], _ + 1, out => by simp [DevTransfer.partBytes.go]
  | b :: l, n + 1, out => by
    rw [DevTransfer.partBytes.go, partBytes_go_data l n (out.push b), ByteArray.data_push,
      Array.toList_push]
    simp

theorem partBytes_data (l : List UInt8) (n : Nat) :
    (DevTransfer.partBytes (l, n)).data.toList = l.take n := by
  rw [DevTransfer.partBytes, partBytes_go_data]
  rfl


/-! ## Digests: the streamed SHA-256 = the frozen one-shot (E-A58 premise S, bounded chunks) -/

/-- E-A58 premise S (a visible theorem argument, never an axiom): the pinned streaming SHA-256
folded over any ordered list of chunks of at most `blockBytes` bytes (the generator's block bound)
whose concatenation is an admitted byte sequence `x` = the one-shot digest of `x`. -/
def StreamedSha : Prop :=
  ∀ (chunks : List ByteArray) (x : ByteArray), x.size ≤ maxNumber →
    (∀ c ∈ chunks, c.size ≤ DevProtocol.blockBytes) →
    chunks.flatMap (·.data.toList) = x.data.toList →
    Fvapi.Hash.Sha256.finish (chunks.foldl Fvapi.Hash.Sha256.update Fvapi.Hash.Sha256.init) =
      Fvapi.Hash.sha256 x

theorem blocks_bounded : ∀ (fuel : Nat) (l : List UInt8) (n : Nat),
    ∀ c ∈ blocks l n fuel, c.size ≤ DevProtocol.blockBytes
  | 0, _, _, _, h => by simp [blocks] at h
  | fuel + 1, l, n, c, h => by
    simp only [blocks] at h
    split at h
    · simp at h
    · rcases List.mem_cons.mp h with rfl | h'
      · rw [size_toList, (nextBlock_spec l n).1, List.length_take]
        omega
      · exact blocks_bounded fuel _ _ c h'

/-- A streamed digest of the first `n` bytes of `l` = the one-shot digest of those bytes. -/
theorem digestList_eq (S : StreamedSha) (l : List UInt8) (n : Nat) (x : ByteArray)
    (hx : x.data.toList = l.take n) (hn : x.size ≤ maxNumber) :
    digestList l n = Fvapi.Hash.sha256 x := by
  unfold digestList
  rw [digestGo_blocks]
  exact S _ x hn (blocks_bounded n l n) (by rw [blocks_bytes n l n (Nat.le_refl _), hx])

/-- A part's premise: its length within its source list and the wire's numbers. -/
def PartOK (a : Sourced) : Prop := a.length ≤ a.bytes.length ∧ a.length ≤ maxNumber

theorem print_canonical (v : Value) : (print v).data.toList = canonical v := by
  rw [← drain_print, drain_eq]
  simp [rest, restF]

theorem attachment_size (a : Sourced) (h : PartOK a) : a.attachment.data.size = a.length := by
  show (DevTransfer.partBytes (a.bytes, a.length)).size = a.length
  rw [FvapiProof.Store.N26Page.partBytes_size]
  exact Nat.min_eq_left h.1

theorem attachment_data (a : Sourced) : a.attachment.data.data.toList = a.bytes.take a.length :=
  partBytes_data a.bytes a.length

theorem digest_eq (S : StreamedSha) (a : Sourced) (h : PartOK a) :
    digest a = Fvapi.Hash.sha256 a.attachment.data :=
  digestList_eq S a.bytes a.length _ (attachment_data a) (by rw [attachment_size a h]; exact h.2)

open private Fvapi.Store.DevProtocol.attachmentMeta from Fvapi.Store.DevProtocol

/-- A planned `blobs` entry = the frozen entry of its attachment. -/
theorem metaOf_eq (S : StreamedSha) (a : Sourced) (h : PartOK a) :
    metaOf a = Fvapi.Store.DevProtocol.attachmentMeta a.attachment := by
  unfold metaOf Fvapi.Store.DevProtocol.attachmentMeta
  rw [digest_eq S a h, attachment_size a h]
  simp only [Sourced.attachment]

/-- A planned entry prints at its digest-free width (premise S + E-A28). -/
theorem metaWidth_eq (S : StreamedSha) (shape : FvapiSpec.Store.Formats.Sha256Output32)
    (a : Sourced) (h : PartOK a) : printSize (metaOf a) = metaWidth a := by
  unfold metaOf metaWidth
  rw [FvapiProof.Store.N26Page.printSize_object, FvapiProof.Store.N26Page.printSize_object]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
    List.length_nil, FvapiProof.Store.N26Page.memberSize]
  rw [show printSize (Value.str (Fvapi.Hash.hex (digest a))) =
      strSize (Fvapi.Hash.hex (digest a)) from rfl,
    show printSize (Value.str (String.ofList (List.replicate 64 '0'))) =
      strSize (String.ofList (List.replicate 64 '0')) from rfl,
    FvapiProof.Store.N26Page.strSize_hex, digest_eq S a h,
    shape _ (by rw [attachment_size a h]; exact h.2), FvapiProof.Store.N26Page.strSize_zeros]

/-- A printed item = the row's frozen item (premise S: a `files` row's streamed digest = the
one-shot digest of its copy). -/
theorem emit_eq (S : StreamedSha) (r : ObserveRows.Row) : emit r = r.build := by
  cases r with
  | file n inode =>
    show (if inode.bytes.length ≤ maxNumber then
        Value.object [("id", .str (DevTransfer.hex32 n)), ("bytes", .int inode.bytes.length),
          ("sha256", .str (Fvapi.Hash.hex (digestList inode.bytes inode.bytes.length)))]
      else ObservePages.fileItem n inode) = ObservePages.fileItem n inode
    by_cases h : inode.bytes.length ≤ maxNumber
    · simp only [h, ↓reduceIte]
      rw [digestList_eq S inode.bytes inode.bytes.length inode.bytes.toByteArray
        (by rw [List.take_length]; exact List.toList_data_toByteArray)
        (by rw [List.size_toByteArray]; exact h)]
      rfl
    · simp only [h, ↓reduceIte]
  | _ => rfl

/-- A printed item's size = its row's width (premise S + E-A28). -/
theorem emit_width (S : StreamedSha) (shape : FvapiSpec.Store.Formats.Sha256Output32)
    (r : ObserveRows.Row) : printSize (emit r) = r.width := by
  rw [emit_eq S, FvapiProof.Store.N26Rows.width_eq shape]

/-! ## A page plan's frame = the frozen frame of the page it denotes -/

theorem partSums_eq : ∀ (n ord : Nat) (rs : List ObserveRows.Row),
    partSums n ord rs = ((partsOf n ord rs).length, ((partsOf n ord rs).map metaWidth).sum)
  | 0, _, _ => rfl
  | _ + 1, _, [] => rfl
  | n + 1, ord, r :: rs => by
    cases hp : r.part? with
    | some part =>
      simp only [partSums, partsOf, hp, partSums_eq n (ord + 1) rs, List.length_cons,
        List.map_cons, List.sum_cons, Prod.mk.injEq, true_and]
      omega
    | none =>
      simp only [partSums, partsOf, hp]
      exact partSums_eq n ord rs

theorem rowSums_eq : ∀ (n : Nat) (rs : List ObserveRows.Row),
    ObservePage.rowSums n rs =
      ((rs.take n).length, ((rs.take n).map ObserveRows.Row.width).sum)
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, r :: rs => by
    simp only [ObservePage.rowSums, rowSums_eq n rs, List.take_succ_cons, List.length_cons,
      List.map_cons, List.sum_cons, Prod.mk.injEq, true_and]
    omega

/-- Attachments numbered from `ord` over a part list. -/
def attsFrom : Nat → List DevTransfer.Part → List DevProtocol.Attachment
  | _, [] => []
  | ord, p :: ps => ⟨DevTransfer.hex32 ord, DevTransfer.partBytes p⟩ :: attsFrom (ord + 1) ps

theorem partsOf_some : ∀ (n ord : Nat) (rs : List ObserveRows.Row),
    (∀ r ∈ rs, r.part?.isSome) →
    (partsOf n ord rs).map Sourced.attachment =
      attsFrom ord ((rs.filterMap ObserveRows.Row.part?).take n)
  | 0, _, _, _ => rfl
  | _ + 1, _, [], _ => rfl
  | n + 1, ord, r :: rs, h => by
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (h r (List.mem_cons_self ..))
    simp only [partsOf, hp, List.map_cons, List.filterMap_cons, List.take_succ_cons, attsFrom,
      partsOf_some n (ord + 1) rs fun r' hr => h r' (List.mem_cons_of_mem _ hr)]
    rfl

theorem partsOf_none : ∀ (n ord : Nat) (rs : List ObserveRows.Row),
    (∀ r ∈ rs, r.part? = none) → partsOf n ord rs = []
  | 0, _, _, _ => rfl
  | _ + 1, _, [], _ => rfl
  | n + 1, ord, r :: rs, h => by
    have hp : r.part? = none := h r (List.mem_cons_self ..)
    simp only [partsOf, hp]
    exact partsOf_none n ord rs fun r' hr => h r' (List.mem_cons_of_mem _ hr)

theorem zipIdx_atts (position : Nat) : ∀ (k : Nat) (L : List DevTransfer.Part),
    (L.zipIdx k).map (fun e => (⟨DevTransfer.hex32 (position + e.2 + 1),
      DevTransfer.partBytes e.1⟩ : DevProtocol.Attachment)) = attsFrom (position + k + 1) L
  | _, [] => rfl
  | k, p :: L => by
    simp only [List.zipIdx_cons, List.map_cons, attsFrom, zipIdx_atts position (k + 1) L]
    rw [show position + (k + 1) + 1 = position + k + 1 + 1 by omega]

/-- A page plan's attachments = the frozen page's (its rows all parts, or none). -/
theorem partsOf_pageAtts (pp : PagePlan)
    (hu : (∀ r ∈ pp.rows, r.part? = none) ∨ (∀ r ∈ pp.rows, r.part?.isSome)) :
    (partsOf pp.count (pp.position + 1) pp.rows).map Sourced.attachment =
      ObservePage.pageAtts pp.position (pp.rows.filterMap ObserveRows.Row.part?) pp.count := by
  unfold ObservePage.pageAtts
  rcases hu with hn | hs
  · rw [partsOf_none _ _ _ hn, List.filterMap_eq_nil_iff.mpr fun a ha => hn a ha]
    simp
  · rw [partsOf_some _ _ _ hs]
    have := zipIdx_atts pp.position 0 ((pp.rows.filterMap ObserveRows.Row.part?).take pp.count)
    rw [Nat.add_zero] at this
    rw [this]

theorem sum_sort (X : List (String × Value)) (f : String × Value → Nat) :
    ((Value.sortMembers X).map f).sum = (X.map f).sum :=
  ((List.mergeSort_perm X _).map f).sum_nat

theorem length_sort (X : List (String × Value)) : (Value.sortMembers X).length = X.length :=
  List.length_mergeSort _

theorem printSize_obj (ms : List (String × Value)) :
    printSize (.obj ms) =
      2 + (ms.map FvapiProof.Store.N26Page.memberSize).sum + (ms.length - 1) := by
  show membersSize ms + 2 = _
  rw [FvapiProof.Store.N26Page.membersSize_closed]
  omega

/-- The wrapped page's top-level members (`DevRender.ok`'s list, unsorted). -/
def okFields (r : Value) : List (String × Value) :=
  [("op", .str "diagnostic-page"), ("decision", .str "ok"), ("result", r)]

/-- The page value's members (`pageValueOf`'s list, unsorted). -/
def pageFields (pp : PagePlan) (items : List Value) : List (String × Value) :=
  [("transfer_id", .str pp.id), ("section", .str pp.name), ("position", .int pp.position),
    ("total", .int pp.total), ("items", .arr items)] ++
  (if pp.position + pp.count < pp.total then
    [("next_position", Value.int (pp.position + pp.count))] else [])

theorem pageValueOf_fields (pp : PagePlan) (items : List Value) :
    ObservePage.pageValueOf pp.id pp.name pp.total pp.position pp.count items =
      .obj (Value.sortMembers (pageFields pp items)) := rfl

theorem pageMembers_eq (pp : PagePlan) :
    ObservePage.pageMembers pp = headerMembers (Value.sortMembers (okFields
      (.obj (Value.sortMembers (pageFields pp []))))) := rfl

/-- Key-preserving maps commute with the key sort. -/
theorem map_sort (f : String × Value → String × Value) (hf : ∀ m, (f m).1 = m.1)
    (X : List (String × Value)) :
    (Value.sortMembers X).map f = Value.sortMembers (X.map f) := by
  unfold Value.sortMembers
  exact List.map_mergeSort (r := fun a b => decide (a.1 ≤ b.1))
    (s := fun a b => decide (a.1 ≤ b.1)) (f := f) (fun a b _ _ => by simp only [hf])

theorem pageFields_subst (pp : PagePlan) :
    (pageFields pp []).map (substP pp) = pageFields pp ((pp.rows.take pp.count).map emit) := by
  unfold pageFields
  by_cases h : pp.position + pp.count < pp.total
  · simp [h, substP, itemsV]
  · simp [h, substP, itemsV]

theorem okFields_subst (pp : PagePlan) :
    (okFields (.obj (Value.sortMembers (pageFields pp [])))).map (subst .header pp) =
      okFields (.obj (Value.sortMembers (pageFields pp ((pp.rows.take pp.count).map emit)))) := by
  simp only [okFields, List.map_cons, List.map_nil, subst, substV]
  simp only [show ("op" == "blobs") = false from rfl, show ("op" == "result") = false from rfl,
    show ("decision" == "blobs") = false from rfl, show ("decision" == "result") = false from rfl,
    show ("result" == "blobs") = false from rfl, show ("result" == "result") = true from rfl,
    Bool.false_eq_true, ↓reduceIte, resultV]
  rw [map_sort (substP pp) (fun _ => rfl), pageFields_subst]

theorem filter_blobs_ok (r : Value) :
    (Value.sortMembers (okFields r)).filter (fun field => field.1 != "blobs") =
      Value.sortMembers (okFields r) := by
  apply List.filter_eq_self.mpr
  intro m hm
  have hm' := (List.mergeSort_perm (okFields r) _).mem_iff.mp hm
  simp only [okFields, List.mem_cons, List.not_mem_nil, or_false] at hm'
  rcases hm' with rfl | rfl | rfl <;> rfl

/-- The plan's header members, its lazy members expanded = the completed header's members. -/
theorem pageMembers_subst (pp : PagePlan) :
    (ObservePage.pageMembers pp).map (subst .header pp) =
      Value.sortMembers ((Value.sortMembers (okFields (.obj (Value.sortMembers
        (pageFields pp ((pp.rows.take pp.count).map emit)))))) ++ [("blobs", blobsV pp)]) := by
  rw [pageMembers_eq]
  unfold headerMembers
  rw [map_sort (subst .header pp) (fun _ => rfl), filter_blobs_ok, List.map_append,
    map_sort (subst .header pp) (fun _ => rfl), okFields_subst]
  rfl

theorem memberSize_eq (k : String) (v : Value) :
    FvapiProof.Store.N26Page.memberSize (k, v) = strSize k + 1 + printSize v := rfl

theorem printSize_nil : printSize (.arr []) = 2 := rfl

theorem printSize_sort (X : List (String × Value)) :
    printSize (.obj (Value.sortMembers X)) =
      2 + (X.map FvapiProof.Store.N26Page.memberSize).sum + (X.length - 1) := by
  rw [printSize_obj, sum_sort, length_sort]

theorem printSize_arr' (vs : List Value) :
    printSize (.arr vs) = 2 + (vs.map printSize).sum + (vs.length - 1) := by
  rw [FvapiProof.Store.N26Page.printSize_arr, FvapiProof.Store.N26Page.listSize_closed]
  omega

/-- The completed header's size: the members' constant part + the page value + the `blobs` list. -/
theorem printSize_header (r b : Value) :
    printSize (.obj (Value.sortMembers (Value.sortMembers (okFields r) ++ [("blobs", b)]))) =
      2 + FvapiProof.Store.N26Page.memberSize ("op", .str "diagnostic-page") +
        FvapiProof.Store.N26Page.memberSize ("decision", .str "ok") + strSize "result" + 1 +
        strSize "blobs" + 1 + 3 + printSize r + printSize b := by
  rw [printSize_sort, List.map_append, List.sum_append, sum_sort, List.length_append, length_sort]
  simp only [okFields, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
    List.length_nil, memberSize_eq]
  omega

/-- The page value's size: the empty page's + its items list's − the empty list's. -/
theorem printSize_page (pp : PagePlan) (items : List Value) :
    printSize (.obj (Value.sortMembers (pageFields pp items))) + 2 =
      printSize (.obj (Value.sortMembers (pageFields pp []))) + printSize (.arr items) := by
  rw [printSize_sort, printSize_sort]
  simp only [pageFields, List.map_append, List.map_cons, List.map_nil, List.sum_append,
    List.sum_cons, List.sum_nil, List.length_append, List.length_cons, List.length_nil,
    memberSize_eq, printSize_nil]
  omega

/-- The frame's counted header size = the completed header's printed size (S + E-A28 + PartOK). -/
theorem pageFrame_size (S : StreamedSha) (shape : FvapiSpec.Store.Formats.Sha256Output32)
    (pp : PagePlan) (hparts : ∀ a ∈ partsOf pp.count (pp.position + 1) pp.rows, PartOK a) :
    (ObservePage.pageFrame pp).1 =
      printSize (.obj ((ObservePage.pageMembers pp).map (subst .header pp))) := by
  have hframe : (ObservePage.pageFrame pp).1 = printSize (.obj (ObservePage.pageMembers pp)) +
      (ObservePage.rowSums pp.count pp.rows).2 + ((ObservePage.rowSums pp.count pp.rows).1 - 1) +
      (partSums pp.count (pp.position + 1) pp.rows).2 +
      ((partSums pp.count (pp.position + 1) pp.rows).1 - 1) := rfl
  have h0 : ObservePage.pageMembers pp = Value.sortMembers (Value.sortMembers (okFields
      (.obj (Value.sortMembers (pageFields pp [])))) ++ [("blobs", .arr [])]) := by
    rw [pageMembers_eq]
    unfold headerMembers
    rw [filter_blobs_ok]
  have h1 := printSize_header (.obj (Value.sortMembers (pageFields pp []))) (.arr [])
  have h2 := printSize_header (.obj (Value.sortMembers
    (pageFields pp ((pp.rows.take pp.count).map emit)))) (blobsV pp)
  have h3 := printSize_page pp ((pp.rows.take pp.count).map emit)
  have h4 : printSize (.arr ((pp.rows.take pp.count).map emit)) =
      2 + ((pp.rows.take pp.count).map ObserveRows.Row.width).sum +
        ((pp.rows.take pp.count).length - 1) := by
    have hm : (pp.rows.take pp.count).map (printSize ∘ emit) =
        (pp.rows.take pp.count).map ObserveRows.Row.width :=
      List.map_congr_left fun r _ => emit_width S shape r
    rw [printSize_arr', List.map_map, List.length_map, hm]
  have h5 : printSize (blobsV pp) =
      2 + ((partsOf pp.count (pp.position + 1) pp.rows).map metaWidth).sum +
        ((partsOf pp.count (pp.position + 1) pp.rows).length - 1) := by
    have hm : (partsOf pp.count (pp.position + 1) pp.rows).map (printSize ∘ metaOf) =
        (partsOf pp.count (pp.position + 1) pp.rows).map metaWidth :=
      List.map_congr_left fun a ha => metaWidth_eq S shape a (hparts a ha)
    unfold blobsV
    rw [printSize_arr', List.map_map, List.length_map, hm]
  rw [hframe, pageMembers_subst, rowSums_eq, partSums_eq, h0, h1, h2, printSize_nil]
  omega

theorem atts_bytes : ∀ (atts : List Sourced), (∀ a ∈ atts, PartOK a) →
    (atts.map Sourced.attachment).flatMap (fun a =>
        (s!"{a.id} {a.data.size}\n").toUTF8.data.toList ++ a.data.data.toList) =
      atts.flatMap fun a => (line a).data.toList ++ a.bytes.take a.length
  | [], _ => rfl
  | a :: as, h => by
    rw [List.map_cons, List.flatMap_cons, List.flatMap_cons,
      atts_bytes as fun a' h' => h a' (List.mem_cons_of_mem _ h'), attachment_data,
      attachment_size a (h a List.mem_cons_self)]
    simp only [line, Sourced.attachment]

/-- The bytes `DevProtocol.writeFrame output header attachments` writes, its writes in order;
`none` = it throws before writing (no object header, a header over 16 MiB). -/
def frameBytes (header : Value) (attachments : List DevProtocol.Attachment) :
    Option (List UInt8) :=
  match DevProtocol.completeHeader header attachments with
  | .error _ => none
  | .ok complete =>
    if 16777216 < (print complete).size then none
    else some ((s!"{(print complete).size}\n").toUTF8.data.toList ++ (print complete).data.toList ++
      (s!"{attachments.length}\n").toUTF8.data.toList ++
      attachments.flatMap fun a => (s!"{a.id} {a.data.size}\n").toUTF8.data.toList ++
        a.data.data.toList)

/-- The bytes `DevProtocol.writeFrameStreamed output header attachments` writes, in order: the
header's counted length, its text step by step, then the attachments; `none` = it throws before
writing (no object header, a header over 16 MiB). -/
def valueBytes (header : Value) (attachments : List DevProtocol.Attachment) :
    Option (List UInt8) :=
  match DevProtocol.completeHeader header attachments with
  | .error _ => none
  | .ok complete =>
    if 16777216 < printSize complete then none
    else some ((s!"{printSize complete}\n").toUTF8.data.toList ++ drain [.val complete] ++
      (s!"{attachments.length}\n").toUTF8.data.toList ++
      attachments.flatMap fun a => (s!"{a.id} {a.data.size}\n").toUTF8.data.toList ++
        a.data.data.toList)

/-- A value reply's streamed bytes = the frozen writer's, for every header + attachment list. -/
theorem valueBytes_eq (header : Value) (attachments : List DevProtocol.Attachment) :
    valueBytes header attachments = frameBytes header attachments := by
  unfold valueBytes frameBytes
  cases DevProtocol.completeHeader header attachments with
  | error _ => rfl
  | ok complete =>
    obtain ⟨size, text⟩ := FvapiProof.Store.N26Writer.streamed_header complete
    simp only [size, text]

theorem ok_fields (r : Value) :
    DevRender.ok "diagnostic-page" r = .obj (Value.sortMembers (okFields r)) := rfl

theorem denote_page (pp : PagePlan) : (ObservePage.FramePlan.page pp).denote =
    (DevRender.ok "diagnostic-page" (ObservePage.pageValueOf pp.id pp.name pp.total pp.position
      pp.count ((pp.rows.take pp.count).map ObserveRows.Row.build)),
      ObservePage.pageAtts pp.position (pp.rows.filterMap ObserveRows.Row.part?) pp.count) := rfl

/-- The bytes `ObservePage.write` writes for a page plan (its frame drained); `none` = it throws
before writing (a header over 16 MiB). -/
def pageBytes (pp : PagePlan) : Option (List UInt8) :=
  if 16777216 < (ObservePage.pageFrame pp).1 then none
  else some (drainP (ObservePage.pageFrame pp).2)

/-- SW-N26s c2, the writer: a page plan's drained bytes = the frozen `writeFrame`'s for the page it
denotes (both refuse the same headers), under E-A58 premise S + E-A28, its rows' parts uniform
(all or none) and each part within its list + the wire's numbers. -/
theorem pageBytes_eq (S : StreamedSha) (shape : FvapiSpec.Store.Formats.Sha256Output32)
    (pp : PagePlan) (hu : (∀ r ∈ pp.rows, r.part? = none) ∨ (∀ r ∈ pp.rows, r.part?.isSome))
    (hparts : ∀ a ∈ partsOf pp.count (pp.position + 1) pp.rows, PartOK a) :
    pageBytes pp = frameBytes (ObservePage.FramePlan.page pp).denote.1
      (ObservePage.FramePlan.page pp).denote.2 := by
  have hatts := partsOf_pageAtts pp hu
  have hitems : (pp.rows.take pp.count).map emit =
      (pp.rows.take pp.count).map ObserveRows.Row.build :=
    List.map_congr_left fun r _ => emit_eq S r
  have hblobs : blobsV pp = .arr ((ObservePage.pageAtts pp.position
      (pp.rows.filterMap ObserveRows.Row.part?) pp.count).map
        Fvapi.Store.DevProtocol.attachmentMeta) := by
    unfold blobsV
    rw [← hatts, List.map_map]
    exact congrArg Value.arr (List.map_congr_left fun a ha => metaOf_eq S a (hparts a ha))
  have hc : DevProtocol.completeHeader (ObservePage.FramePlan.page pp).denote.1
      (ObservePage.FramePlan.page pp).denote.2 =
      .ok (.obj ((ObservePage.pageMembers pp).map (subst .header pp))) := by
    rw [denote_page]
    dsimp only
    rw [ok_fields, pageValueOf_fields]
    unfold DevProtocol.completeHeader
    dsimp only
    rw [filter_blobs_ok, pageMembers_subst, hitems, hblobs]
    rfl
  have hs := pageFrame_size S shape pp hparts
  have hp2 : (ObservePage.pageFrame pp).2 =
      [.raw (s!"{(ObservePage.pageFrame pp).1}\n").toUTF8,
        .obj .header (ObservePage.pageMembers pp) pp,
        .raw (s!"{(partSums pp.count (pp.position + 1) pp.rows).1}\n").toUTF8,
        .atts pp.count (pp.position + 1) pp.rows] := rfl
  unfold pageBytes frameBytes
  rw [hc, hp2, hs, denote_page]
  dsimp only
  rw [← FvapiProof.Json.Size.printSize_eq, drainP_eq, print_canonical, ← hatts, List.length_map,
    atts_bytes _ hparts, partSums_eq]
  simp only [restAll, List.flatMap_cons, List.flatMap_nil, restP, List.append_nil,
    List.append_assoc]

/-! ## The held route: a page plan meets the writer's premises -/

theorem partsOf_mem : ∀ (n ord : Nat) (rs : List ObserveRows.Row) (a : Sourced),
    a ∈ partsOf n ord rs → (a.bytes, a.length) ∈ rs.filterMap ObserveRows.Row.part?
  | 0, _, _, _, h => by simp [partsOf] at h
  | _ + 1, _, [], _, h => by simp [partsOf] at h
  | n + 1, ord, r :: rs, a, h => by
    cases hp : r.part? with
    | some part =>
      simp only [partsOf, hp, List.mem_cons] at h
      rw [List.filterMap_cons, hp]
      rcases h with rfl | h'
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (partsOf_mem n (ord + 1) rs a h')
    | none =>
      simp only [partsOf, hp] at h
      rw [List.filterMap_cons, hp]
      exact partsOf_mem n ord rs a h

open FvapiProof.Store.N26Lazy (AllCaptured SourceOK)

/-- A captured section's page plan meets the writer's premises: its rows' parts are all or none
(`sectionRows_uniform`), and each part is the captured data section's (`dataParts_some`), within
its byte list and the wire's numbers (`capture_parts`). -/
theorem sourceRowsPlan_ok {e : DevTransfer.Transfer} {src : DevTransfer.ObsSource}
    (hchunk : FvapiProof.Store.N26Lazy.ChunkOK e) (hok : SourceOK src e.chunkBytes)
    (hcap : AllCaptured src e) {i : Nat} (hi : i < e.sections.size) (position limit : Nat)
    {pp : PagePlan}
    (hp : ObservePage.sourceRowsPlan src e.id e.sections[i].name e.chunkBytes
        e.sections[i].items.size position limit = some pp) :
    ((∀ r ∈ pp.rows, r.part? = none) ∨ (∀ r ∈ pp.rows, r.part?.isSome)) ∧
      ∀ a ∈ partsOf pp.count (pp.position + 1) pp.rows, PartOK a := by
  simp only [ObservePage.sourceRowsPlan, Option.map_eq_some_iff] at hp
  obtain ⟨count, -, rfl⟩ := hp
  refine ⟨FvapiProof.Store.N26Rows.sectionRows_uniform _ _ _ _ _ _ _ _, ?_⟩
  intro a ha
  obtain ⟨C, hC, hn, -, -⟩ := hcap i hi
  obtain ⟨-, hPOK⟩ := FvapiProof.Store.N26Lazy.capture_parts _ src.acks src.accepted e.chunkBytes
    hchunk.1 hchunk.wire C hC
  have hmem := partsOf_mem _ _ _ a ha
  rw [FvapiProof.Store.N26Rows.sectionRows_parts] at hmem
  by_cases hd : (e.sections[i].name == "data") = true
  · simp only [hd, ↓reduceIte] at hmem
    cases hm : src.machine with
    | none => simp [ObservePages.dataParts, hm] at hmem
    | some mt =>
      obtain ⟨inv, hreg⟩ := hok mt hm
      have hC' : C ∈ ModelCapture.sections (some (mt.map ModelTables.Tables.project)) src.acks
          src.accepted e.chunkBytes := by
        simpa [FvapiProof.Store.N26Lazy.captureOf, hm] using hC
      have hname : C.name = "data" := by
        rw [hn]
        simpa using hd
      rw [hm, hreg, FvapiProof.Store.N26Assembly.dataParts_some mt inv src.acks src.accepted
        e.chunkBytes C hC' hname] at hmem
      have hin : (a.bytes, a.length) ∈ C.parts :=
        Array.mem_toList_iff.mp (List.mem_of_mem_drop (List.mem_of_mem_take hmem))
      rcases hPOK with hz | ⟨-, hall⟩
      · rw [hz] at hin
        simp at hin
      · exact hall _ hin
  · have hd' : (e.sections[i].name == "data") = false := by simpa using hd
    simp [hd'] at hmem

#print axioms drainP_eq
#print axioms pageBytes_eq

end FvapiProof.Store.N26Emit
