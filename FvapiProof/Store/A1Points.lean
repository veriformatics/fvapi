import FvapiProof.Store.F2Codec
import FvapiProof.Store.Hist
import FvapiProof.Store.N6Index
import Fvapi.Store.PointSidecars

/-! Store walks SW-A1: the point sidecars' entry map + receipt set are exact for any histories (no
validity premise). The key orders are lawful: `entryCompare` = `compare` on `(id, revision)`,
`bytesCompare` = `List.compareLex` on the bytes. Inserted in chronological order (insert-if-absent),
the map answers each identity with its OLDEST entry (= `Hist.find?` = `entryAt`); the set of
printed receipts answers a receipt's print with exact full equality (`F2Codec.print_injective`).
`entryKeyOf?` = the exact C07 tuple. The frozen CAS fold (`latestEntryRevision`) = 0 without an
entry of that id, else some entry's revision. -/
namespace FvapiProof.Store.A1Points

open Fvapi.Store FvapiProof.Store.N6Index

/-! ### Key orders (the pair order = N6Index's `ordStringNat`) -/

theorem entry_compare_lex (first second : EntryKey) :
    entryCompare first second = compare first second := by
  obtain ⟨a, b⟩ := first
  obtain ⟨c, d⟩ := second
  show entryCompare (a, b) (c, d) = (compare a c).then (compare b d)
  unfold entryCompare
  dsimp only
  cases compare a c <;> rfl

instance : Std.TransCmp entryCompare := by
  have same : entryCompare = (compare : EntryKey → EntryKey → Ordering) :=
    funext fun a => funext fun b => entry_compare_lex a b
  rw [same]
  infer_instance

instance : Std.LawfulEqCmp entryCompare := by
  have same : entryCompare = (compare : EntryKey → EntryKey → Ordering) :=
    funext fun a => funext fun b => entry_compare_lex a b
  rw [same]
  infer_instance

theorem bytesCompareFrom_eq (a b : ByteArray) (i : Nat) :
    bytesCompareFrom a b i =
      List.compareLex compare (a.data.toList.drop i) (b.data.toList.drop i) := by
  unfold bytesCompareFrom
  by_cases ha : i < a.size
  · by_cases hb : i < b.size
    · have la : i < a.data.toList.length := by simpa using ha
      have lb : i < b.data.toList.length := by simpa using hb
      have ea : a.data.toList[i] = a[i] := by simp [ByteArray.getElem_eq_getElem_data]
      have eb : b.data.toList[i] = b[i] := by simp [ByteArray.getElem_eq_getElem_data]
      simp only [ha, hb, ↓reduceDIte]
      rw [List.drop_eq_getElem_cons la, List.drop_eq_getElem_cons lb, List.compareLex_cons_cons,
        ea, eb, ← bytesCompareFrom_eq a b (i + 1)]
      cases compare a[i] b[i] <;> rfl
    · have la : i < a.data.toList.length := by simpa using ha
      have lb : b.data.toList.length ≤ i := by simpa using Nat.le_of_not_lt hb
      simp only [ha, hb, ↓reduceDIte]
      rw [List.drop_eq_getElem_cons la, List.drop_eq_nil_of_le lb]
      rfl
  · have la : a.data.toList.length ≤ i := by simpa using Nat.le_of_not_lt ha
    simp only [ha, ↓reduceDIte]
    rw [List.drop_eq_nil_of_le la]
    by_cases hb : i < b.size
    · have lb : i < b.data.toList.length := by simpa using hb
      simp only [hb, ↓reduceIte]
      rw [List.drop_eq_getElem_cons lb]
      rfl
    · have lb : b.data.toList.length ≤ i := by simpa using Nat.le_of_not_lt hb
      simp only [hb, ↓reduceIte]
      rw [List.drop_eq_nil_of_le lb]
      rfl
termination_by a.size - i

theorem bytesCompare_eq (a b : ByteArray) :
    bytesCompare a b = List.compareLex compare a.data.toList b.data.toList := by
  unfold bytesCompare
  rw [bytesCompareFrom_eq, List.drop_zero, List.drop_zero]

theorem bytes_on : bytesCompare = compareOn (fun x : ByteArray => x.data.toList) :=
  funext fun a => funext fun b => bytesCompare_eq a b

instance : Std.TransCmp bytesCompare := by
  rw [bytes_on]
  infer_instance

instance : Std.LawfulEqCmp bytesCompare where
  compare_self {a} := by
    rw [bytesCompare_eq]
    exact Std.ReflCmp.compare_self
  eq_of_compare {a b} h := by
    rw [bytesCompare_eq] at h
    have lists : a.data.toList = b.data.toList := Std.LawfulEqCmp.eq_of_compare h
    cases a
    cases b
    simp only [ByteArray.mk.injEq]
    simpa using congrArg List.toArray lists

/-- Equal prints ⇔ equal values. -/
theorem print_compare_beq (v w : Fvapi.Json.Value) :
    (bytesCompare (Fvapi.Json.print v) (Fvapi.Json.print w) == .eq) =
      Decidable.decide (v = w) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h
    exact FvapiProof.Store.F2Codec.print_injective
      (congrArg (fun bytes : ByteArray => bytes.data.toList) (Std.LawfulEqCmp.eq_of_compare h))
  · rintro rfl
    exact Std.ReflCmp.compare_self

/-! ### The receipt set -/

theorem contains_foldl_receipts : ∀ (xs : List (Nat × Fvapi.Json.Value)) (set : ReceiptSet)
    (v : Fvapi.Json.Value),
    (xs.foldl (fun set pair => set.insert (Fvapi.Json.print pair.2)) set).contains
        (Fvapi.Json.print v) =
      (set.contains (Fvapi.Json.print v) || xs.any fun pair => Decidable.decide (pair.2 = v))
  | [], set, v => by simp
  | x :: xs, set, v => by
    rw [List.foldl_cons, contains_foldl_receipts xs, Std.TreeSet.contains_insert,
      print_compare_beq, List.any_cons]
    cases Decidable.decide (x.2 = v) <;> cases set.contains (Fvapi.Json.print v) <;> simp

/-- A delivery history's set of `base` extended by the NEW suffix of a history extending it. -/
theorem contains_extend_receipts {old new : Hist (Nat × Fvapi.Json.Value)} {set : ReceiptSet}
    (exact : ∀ v, set.contains (Fvapi.Json.print v) =
      old.any fun pair => Decidable.decide (pair.2 = v))
    (grown : old.toList <+: new.toList) (v : Fvapi.Json.Value) :
    ((new.drop old.length).foldl (fun set pair => set.insert (Fvapi.Json.print pair.2))
        set).contains (Fvapi.Json.print v) =
      new.any fun pair => Decidable.decide (pair.2 = v) := by
  obtain ⟨suffix, hs⟩ := grown
  rw [contains_foldl_receipts, exact v]
  simp only [FvapiProof.Store.Hist.any_eq, FvapiProof.Store.Hist.drop_eq,
    FvapiProof.Store.Hist.length_eq, ← hs, List.drop_left, List.any_append]

theorem contains_empty_receipts {h : Hist (Nat × Fvapi.Json.Value)} (empty : h.toList = [])
    (v : Fvapi.Json.Value) :
    (({} : ReceiptSet)).contains (Fvapi.Json.print v) =
      h.any fun pair => Decidable.decide (pair.2 = v) := by
  rw [FvapiProof.Store.Hist.any_eq, empty, List.any_nil]
  exact Std.TreeSet.contains_emptyc

theorem contains_full_receipts (h : Hist (Nat × Fvapi.Json.Value)) (v : Fvapi.Json.Value) :
    ((h.drop 0).foldl (fun set pair => set.insert (Fvapi.Json.print pair.2))
        ({} : ReceiptSet)).contains (Fvapi.Json.print v) =
      h.any fun pair => Decidable.decide (pair.2 = v) := by
  rw [contains_foldl_receipts, FvapiProof.Store.Hist.drop_eq, List.drop_zero,
    FvapiProof.Store.Hist.any_eq, Std.TreeSet.contains_emptyc, Bool.false_or]

/-! ### The entry map -/

theorem identity_beq (e : EntryId) (key : EntryKey) :
    (e == (⟨key.1, key.2⟩ : EntryId)) = Decidable.decide ((e.id, e.revision) = key) := by
  obtain ⟨id, r⟩ := e
  obtain ⟨a, b⟩ := key
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq, EntryId.mk.injEq, Prod.mk.injEq]

theorem get?_foldl_entries : ∀ (xs : List Entry) (map : EntryMap) (key : EntryKey),
    (xs.foldl (fun map entry =>
        map.insertIfNew (entry.identity.id, entry.identity.revision) entry) map).get? key =
      (map.get? key).or (xs.find? fun e => e.identity == ⟨key.1, key.2⟩)
  | [], map, key => by simp
  | x :: xs, map, key => by
    simp only [List.foldl_cons, List.find?_cons]
    rw [get?_foldl_entries xs, identity_beq]
    simp only [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insertIfNew,
      Std.LawfulEqCmp.compare_eq_iff_eq]
    cases hk : map[key]? with
    | some y =>
      have mem : key ∈ map := Std.TreeMap.mem_iff_contains.mpr
        (by rw [Std.TreeMap.contains_eq_isSome_getElem?, hk]; rfl)
      split
      · rename_i fresh
        exact (fresh.2 (by rw [fresh.1]; exact mem)).elim
      · rfl
    | none =>
      have absent : ¬ key ∈ map := fun mem => by
        have found := Std.TreeMap.mem_iff_contains.mp mem
        rw [Std.TreeMap.contains_eq_isSome_getElem?, hk] at found
        cases found
      split
      · rename_i fresh
        have same := fresh.1
        subst same
        simp
      · rename_i stale
        have other : (x.identity.id, x.identity.revision) ≠ key :=
          fun same => stale ⟨same, by rw [same]; exact absent⟩
        simp [other]

/-- An entry history's map of `base` extended by the NEW suffix of a history extending it. -/
theorem get?_extend_entries {old new : Hist Entry} {map : EntryMap}
    (exact : ∀ key : EntryKey, map.get? key = old.find? fun e => e.identity == ⟨key.1, key.2⟩)
    (grown : old.toList <+: new.toList) (key : EntryKey) :
    ((new.drop old.length).foldl (fun map entry =>
        map.insertIfNew (entry.identity.id, entry.identity.revision) entry) map).get? key =
      new.find? fun e => e.identity == ⟨key.1, key.2⟩ := by
  obtain ⟨suffix, hs⟩ := grown
  rw [get?_foldl_entries, exact key]
  simp only [FvapiProof.Store.Hist.find?_eq, FvapiProof.Store.Hist.drop_eq,
    FvapiProof.Store.Hist.length_eq, ← hs, List.drop_left, List.find?_append]

theorem get?_empty_entries {h : Hist Entry} (empty : h.toList = []) (key : EntryKey) :
    (({} : EntryMap)).get? key = h.find? fun e => e.identity == ⟨key.1, key.2⟩ := by
  rw [FvapiProof.Store.Hist.find?_eq, empty, List.find?_nil, Std.TreeMap.get?_eq_getElem?,
    Std.TreeMap.getElem?_emptyc]

theorem get?_full_entries (h : Hist Entry) (key : EntryKey) :
    ((h.drop 0).foldl (fun map entry =>
        map.insertIfNew (entry.identity.id, entry.identity.revision) entry)
        ({} : EntryMap)).get? key =
      h.find? fun e => e.identity == ⟨key.1, key.2⟩ := by
  rw [get?_foldl_entries, FvapiProof.Store.Hist.drop_eq, List.drop_zero,
    FvapiProof.Store.Hist.find?_eq, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_emptyc,
    Option.none_or]

/-! ### C07's exact tuple -/

theorem entryKeyOf?_eq_some {v : Fvapi.Json.Value} {key : EntryKey} :
    entryKeyOf? v = some key ↔ v = .obj [("id", .str key.1), ("revision", .int key.2)] := by
  constructor
  · intro h
    unfold entryKeyOf? at h
    split at h
    · simp only [Option.some.injEq] at h
      subst h
      rfl
    · cases h
  · rintro rfl
    rfl

/-- Two exact tuples are equal ⇔ they name the same key. -/
theorem tuple_eq {key : EntryKey} {e : EntryId} :
    (Fvapi.Json.Value.obj [("id", .str key.1), ("revision", .int key.2)] =
      .obj [("id", .str e.id), ("revision", .int e.revision)]) ↔ (e.id, e.revision) = key := by
  constructor
  · intro same
    have mine : entryKeyOf? (.obj [("id", .str key.1), ("revision", .int key.2)]) = some key :=
      entryKeyOf?_eq_some.mpr rfl
    have theirs : entryKeyOf? (.obj [("id", .str e.id), ("revision", .int e.revision)]) =
        some (e.id, e.revision) := entryKeyOf?_eq_some.mpr rfl
    rw [same, theirs] at mine
    exact Option.some.inj mine
  · intro same
    subst same
    rfl

/-! ### The frozen CAS fold -/

theorem latest_mono (id : String) : ∀ (l : List Entry) (acc : Nat),
    acc ≤ l.foldl (fun n e => if e.identity.id == id then max n e.identity.revision else n) acc
  | [], _ => Nat.le_refl _
  | x :: xs, acc => by
    simp only [List.foldl_cons]
    refine Nat.le_trans ?_ (latest_mono id xs _)
    split
    · exact Nat.le_max_left _ _
    · exact Nat.le_refl _

theorem latest_bound (id : String) : ∀ (l : List Entry) (acc : Nat) (e : Entry), e ∈ l →
    e.identity.id = id →
    e.identity.revision ≤
      l.foldl (fun n e => if e.identity.id == id then max n e.identity.revision else n) acc
  | [], _, _, member, _ => absurd member (List.not_mem_nil)
  | x :: xs, acc, e, member, hid => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp member with rfl | later
    · refine Nat.le_trans ?_ (latest_mono id xs _)
      simp only [hid, beq_self_eq_true, ↓reduceIte]
      exact Nat.le_max_right _ _
    · exact latest_bound id xs _ e later hid

theorem latest_cases (id : String) : ∀ (l : List Entry) (acc : Nat),
    l.foldl (fun n e => if e.identity.id == id then max n e.identity.revision else n) acc = acc ∨
      ∃ e ∈ l, e.identity.id = id ∧ e.identity.revision =
        l.foldl (fun n e => if e.identity.id == id then max n e.identity.revision else n) acc
  | [], _ => Or.inl rfl
  | x :: xs, acc => by
    simp only [List.foldl_cons]
    rcases latest_cases id xs (if x.identity.id == id then max acc x.identity.revision else acc)
      with same | ⟨e, member, hid, hrev⟩
    · rw [same]
      by_cases hx : x.identity.id = id
      · by_cases le : x.identity.revision ≤ acc
        · left
          simp [hx, Nat.max_eq_left le]
        · right
          refine ⟨x, List.mem_cons.mpr (Or.inl rfl), hx, ?_⟩
          simp [hx, Nat.max_eq_right (Nat.le_of_lt (Nat.lt_of_not_le le))]
      · left
        simp [hx]
    · exact Or.inr ⟨e, List.mem_cons_of_mem _ member, hid, hrev⟩

/-- An id held by some entry: the frozen fold's value is some such entry's revision. -/
theorem latest_attained {s : State} {id : String}
    (held : ∃ e ∈ s.entries.toList, e.identity.id = id) :
    ∃ e ∈ s.entries.toList, e.identity.id = id ∧
      e.identity.revision = latestEntryRevision s id := by
  obtain ⟨e, member, hid⟩ := held
  have inNewest : e ∈ s.entries.newest := by
    rw [FvapiProof.Store.Hist.toList_def] at member
    exact List.mem_reverse.mp member
  unfold latestEntryRevision
  rcases latest_cases id s.entries.newest 0 with zero | ⟨x, xm, xid, xrev⟩
  · refine ⟨e, member, hid, ?_⟩
    have bound := latest_bound id s.entries.newest 0 e inNewest hid
    rw [zero] at bound ⊢
    exact Nat.le_zero.mp bound
  · refine ⟨x, ?_, xid, xrev⟩
    rw [FvapiProof.Store.Hist.toList_def]
    exact List.mem_reverse.mpr xm

/-- No entry of that id: the frozen fold's start, 0. -/
theorem latest_absent {s : State} {id : String}
    (missing : ¬ ∃ e ∈ s.entries.toList, e.identity.id = id) : latestEntryRevision s id = 0 := by
  unfold latestEntryRevision
  rcases latest_cases id s.entries.newest 0 with zero | ⟨x, xm, xid, -⟩
  · exact zero
  · refine absurd ⟨x, ?_, xid⟩ missing
    rw [FvapiProof.Store.Hist.toList_def]
    exact List.mem_reverse.mpr xm

end FvapiProof.Store.A1Points
