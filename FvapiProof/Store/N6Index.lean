import FvapiProof.Store.Hist
import FvapiProof.Store.SnapshotLocal
import Fvapi.Store.GraphBy
import FvapiRef.Store.GenIndex

/-! Store walks SW-N6a: the committed indexes are exact (`GenExact`, `RowExact`) at genesis, every
seal extension and startup, and each lookup twin equals its frozen function on a state whose
authority + revisions extend the base's (`Extends`: chronological prefixes). -/
namespace FvapiProof.Store.N6Index

open Fvapi.Store

/-! ### Comparators: the lexicographic product orders -/

instance ordStringNat : Ord (String × Nat) := lexOrd
instance ordStringStringNat : Ord (String × String × Nat) := lexOrd
instance ordGenKey : Ord GenKey := lexOrd
instance ordStringString : Ord (String × String) := lexOrd

theorem gen_compare_lex (first second : GenKey) :
    genCompare first second = compare first second := by
  obtain ⟨a, b, c, d⟩ := first
  obtain ⟨e, f, g, h⟩ := second
  show genCompare (a, b, c, d) (e, f, g, h) =
    (compare a e).then ((compare b f).then ((compare c g).then (compare d h)))
  unfold genCompare
  dsimp only
  cases compare a e <;> cases compare b f <;> cases compare c g <;> rfl

theorem row_compare_lex (first second : String × String) :
    rowCompare first second = compare first second := by
  obtain ⟨a, b⟩ := first
  obtain ⟨c, d⟩ := second
  show rowCompare (a, b) (c, d) = (compare a c).then (compare b d)
  unfold rowCompare
  dsimp only
  cases compare a c <;> rfl

instance : Std.TransCmp genCompare := by
  have same : genCompare = (compare : GenKey → GenKey → Ordering) :=
    funext fun a => funext fun b => gen_compare_lex a b
  rw [same]
  infer_instance

instance : Std.LawfulEqCmp genCompare := by
  have same : genCompare = (compare : GenKey → GenKey → Ordering) :=
    funext fun a => funext fun b => gen_compare_lex a b
  rw [same]
  infer_instance

instance : Std.TransCmp rowCompare := by
  have same : rowCompare = (compare : String × String → String × String → Ordering) :=
    funext fun a => funext fun b => row_compare_lex a b
  rw [same]
  infer_instance

instance : Std.LawfulEqCmp rowCompare := by
  have same : rowCompare = (compare : String × String → String × String → Ordering) :=
    funext fun a => funext fun b => row_compare_lex a b
  rw [same]
  infer_instance

/-- A left inverse of `genKey` (proof only): the encoding is injective. -/
def genKeyDecode : GenKey → Option LogicalRef
  | (0, id, _, revision) => some (.entry ⟨id, revision⟩)
  | (1, caller, id, _) => some (.origin caller id)
  | (2, caller, id, revision) => some (.row caller id revision)
  | (3, _, _, ordinal) => some (.audit ordinal)
  | (4, caller, id, _) => some (.answer caller id)
  | (5, id, _, revision) => some (.admission ⟨id, revision⟩)
  | (6, _, _, operation) => some (.delivery operation)
  | (7, name, hex, bytes) => (kindOfName name).map fun kind => .descriptor ⟨kind, ⟨hex⟩, bytes⟩
  | _ => none

theorem kind_of_name (kind : Kind) : kindOfName (kindName kind) = some kind := by
  cases kind <;> rfl

theorem genKey_decode (ref : LogicalRef) : genKeyDecode (genKey ref) = some ref := by
  cases ref with
  | descriptor reference =>
    obtain ⟨kind, ⟨hex⟩, bytes⟩ := reference
    show (kindOfName (kindName kind)).map _ = _
    rw [kind_of_name]
    rfl
  | _ => rfl

theorem genKey_inj {first second : LogicalRef} (same : genKey first = genKey second) :
    first = second := by
  have decoded := congrArg genKeyDecode same
  rw [genKey_decode, genKey_decode] at decoded
  exact Option.some.inj decoded

/-! ### Exactness -/

/-- The committed generation index = `introducedGeneration` of the base state. -/
def GenExact (gens : GenIndex) (state : State) : Prop :=
  ∀ ref, gens.get? (genKey ref) = introducedGeneration state ref

/-- The committed row index at each (caller, id), absent = `[]`, = the base state's revisions of
that row, newest-first, with multiplicity. -/
def RowExact (rows : RowIndex) (state : State) : Prop :=
  ∀ caller id, (rows.get? (caller, id)).getD [] =
    state.revisions.newest.filter fun row => row.caller == caller && row.id == id

/-- `later`'s authority + revisions extend `base`'s (chronological prefixes). -/
def Extends (base later : State) : Prop :=
  base.authority.toList <+: later.authority.toList ∧
    base.revisions.toList <+: later.revisions.toList

theorem extends_refl (state : State) : Extends state state :=
  ⟨List.prefix_refl _, List.prefix_refl _⟩

theorem extends_trans {first second third : State} (a : Extends first second)
    (b : Extends second third) : Extends first third :=
  ⟨a.1.trans b.1, a.2.trans b.2⟩

theorem genCompare_eq {first second : GenKey} :
    genCompare first second = .eq ↔ first = second :=
  Std.LawfulEqCmp.compare_eq_iff_eq

theorem rowCompare_eq {first second : String × String} :
    rowCompare first second = .eq ↔ first = second :=
  Std.LawfulEqCmp.compare_eq_iff_eq

/-! ### Index construction -/

theorem insertIfNew_get (gens : GenIndex) (root ref : LogicalRef) (generation : Nat) :
    (gens.insertIfNew (genKey root) generation).get? (genKey ref) =
      if root = ref then (gens.get? (genKey ref)).or (some generation)
      else gens.get? (genKey ref) := by
  simp only [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insertIfNew, genCompare_eq,
    Std.TreeMap.mem_iff_contains, Std.TreeMap.contains_eq_isSome_getElem?]
  by_cases same : root = ref
  · subst same
    cases gens[genKey root]? <;> simp
  · have different : genKey root ≠ genKey ref := fun h => same (genKey_inj h)
    simp [same, different]

theorem roots_get (gens : GenIndex) (roots : List LogicalRef) (generation : Nat)
    (ref : LogicalRef) :
    (roots.foldl (fun gens root => gens.insertIfNew (genKey root) generation) gens).get?
        (genKey ref) =
      (gens.get? (genKey ref)).or (if roots.contains ref then some generation else none) := by
  induction roots generalizing gens with
  | nil => simp
  | cons root rest ih =>
    rw [List.foldl_cons, ih, insertIfNew_get]
    by_cases same : root = ref
    · subst same
      cases gens.get? (genKey root) <;> simp
    · have different : ref ≠ root := fun h => same h.symm
      simp [same, different]

theorem extend_get (gens : GenIndex) (events : List Event) (ref : LogicalRef) :
    (gens.extend events).get? (genKey ref) =
      (gens.get? (genKey ref)).or
        ((events.find? fun event => event.roots.contains ref).map Event.generation) := by
  induction events generalizing gens with
  | nil => simp [GenIndex.extend]
  | cons event rest ih =>
    unfold GenIndex.extend at ih ⊢
    rw [List.foldl_cons, ih, roots_get]
    rw [List.find?_cons]
    cases found : event.roots.contains ref <;> cases gens.get? (genKey ref) <;> simp

theorem rows_extend_get (rows : RowIndex) (revisions : List Row) (caller id : String) :
    ((rows.extend revisions).get? (caller, id)).getD [] =
      (revisions.filter fun row => row.caller == caller && row.id == id).reverse ++
        (rows.get? (caller, id)).getD [] := by
  induction revisions generalizing rows with
  | nil => simp [RowIndex.extend]
  | cons row rest ih =>
    unfold RowIndex.extend at ih ⊢
    rw [List.foldl_cons, ih]
    simp only [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert, rowCompare_eq,
      List.filter_cons]
    by_cases same : (row.caller, row.id) = (caller, id)
    · simp only [Prod.mk.injEq] at same
      obtain ⟨rfl, rfl⟩ := same
      simp
    · have key : (row.caller == caller && row.id == id) = false := by
        simp only [Prod.mk.injEq, not_and] at same
        by_cases first : row.caller = caller
        · simp [first, same first]
        · simp [first]
      simp [same, key]

/-- Startup (both routes) + genesis: the indexes of a state are exact for it. -/
theorem genExact_ofState (state : State) : GenExact (GenIndex.ofState state) state := by
  intro ref
  unfold GenIndex.ofState
  rw [extend_get]
  simp [introducedGeneration, FvapiProof.Store.Hist.find?_eq, FvapiProof.Store.Hist.drop_eq]

theorem rowExact_ofState (state : State) : RowExact (RowIndex.ofState state) state := by
  intro caller id
  unfold RowIndex.ofState
  rw [rows_extend_get]
  simp [FvapiProof.Store.Hist.drop_eq, FvapiProof.Store.Hist.toList_def, List.filter_reverse]

theorem genExact_empty {state : State} (empty : state.authority.toList = []) :
    GenExact ({} : GenIndex) state := by
  intro ref
  simp [introducedGeneration, FvapiProof.Store.Hist.find?_eq, empty]

theorem rowExact_empty {state : State} (empty : state.revisions.newest = []) :
    RowExact ({} : RowIndex) state := by
  intro caller id
  simp [empty]

/-- Seal adoption: the committed index extended by the NEW entries is exact for the sealed
state (its histories extend the base's). -/
theorem genExact_extend {gens : GenIndex} {base state : State} (exact : GenExact gens base)
    (grown : base.authority.toList <+: state.authority.toList) :
    GenExact (gens.extend (state.authority.drop base.authority.length)) state := by
  intro ref
  obtain ⟨fresh, same⟩ := grown
  have dropped : state.authority.drop base.authority.length = fresh := by
    rw [FvapiProof.Store.Hist.drop_eq, FvapiProof.Store.Hist.length_eq, ← same]
    simp
  rw [extend_get, exact ref, dropped]
  simp only [introducedGeneration, FvapiProof.Store.Hist.find?_eq, ← same, List.find?_append]
  cases base.authority.toList.find? (fun event => event.roots.contains ref) <;> simp

theorem rowExact_extend {rows : RowIndex} {base state : State} (exact : RowExact rows base)
    (grown : base.revisions.toList <+: state.revisions.toList) :
    RowExact (rows.extend (state.revisions.drop base.revisions.length)) state := by
  intro caller id
  obtain ⟨fresh, same⟩ := grown
  rw [rows_extend_get, exact caller id]
  have newest : state.revisions.newest = fresh.reverse ++ base.revisions.newest := by
    have := congrArg List.reverse same
    simpa [FvapiProof.Store.Hist.toList_def] using this.symm
  rw [newest]
  simp [FvapiProof.Store.Hist.drop_eq, FvapiProof.Store.Hist.length_eq, ← same,
    List.filter_append, List.filter_reverse]

/-! ### Lookups -/

theorem findPrefix_append {α : Type} (p : α → Bool) (xs ys : List α) :
    findPrefix p xs.length (xs ++ ys) = xs.find? p := by
  induction xs with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
    simp only [List.length_cons, List.cons_append, findPrefix, List.find?_cons, ih]
    cases p x <;> rfl

theorem lastPrefix_append {α : Type} (p : α → Bool) (xs ys : List α) (found : Option α) :
    lastPrefix p xs.length (xs ++ ys) found = (xs.reverse.find? p).or found := by
  induction xs generalizing found with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
    simp only [List.length_cons, List.cons_append, lastPrefix, ih, List.reverse_cons,
      List.find?_append, List.find?_cons, List.find?_nil]
    cases p x <;> cases xs.reverse.find? p <;> rfl

private theorem oldest_eq {α : Type} (p : α → Bool) (a : α) (xs : List α) :
    some (Hist.oldest p a xs) = (xs.reverse.find? p).or (some a) := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [Hist.oldest, List.reverse_cons, List.find?_append, List.find?_cons,
      List.find?_nil]
    cases p x <;> simp only [Bool.false_eq_true, ↓reduceIte, ih]
    all_goals cases xs.reverse.find? p <;> rfl

theorem findScan_eq {α : Type} (p : α → Bool) (xs : List α) :
    Hist.findScan p xs = xs.reverse.find? p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [Hist.findScan, List.reverse_cons, List.find?_append, List.find?_cons,
      List.find?_nil]
    cases p x <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · simpa using ih
    · exact oldest_eq p x xs

/-- A grown history's spine = the NEW entries (newest-first) over the base's spine. -/
theorem newest_grown {α : Type} {base later : Hist α} {fresh : List α}
    (same : base.toList ++ fresh = later.toList) :
    later.newest = fresh.reverse ++ base.newest ∧
      later.length - base.length = fresh.reverse.length := by
  constructor
  · have spine : later.newest = later.toList.reverse := by
      rw [FvapiProof.Store.Hist.toList_def, List.reverse_reverse]
    rw [spine, ← same, List.reverse_append, FvapiProof.Store.Hist.toList_def, List.reverse_reverse]
  · rw [FvapiProof.Store.Hist.length_eq, FvapiProof.Store.Hist.length_eq, ← same]
    simp

theorem introducedGenerationIdx_eq {gens : GenIndex} {base state : State}
    (exact : GenExact gens base) (grown : base.authority.toList <+: state.authority.toList)
    (ref : LogicalRef) :
    introducedGenerationIdx gens base state ref = introducedGeneration state ref := by
  obtain ⟨fresh, same⟩ := grown
  obtain ⟨newest, count⟩ := newest_grown same
  unfold introducedGenerationIdx
  rw [exact ref, count, newest, lastPrefix_append, List.reverse_reverse]
  simp only [introducedGeneration, FvapiProof.Store.Hist.find?_eq, ← same, List.find?_append]
  cases base.authority.toList.find? (fun event => event.roots.contains ref) <;> simp

theorem latestRowIdx_eq {rows : RowIndex} {base state : State} (exact : RowExact rows base)
    (grown : base.revisions.toList <+: state.revisions.toList) (caller id : String) :
    latestRowIdx rows base state caller id = latestRow state caller id := by
  obtain ⟨fresh, same⟩ := grown
  obtain ⟨newest, count⟩ := newest_grown same
  unfold latestRowIdx latestRow Hist.findNewest?
  rw [count, newest, findPrefix_append, List.find?_append]
  cases fresh.reverse.find? (fun row => row.caller == caller && row.id == id) with
  | some row => rfl
  | none =>
    have spine := exact caller id
    simp only [Option.none_or]
    rw [← List.head?_filter, ← spine]
    cases rows.get? (caller, id) <;> rfl

theorem attemptsRevisionIdx_eq {rows : RowIndex} {base state : State} (exact : RowExact rows base)
    (grown : base.revisions.toList <+: state.revisions.toList) (caller id : String)
    (position : Nat) :
    attemptsRevisionIdx rows base state caller id position =
      state.revisions.find? (fun row => row.caller == caller && row.id == id &&
        decide (position ≤ row.attempts.length)) := by
  obtain ⟨fresh, same⟩ := grown
  obtain ⟨newest, count⟩ := newest_grown same
  have committed : (rows.get? (caller, id)).bind
      (Hist.findScan fun row => decide (position ≤ row.attempts.length)) =
      base.revisions.toList.find? (fun row => row.caller == caller && row.id == id &&
        decide (position ≤ row.attempts.length)) := by
    have spine := exact caller id
    have filtered : base.revisions.toList.find? (fun row => row.caller == caller &&
        row.id == id && decide (position ≤ row.attempts.length)) =
        ((base.revisions.newest.filter fun row =>
          row.caller == caller && row.id == id).reverse.find?
            fun row => decide (position ≤ row.attempts.length)) := by
      rw [← List.filter_reverse, ← FvapiProof.Store.Hist.toList_def, List.find?_filter]
      congr 1
    rw [filtered, ← spine, ← findScan_eq]
    cases rows.get? (caller, id) <;> rfl
  unfold attemptsRevisionIdx
  dsimp only
  rw [committed, count, newest, lastPrefix_append, List.reverse_reverse,
    FvapiProof.Store.Hist.find?_eq, ← same, List.find?_append]
  cases base.revisions.toList.find? (fun row => row.caller == caller && row.id == id &&
    decide (position ≤ row.attempts.length)) <;> simp

/-- The indexed oracle = the frozen per-position generation, every stream arm, position zero +
misses included. -/
theorem expectedStreamGenerationIdx_eq {gens : GenIndex} {rows : RowIndex} {base state : State}
    (genExact : GenExact gens base) (rowExact : RowExact rows base) (grown : Extends base state)
    (stream : Stream) (position : Nat) :
    expectedStreamGenerationIdx gens rows base state stream position =
      expectedStreamGeneration state stream position := by
  unfold expectedStreamGenerationIdx
  by_cases zero : position = 0
  · simp [zero, expectedStreamGeneration]
  simp only [zero, ↓reduceIte]
  cases stream with
  | attempts caller id =>
    unfold expectedStreamGeneration
    simp only [zero, ↓reduceIte]
    rw [attemptsRevisionIdx_eq rowExact grown.2]
    cases state.revisions.find? (fun row => row.caller == caller && row.id == id &&
      decide (position ≤ row.attempts.length)) with
    | none => rfl
    | some row => exact introducedGenerationIdx_eq genExact grown.1 _
  | evidence entry =>
    unfold expectedStreamGeneration
    simp only [zero, ↓reduceIte]
    exact introducedGenerationIdx_eq genExact grown.1 _
  | _ => rfl

end FvapiProof.Store.N6Index
