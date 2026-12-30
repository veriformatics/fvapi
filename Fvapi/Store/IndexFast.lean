import Fvapi.Store.GenIndex

/-! `index` + `currentRows` without their scans (cost close C1b, C7): a state's current rows + entry
heads from a map built in one pass + one filter each, and no search for duplicates where the sorted
keys ascend strictly. Compiled code runs the keyed texts in every module that imports this one
(`index_eq_keyed`, `currentRows_eq_keyed`). -/
namespace Fvapi.Store

/-- `currentRows`: the newest revision of each row, from a map built in one pass. -/
def currentRowsKeyed (state : State) : List Row :=
  let newest : Std.TreeMap (String × String) Nat rowCompare := state.revisions.newest.foldl
    (fun newest row => newest.insertIfNew (row.caller, row.id) row.revision) {}
  state.revisions.filter fun row => newest.get? (row.caller, row.id) == some row.revision

/-- `indexCandidates`: rows, open misses + entry heads from such maps. -/
def candidatesKeyed (state : State) : IndexKind → List IndexItem
  | .entryHeads =>
    let heads : Std.TreeMap String Nat compare := state.entries.newest.foldl (fun heads entry =>
      heads.insert entry.identity.id
        (max ((heads.get? entry.identity.id).getD 0) entry.identity.revision)) {}
    (state.entries.filter fun entry =>
      entry.identity.revision == (heads.get? entry.identity.id).getD 0).map
        (fun entry => .entryHead entry.identity)
  | .rows => (currentRowsKeyed state).map fun row => .row row.caller row.id row.revision
  | .openMiss => (currentRowsKeyed state).filterMap fun row =>
      if row.origin.kind = .miss ∧ (row.state = .queued ∨ row.state = .beingProved) then
        some (.openMiss row.caller row.origin.keys row.id row.revision)
      else none
  | kind => indexCandidates state kind

/-- `index`: strictly ascending after the sort ⇒ no item twice, so nothing to erase. -/
def indexKeyed (state : State) (kind : IndexKind) : List IndexItem :=
  let items := candidatesKeyed state kind
  let order := fun a b => !decide (KeyLess (indexKey b) (indexKey a))
  let sorted := items.mergeSort order
  if ascending (fun a b => KeyLess (indexKey a) (indexKey b)) sorted then sorted
  else items.eraseDups.mergeSort order

/-! ### Equality -/

private instance : Ord (String × String) := lexOrd

private theorem row_compare_lex (first second : String × String) :
    rowCompare first second = compare first second := by
  obtain ⟨a, b⟩ := first
  obtain ⟨c, d⟩ := second
  show rowCompare (a, b) (c, d) = (compare a c).then (compare b d)
  unfold rowCompare
  dsimp only
  cases compare a c <;> rfl

private theorem row_compare_same :
    rowCompare = (compare : String × String → String × String → Ordering) :=
  funext fun a => funext fun b => row_compare_lex a b

private instance : Std.TransCmp rowCompare := by
  rw [row_compare_same]
  infer_instance

private instance : Std.LawfulEqCmp rowCompare := by
  rw [row_compare_same]
  infer_instance

private theorem rowCompare_eq {first second : String × String} :
    rowCompare first second = .eq ↔ first = second := Std.LawfulEqCmp.compare_eq_iff_eq

private theorem atomLess_irrefl (a : KeyAtom) : ¬ AtomLess a a := by
  cases a <;> simp [AtomLess]

private theorem atomLess_trans {a b c : KeyAtom} (first : AtomLess a b) (second : AtomLess b c) :
    AtomLess a c := by
  cases a <;> cases b <;> cases c <;> simp_all [AtomLess]
  · exact String.lt_trans first second
  · omega

private theorem less_irrefl (key : List KeyAtom) : ¬ KeyLess key key := by
  induction key with
  | nil => simp [KeyLess]
  | cons head tail ih => simp [KeyLess, atomLess_irrefl, ih]

private theorem less_trans {a b c : List KeyAtom} (first : KeyLess a b) (second : KeyLess b c) :
    KeyLess a c := by
  induction a generalizing b c with
  | nil => cases b <;> cases c <;> simp_all [KeyLess]
  | cons head tail ih =>
    cases b <;> cases c <;> simp_all [KeyLess]
    grind [atomLess_trans]

private theorem currentRowsKeyed_eq (state : State) :
    currentRowsKeyed state = currentRows state := by
  have newest : ∀ (xs : List Row) (map : Std.TreeMap (String × String) Nat rowCompare)
      (caller id : String),
      (xs.foldl (fun newest row => newest.insertIfNew (row.caller, row.id) row.revision) map).get?
          (caller, id) = (map.get? (caller, id)).or
        ((xs.find? fun row => row.caller == caller && row.id == id).map Row.revision) := by
    intro xs
    induction xs with
    | nil => intro map caller id; simp
    | cons x rest ih =>
      intro map caller id
      rw [List.foldl_cons, ih]
      simp only [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insertIfNew,
        rowCompare_eq, Std.TreeMap.mem_iff_contains, Std.TreeMap.contains_eq_isSome_getElem?,
        List.find?_cons]
      by_cases same : (x.caller, x.id) = (caller, id)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
        cases map[(x.caller, x.id)]? <;> simp
      · have unequal : (x.caller == caller && x.id == id) = false := by
          rw [Bool.and_eq_false_iff]
          simp only [beq_eq_false_iff_ne]
          by_cases callers : x.caller = caller
          · exact .inr fun ids => same (by rw [callers, ids])
          · exact .inl callers
        simp [same, unequal]
  have scan : ∀ (row : Row) (xs : List Row), rowIsCurrentScan row xs =
      ((xs.find? fun x => x.caller == row.caller && x.id == row.id).map Row.revision ==
        some row.revision) := by
    intro row xs
    induction xs with
    | nil => rfl
    | cons x rest ih =>
      rw [rowIsCurrentScan, List.find?_cons]
      split
      · rename_i same
        simp [same]
      · rename_i other
        rw [ih]
        simp only [Bool.not_eq_true] at other
        simp [other]
  unfold currentRowsKeyed currentRows
  dsimp only
  congr 1
  funext row
  rw [newest, rowIsCurrent, scan]
  simp

private theorem candidatesKeyed_eq (state : State) (kind : IndexKind) :
    candidatesKeyed state kind = indexCandidates state kind := by
  cases kind with
  | entryHeads =>
    have heads : ∀ (xs : List Entry) (map : Std.TreeMap String Nat compare) (id : String),
        ((xs.foldl (fun heads entry => heads.insert entry.identity.id
            (max ((heads.get? entry.identity.id).getD 0) entry.identity.revision)) map).get?
              id).getD 0 =
          xs.foldl (fun n entry => if entry.identity.id == id then
            max n entry.identity.revision else n) ((map.get? id).getD 0) := by
      intro xs
      induction xs with
      | nil => intro map id; rfl
      | cons x rest ih =>
        intro map id
        rw [List.foldl_cons, List.foldl_cons, ih]
        congr 1
        by_cases same : x.identity.id = id
        · subst same
          simp
        · have unequal : (x.identity.id == id) = false := by simp [same]
          simp [Std.TreeMap.getElem?_insert, same, unequal]
    unfold candidatesKeyed indexCandidates latestEntryRevision
    dsimp only
    congr 2
    funext entry
    rw [heads]
    simp
  | rows => simp only [candidatesKeyed, indexCandidates, currentRowsKeyed_eq]
  | openMiss => simp only [candidatesKeyed, indexCandidates, currentRowsKeyed_eq]
  | _ => rfl

private theorem eraseDups_nodup {α : Type} [BEq α] [LawfulBEq α] : ∀ {items : List α}, items.Nodup →
    items.eraseDups = items
  | [], _ => rfl
  | a :: rest, nodup => by
    obtain ⟨absent, inner⟩ := List.nodup_cons.mp nodup
    have kept : rest.filter (fun x => !x == a) = rest := List.filter_eq_self.mpr fun x member => by
      simpa using fun same : x = a => absent (same ▸ member)
    rw [List.eraseDups_cons, kept, eraseDups_nodup inner]

@[csimp] theorem currentRows_eq_keyed : @currentRows = @currentRowsKeyed :=
  funext fun state => (currentRowsKeyed_eq state).symm

@[csimp] theorem index_eq_keyed : @index = @indexKeyed := by
  funext state kind
  symm
  unfold indexKeyed index
  simp only [candidatesKeyed_eq]
  split
  · rename_i strict
    have sorted : ((indexCandidates state kind).mergeSort fun a b =>
        !decide (KeyLess (indexKey b) (indexKey a))).Nodup :=
      List.Pairwise.imp (S := (· ≠ ·)) (fun {a b} less (same : a = b) =>
        less_irrefl (indexKey b) (by rwa [same] at less))
        ((ascending_iff (before := fun a b => KeyLess (indexKey a) (indexKey b))
          (fun _ _ _ => less_trans) _).1 strict)
    rw [eraseDups_nodup ((List.mergeSort_perm _ _).nodup_iff.mp sorted)]
  · rfl

end Fvapi.Store
