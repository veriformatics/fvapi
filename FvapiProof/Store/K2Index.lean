import FvapiProof.Store.K2Parts
import FvapiProof.Store.HistModel
import FvapiProof.Store.SurfaceIndex

/-! Store walks SW-K2 (semantic half): one kind's sidecar after a batch's NEW effects flattens to
the frozen `index` of the sealed state. This file, part 1: key lookup and edit membership on an
ascending item list, uniqueness of ascending lists, and the sidecar lookup `find?` = a lookup on
its projection. -/
namespace FvapiProof.Store.K2Index

open Fvapi.Store Std FvapiProof.Store.K2Tree FvapiProof.Store.K2Parts

section Lookup

theorem findItem_some {k : List KeyAtom} {x : IndexItem} : ∀ {items : List IndexItem},
    ItemsAscending items → (findItem k items = some x ↔ x ∈ items ∧ indexKey x = k)
  | [], _ => by simp [findItem]
  | y :: ys, asc => by
    have tail := List.pairwise_cons.mp asc
    have rest := findItem_some (k := k) (x := x) tail.2
    unfold findItem
    cases h : keyCompare (indexKey y) k with
    | lt =>
      simp only
      rw [rest]
      constructor
      · rintro ⟨member, keyIs⟩
        exact ⟨List.mem_cons_of_mem _ member, keyIs⟩
      · rintro ⟨member, keyIs⟩
        rcases List.mem_cons.mp member with rfl | inside
        · rw [keyIs, ReflCmp.compare_self (cmp := keyCompare)] at h
          cases h
        · exact ⟨inside, keyIs⟩
    | eq =>
      simp only [Option.some.injEq]
      have same : indexKey y = k := LawfulEqCmp.eq_of_compare h
      constructor
      · rintro rfl
        exact ⟨List.mem_cons_self .., same⟩
      · rintro ⟨member, keyIs⟩
        rcases List.mem_cons.mp member with rfl | inside
        · rfl
        · have less := tail.1 x inside
          rw [keyIs, ← same, ReflCmp.compare_self (cmp := keyCompare)] at less
          cases less
    | gt =>
      simp only [reduceCtorEq, false_iff, not_and]
      intro member keyIs
      rcases List.mem_cons.mp member with rfl | inside
      · rw [keyIs, ReflCmp.compare_self (cmp := keyCompare)] at h
        cases h
      · have less := tail.1 x inside
        rw [keyIs, h] at less
        cases less

theorem findItem_none {k : List KeyAtom} {items : List IndexItem} (asc : ItemsAscending items) :
    findItem k items = none ↔ ∀ x ∈ items, indexKey x ≠ k := by
  cases found : findItem k items with
  | none =>
    simp only [true_iff]
    intro x member keyIs
    have hit := (findItem_some asc).mpr ⟨member, keyIs⟩
    rw [found] at hit
    cases hit
  | some y =>
    simp only [reduceCtorEq, false_iff]
    intro all
    obtain ⟨member, keyIs⟩ := (findItem_some asc).mp found
    exact all y member keyIs

theorem findItem_below {k : List KeyAtom} : ∀ (lower items : List IndexItem), Below k lower →
    findItem k (lower ++ items) = findItem k items
  | [], _, _ => rfl
  | y :: ys, items, below => by
    have less := below y (List.mem_cons_self ..)
    simp only [List.cons_append, findItem, less]
    exact findItem_below ys items fun z member => below z (List.mem_cons_of_mem _ member)

theorem findItem_above {k : List KeyAtom} : ∀ (items upper : List IndexItem), Above k upper →
    findItem k (items ++ upper) = findItem k items
  | [], [], _ => rfl
  | [], y :: ys, above => by
    have more := above y (List.mem_cons_self ..)
    simp [findItem, more]
  | y :: ys, upper, above => by
    have rest := findItem_above ys upper above
    simp only [List.cons_append, findItem]
    cases keyCompare (indexKey y) k <;> simp only [rest]

/-- The sidecar lookup reads the part at or below the key: = a lookup on the projection. -/
theorem find?_eq {c : IndexChunks} (shape : Layout c) (k : List KeyAtom) :
    c.find? k = findItem k c.flatten := by
  unfold IndexChunks.find?
  cases found : c.parts.getEntryLE? k with
  | none =>
    have empty := empty_of_none shape found
    rw [flatten_of_toList empty]
    rfl
  | some entry =>
    obtain ⟨b, p⟩ := entry
    obtain ⟨pre, suf, split, atOrBelow, later⟩ := locate found
    rw [flatten_split split, findItem_above _ _ (suf_above shape split later),
      findItem_below _ _ (pre_below shape split atOrBelow)]
    rfl

end Lookup

section Membership

theorem editList_cons_lt {edit : IndexEdit} {z : IndexItem} {zs : List IndexItem}
    (less : keyCompare (indexKey z) edit.key = .lt) :
    editList edit (z :: zs) = z :: editList edit zs := by
  have passed := editItems_below edit [z] zs (fun y member => by
    simp only [List.mem_singleton] at member
    subst member
    exact less)
  simp only [List.singleton_append] at passed
  unfold editList
  rw [passed]
  cases editItems edit zs <;> rfl

theorem key_ne_of_cmp_lt {a b : List KeyAtom} (less : keyCompare a b = .lt) : a ≠ b := by
  intro same
  rw [same, ReflCmp.compare_self (cmp := keyCompare)] at less
  cases less

/-- Every item of an ascending list after a head above `k` lies above `k`. -/
theorem keys_after_gt {z : IndexItem} {zs : List IndexItem} {k : List KeyAtom}
    (asc : ItemsAscending (z :: zs)) (above : keyCompare (indexKey z) k = .gt) :
    ∀ w ∈ z :: zs, indexKey w ≠ k := by
  intro w member same
  rcases List.mem_cons.mp member with rfl | inside
  · rw [same, ReflCmp.compare_self (cmp := keyCompare)] at above
    cases above
  · have less := (List.pairwise_cons.mp asc).1 w inside
    rw [same, above] at less
    cases less

theorem mem_editList_insert (y x : IndexItem) : ∀ {items : List IndexItem},
    ItemsAscending items →
    (x ∈ editList (.insert y) items ↔
      x ∈ items ∨ (x = y ∧ ∀ z ∈ items, indexKey z ≠ indexKey y))
  | [], _ => by simp [editList, editItems]
  | z :: zs, asc => by
    have tail := List.pairwise_cons.mp asc
    have rest := mem_editList_insert y x tail.2
    cases h : keyCompare (indexKey z) (indexKey y) with
    | lt =>
      rw [editList_cons_lt (edit := .insert y) h]
      have ne := key_ne_of_cmp_lt h
      constructor
      · intro member
        rcases List.mem_cons.mp member with rfl | inside
        · exact Or.inl (List.mem_cons_self ..)
        · rcases rest.mp inside with old | ⟨rfl, all⟩
          · exact Or.inl (List.mem_cons_of_mem _ old)
          · refine Or.inr ⟨rfl, fun w member => ?_⟩
            rcases List.mem_cons.mp member with rfl | inner
            · exact ne
            · exact all w inner
      · rintro (old | ⟨rfl, all⟩)
        · rcases List.mem_cons.mp old with rfl | inside
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (rest.mpr (Or.inl inside))
        · exact List.mem_cons_of_mem _
            (rest.mpr (Or.inr ⟨rfl, fun w member => all w (List.mem_cons_of_mem _ member)⟩))
    | eq =>
      have unchanged : editList (.insert y) (z :: zs) = z :: zs := by
        simp [editList, editItems, IndexEdit.key, h]
      rw [unchanged]
      have same : indexKey z = indexKey y := LawfulEqCmp.eq_of_compare h
      constructor
      · exact Or.inl
      · rintro (inside | ⟨-, all⟩)
        · exact inside
        · exact absurd same (all z (List.mem_cons_self ..))
    | gt =>
      have changed : editList (.insert y) (z :: zs) = y :: z :: zs := by
        simp [editList, editItems, IndexEdit.key, h]
      rw [changed]
      have above := keys_after_gt asc h
      constructor
      · intro member
        rcases List.mem_cons.mp member with rfl | old
        · exact Or.inr ⟨rfl, above⟩
        · exact Or.inl old
      · rintro (old | ⟨rfl, -⟩)
        · exact List.mem_cons_of_mem _ old
        · exact List.mem_cons_self ..

theorem mem_editList_set (y x : IndexItem) : ∀ {items : List IndexItem},
    ItemsAscending items →
    (x ∈ editList (.set y) items ↔ (x ∈ items ∧ indexKey x ≠ indexKey y) ∨ x = y)
  | [], _ => by simp [editList, editItems]
  | z :: zs, asc => by
    have tail := List.pairwise_cons.mp asc
    have rest := mem_editList_set y x tail.2
    cases h : keyCompare (indexKey z) (indexKey y) with
    | lt =>
      rw [editList_cons_lt (edit := .set y) h]
      have ne := key_ne_of_cmp_lt h
      constructor
      · intro member
        rcases List.mem_cons.mp member with rfl | inside
        · exact Or.inl ⟨List.mem_cons_self .., ne⟩
        · rcases rest.mp inside with ⟨old, oldNe⟩ | new
          · exact Or.inl ⟨List.mem_cons_of_mem _ old, oldNe⟩
          · exact Or.inr new
      · rintro (⟨old, oldNe⟩ | new)
        · rcases List.mem_cons.mp old with rfl | inside
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (rest.mpr (Or.inl ⟨inside, oldNe⟩))
        · exact List.mem_cons_of_mem _ (rest.mpr (Or.inr new))
    | eq =>
      have same : indexKey z = indexKey y := LawfulEqCmp.eq_of_compare h
      have later : ∀ w ∈ zs, indexKey w ≠ indexKey y := by
        intro w member wSame
        have less := tail.1 w member
        rw [wSame, ← same, ReflCmp.compare_self (cmp := keyCompare)] at less
        cases less
      by_cases equal : y = z
      · have unchanged : editList (.set y) (z :: zs) = z :: zs := by
          subst equal
          simp [editList, editItems, IndexEdit.key, h]
        rw [unchanged]
        constructor
        · intro member
          rcases List.mem_cons.mp member with rfl | inside
          · exact Or.inr equal.symm
          · exact Or.inl ⟨List.mem_cons_of_mem _ inside, later x inside⟩
        · rintro (⟨old, -⟩ | rfl)
          · exact old
          · rw [equal]
            exact List.mem_cons_self ..
      · have changed : editList (.set y) (z :: zs) = y :: zs := by
          simp [editList, editItems, IndexEdit.key, h, equal]
        rw [changed]
        constructor
        · intro member
          rcases List.mem_cons.mp member with rfl | inside
          · exact Or.inr rfl
          · exact Or.inl ⟨List.mem_cons_of_mem _ inside, later x inside⟩
        · rintro (⟨old, oldNe⟩ | rfl)
          · rcases List.mem_cons.mp old with rfl | inside
            · exact absurd same oldNe
            · exact List.mem_cons_of_mem _ inside
          · exact List.mem_cons_self ..
    | gt =>
      have changed : editList (.set y) (z :: zs) = y :: z :: zs := by
        simp [editList, editItems, IndexEdit.key, h]
      rw [changed]
      have above := keys_after_gt asc h
      constructor
      · intro member
        rcases List.mem_cons.mp member with rfl | old
        · exact Or.inr rfl
        · exact Or.inl ⟨old, above x old⟩
      · rintro (⟨old, -⟩ | rfl)
        · exact List.mem_cons_of_mem _ old
        · exact List.mem_cons_self ..

theorem mem_editList_erase (k : List KeyAtom) (x : IndexItem) : ∀ {items : List IndexItem},
    ItemsAscending items → (x ∈ editList (.erase k) items ↔ x ∈ items ∧ indexKey x ≠ k)
  | [], _ => by simp [editList, editItems]
  | z :: zs, asc => by
    have tail := List.pairwise_cons.mp asc
    have rest := mem_editList_erase k x tail.2
    cases h : keyCompare (indexKey z) k with
    | lt =>
      rw [editList_cons_lt (edit := .erase k) h]
      have ne := key_ne_of_cmp_lt h
      constructor
      · intro member
        rcases List.mem_cons.mp member with rfl | inside
        · exact ⟨List.mem_cons_self .., ne⟩
        · obtain ⟨old, oldNe⟩ := rest.mp inside
          exact ⟨List.mem_cons_of_mem _ old, oldNe⟩
      · rintro ⟨old, oldNe⟩
        rcases List.mem_cons.mp old with rfl | inside
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (rest.mpr ⟨inside, oldNe⟩)
    | eq =>
      have same : indexKey z = k := LawfulEqCmp.eq_of_compare h
      have changed : editList (.erase k) (z :: zs) = zs := by
        simp [editList, editItems, IndexEdit.key, h]
      rw [changed]
      constructor
      · intro member
        refine ⟨List.mem_cons_of_mem _ member, fun xSame => ?_⟩
        have less := tail.1 x member
        rw [xSame, ← same, ReflCmp.compare_self (cmp := keyCompare)] at less
        cases less
      · rintro ⟨old, oldNe⟩
        rcases List.mem_cons.mp old with rfl | inside
        · exact absurd same oldNe
        · exact inside
    | gt =>
      have unchanged : editList (.erase k) (z :: zs) = z :: zs := by
        simp [editList, editItems, IndexEdit.key, h]
      rw [unchanged]
      exact ⟨fun member => ⟨member, keys_after_gt asc h x member⟩, fun both => both.1⟩

/-- Two ascending lists with the same items are equal. -/
theorem ascending_unique {xs ys : List IndexItem} (ascX : ItemsAscending xs)
    (ascY : ItemsAscending ys) (same : ∀ x, x ∈ xs ↔ x ∈ ys) : xs = ys := by
  have mapped := entries_unique (xs := xs.map fun x => (indexKey x, x))
    (ys := ys.map fun x => (indexKey x, x)) (List.pairwise_map.mpr ascX)
    (List.pairwise_map.mpr ascY) (fun e => by
      simp only [List.mem_map]
      constructor
      · rintro ⟨x, member, rfl⟩
        exact ⟨x, (same x).mp member, rfl⟩
      · rintro ⟨x, member, rfl⟩
        exact ⟨x, (same x).mpr member, rfl⟩)
  have back := congrArg (List.map Prod.snd) mapped
  simpa [List.map_map, Function.comp_def] using back

end Membership

#print axioms find?_eq
#print axioms ascending_unique

section Inserts

theorem keyOk_all (edit : IndexEdit) : ∀ item, (edit = .insert item ∨ edit = .set item) →
    indexKey item = edit.key := by
  intro item same
  rcases same with rfl | rfl <;> rfl

/-- One edit on a well-shaped sidecar: the shape stays, the projection takes the edit. -/
theorem apply_step {c : IndexChunks} (shape : Shape c) (edit : IndexEdit) :
    Shape (c.apply edit) ∧ (c.apply edit).flatten = editList edit c.flatten :=
  ⟨apply_shape shape edit (keyOk_all edit),
    apply_flatten (layout_of_shape shape) edit (keyOk_all edit)⟩

/-- A fold of inserts whose items are keyed injectively (with the sidecar's own items): the
projection gains exactly the inserted items. -/
theorem insert_fold {P : IndexItem → Prop}
    (inj : ∀ x y, P x → P y → indexKey x = indexKey y → x = y) :
    ∀ (xs : List IndexItem) {c : IndexChunks}, Shape c → (∀ z ∈ c.flatten, P z) →
      (∀ x ∈ xs, P x) →
      Shape (xs.foldl (fun c x => c.apply (.insert x)) c) ∧
      (∀ z ∈ (xs.foldl (fun c x => c.apply (.insert x)) c).flatten, P z) ∧
      ∀ x, x ∈ (xs.foldl (fun c x => c.apply (.insert x)) c).flatten ↔ x ∈ c.flatten ∨ x ∈ xs
  | [], _, shape, own, _ => ⟨shape, own, fun x => by simp⟩
  | y :: ys, c, shape, own, new => by
    obtain ⟨shape', flat'⟩ := apply_step shape (.insert y)
    have members : ∀ x, x ∈ (c.apply (.insert y)).flatten ↔ x ∈ c.flatten ∨ x = y := by
      intro x
      rw [flat', mem_editList_insert y x shape.ascending]
      constructor
      · rintro (old | ⟨same, -⟩)
        · exact Or.inl old
        · exact Or.inr same
      · rintro (old | same)
        · exact Or.inl old
        · by_cases present : ∃ z ∈ c.flatten, indexKey z = indexKey y
          · obtain ⟨z, member, keySame⟩ := present
            have equal := inj z y (own z member) (new y (List.mem_cons_self ..)) keySame
            rw [same, ← equal]
            exact Or.inl member
          · exact Or.inr ⟨same, fun z member keySame => present ⟨z, member, keySame⟩⟩
    have own' : ∀ z ∈ (c.apply (.insert y)).flatten, P z := by
      intro z member
      rcases (members z).mp member with old | same
      · exact own z old
      · rw [same]
        exact new y (List.mem_cons_self ..)
    obtain ⟨shapeF, ownF, membersF⟩ := insert_fold inj ys shape' own'
      (fun x member => new x (List.mem_cons_of_mem _ member))
    refine ⟨shapeF, ownF, fun x => ?_⟩
    rw [List.foldl_cons, membersF x, members x]
    constructor
    · rintro ((old | same) | inside)
      · exact Or.inl old
      · exact Or.inr (List.mem_cons.mpr (Or.inl same))
      · exact Or.inr (List.mem_cons_of_mem _ inside)
    · rintro (old | member)
      · exact Or.inl (Or.inl old)
      · rcases List.mem_cons.mp member with same | inside
        · exact Or.inl (Or.inr same)
        · exact Or.inr inside

/-- The insert-only entry kinds (every NEW entry only adds items). -/
def InsertKind (kind : IndexKind) : Prop :=
  kind = .entries ∨ kind = .spec ∨ kind = .digest ∨ kind = .subject

/-- The items one NEW entry inserts into an insert-only entry kind. -/
def entryNew (kind : IndexKind) (entry : Entry) : List IndexItem :=
  match kind with
  | .entries => [.entry entry.identity]
  | .spec => (arrayAt entry.payload "targets").map fun target =>
      .spec (textAt target "spec_id") entry.identity
  | .digest => (arrayAt entry.payload "targets").map fun target =>
      .digest (textAt target "statement_digest") entry.identity
  | .subject => (((member (field entry.payload "subject") "artifact_sha256").bind
      Fvapi.Json.Value.asStr?).map fun hash => .subject hash entry.identity).toList
  | _ => []

/-- The item shape of an insert-only entry kind. -/
def EntryShaped : IndexKind → IndexItem → Prop
  | .entries, x => ∃ a, x = .entry a
  | .spec, x => ∃ k a, x = .spec k a
  | .digest, x => ∃ k a, x = .digest k a
  | .subject, x => ∃ k a, x = .subject k a
  | _, _ => False

theorem entryId_eq {a b : EntryId} (id : a.id = b.id) (revision : a.revision = b.revision) :
    a = b := by
  cases a
  cases b
  simp_all

theorem entryShaped_inj : ∀ (kind : IndexKind) (x y : IndexItem), EntryShaped kind x →
    EntryShaped kind y → indexKey x = indexKey y → x = y
  | .entries, _, _, ⟨a, rfl⟩, ⟨b, rfl⟩, same => by
    simp [indexKey, entryKey] at same
    rw [entryId_eq same.1 same.2]
  | .spec, _, _, ⟨k, a, rfl⟩, ⟨l, b, rfl⟩, same => by
    simp [indexKey, entryKey] at same
    rw [same.1, entryId_eq same.2.1 same.2.2]
  | .digest, _, _, ⟨k, a, rfl⟩, ⟨l, b, rfl⟩, same => by
    simp [indexKey, entryKey] at same
    rw [same.1, entryId_eq same.2.1 same.2.2]
  | .subject, _, _, ⟨k, a, rfl⟩, ⟨l, b, rfl⟩, same => by
    simp [indexKey, entryKey] at same
    rw [same.1, entryId_eq same.2.1 same.2.2]
  | .entryHeads, _, _, bad, _, _ => False.elim bad
  | .rows, _, _, bad, _, _ => False.elim bad
  | .openMiss, _, _, bad, _, _ => False.elim bad
  | .idempotency, _, _, bad, _, _ => False.elim bad

theorem entryNew_shaped {kind : IndexKind} (hk : InsertKind kind) (e : Entry) :
    ∀ x ∈ entryNew kind e, EntryShaped kind x := by
  intro x member
  rcases hk with rfl | rfl | rfl | rfl
  · simp only [entryNew, List.mem_singleton] at member
    exact ⟨_, member⟩
  · simp only [entryNew, List.mem_map] at member
    obtain ⟨target, -, rfl⟩ := member
    exact ⟨_, _, rfl⟩
  · simp only [entryNew, List.mem_map] at member
    obtain ⟨target, -, rfl⟩ := member
    exact ⟨_, _, rfl⟩
  · simp only [entryNew, Option.mem_toList, Option.map_eq_some_iff] at member
    obtain ⟨hash, -, rfl⟩ := member
    exact ⟨_, _, rfl⟩

theorem applyEntry_eq {kind : IndexKind} (hk : InsertKind kind) (c : IndexChunks) (e : Entry) :
    c.applyEntry kind e = (entryNew kind e).foldl (fun c x => c.apply (.insert x)) c := by
  rcases hk with rfl | rfl | rfl | rfl
  · rfl
  · simp only [IndexChunks.applyEntry, entryNew, List.foldl_map]
  · simp only [IndexChunks.applyEntry, entryNew, List.foldl_map]
  · simp only [IndexChunks.applyEntry, entryNew]
    cases (member (field e.payload "subject") "artifact_sha256").bind Fvapi.Json.Value.asStr? <;>
      rfl

theorem mem_candidates_insertKind {kind : IndexKind} (hk : InsertKind kind) (s : State)
    (x : IndexItem) : x ∈ indexCandidates s kind ↔ ∃ e ∈ s.entries.toList, x ∈ entryNew kind e := by
  rcases hk with rfl | rfl | rfl | rfl
  · simp only [indexCandidates, FvapiProof.Store.Hist.map_eq, List.mem_map, entryNew,
      List.mem_singleton]
    constructor
    · rintro ⟨e, member, rfl⟩
      exact ⟨e, member, rfl⟩
    · rintro ⟨e, member, rfl⟩
      exact ⟨e, member, rfl⟩
  · simp only [indexCandidates, FvapiProof.Store.Hist.flatMap_eq, List.mem_flatMap, entryNew]
  · simp only [indexCandidates, FvapiProof.Store.Hist.flatMap_eq, List.mem_flatMap, entryNew]
  · simp only [indexCandidates, FvapiProof.Store.Hist.filterMap_eq, List.mem_filterMap, entryNew,
      Option.mem_toList]

/-- An insert-only entry kind over NEW entries: the projection = the candidates of every entry
so far. -/
theorem insertKind_fold {kind : IndexKind} (hk : InsertKind kind) :
    ∀ (new old : List Entry) {c : IndexChunks}, Shape c →
      (∀ x, x ∈ c.flatten ↔ ∃ e ∈ old, x ∈ entryNew kind e) →
      Shape (new.foldl (IndexChunks.applyEntry kind) c) ∧
      ∀ x, x ∈ (new.foldl (IndexChunks.applyEntry kind) c).flatten ↔
        ∃ e ∈ old ++ new, x ∈ entryNew kind e
  | [], old, _, shape, members => ⟨shape, by simpa using members⟩
  | e :: es, old, c, shape, members => by
    have own : ∀ z ∈ c.flatten, EntryShaped kind z := by
      intro z member
      obtain ⟨e', -, inside⟩ := (members z).mp member
      exact entryNew_shaped hk e' z inside
    obtain ⟨shape', -, members'⟩ := insert_fold (entryShaped_inj kind) (entryNew kind e) shape own
      (entryNew_shaped hk e)
    have step : ∀ x, x ∈ ((entryNew kind e).foldl (fun c x => c.apply (.insert x)) c).flatten ↔
        ∃ e' ∈ old ++ [e], x ∈ entryNew kind e' := by
      intro x
      rw [members' x, members x]
      constructor
      · rintro (⟨e', member, inside⟩ | inside)
        · exact ⟨e', List.mem_append_left _ member, inside⟩
        · exact ⟨e, List.mem_append_right _ (List.mem_singleton_self _), inside⟩
      · rintro ⟨e', member, inside⟩
        rcases List.mem_append.mp member with old' | single
        · exact Or.inl ⟨e', old', inside⟩
        · rw [List.mem_singleton] at single
          rw [single] at inside
          exact Or.inr inside
    have rest := insertKind_fold hk es (old ++ [e]) shape' step
    rw [List.foldl_cons, applyEntry_eq hk]
    simpa using rest

/-- SW-K2 semantic half, insert-only entry kinds: the sidecar after the batch's NEW entries holds
exactly the sealed state's candidates. -/
theorem insertKind_extend {kind : IndexKind} (hk : InsertKind kind) {before state : State}
    (grows : before.entries.toList <+: state.entries.toList) {c : IndexChunks} (shape : Shape c)
    (members : ∀ x, x ∈ c.flatten ↔ x ∈ indexCandidates before kind) :
    Shape ((state.entries.drop before.entries.length).foldl (IndexChunks.applyEntry kind) c) ∧
      ∀ x, x ∈ ((state.entries.drop before.entries.length).foldl
        (IndexChunks.applyEntry kind) c).flatten ↔ x ∈ indexCandidates state kind := by
  obtain ⟨tail, stateIs⟩ := grows
  have newIs : state.entries.drop before.entries.length = tail := by
    rw [FvapiProof.Store.Hist.drop_eq, FvapiProof.Store.Hist.length_eq, ← stateIs, List.drop_left]
  rw [newIs]
  have folded := insertKind_fold hk tail before.entries.toList shape
    (fun x => (members x).trans (mem_candidates_insertKind hk before x))
  refine ⟨folded.1, fun x => (folded.2 x).trans ?_⟩
  rw [mem_candidates_insertKind hk state x, ← stateIs]

#print axioms insertKind_extend

end Inserts

section Heads

/-- The highest revision of `id` among `es` (0 when absent). -/
def latestIn (es : List Entry) (id : String) : Nat :=
  ((es.filter fun e => e.identity.id == id).map fun e => e.identity.revision).foldl max 0

/-- The entry-heads set: one head per present id, at its highest revision. -/
def HeadSet (es : List Entry) (x : IndexItem) : Prop :=
  ∃ id, x = .entryHead ⟨id, latestIn es id⟩ ∧ ∃ e ∈ es, e.identity.id = id

theorem foldl_max_cases : ∀ (l : List Nat) (b : Nat), l.foldl max b = b ∨ l.foldl max b ∈ l
  | [], _ => Or.inl rfl
  | x :: xs, b => by
    rw [List.foldl_cons]
    rcases foldl_max_cases xs (max b x) with same | inside
    · rw [same]
      rcases Nat.le_total b x with le | le
      · right
        rw [Nat.max_eq_right le]
        exact List.mem_cons_self ..
      · left
        exact Nat.max_eq_left le
    · right
      exact List.mem_cons_of_mem _ inside

theorem foldl_max_le : ∀ (l : List Nat) (b : Nat), b ≤ l.foldl max b ∧ ∀ n ∈ l, n ≤ l.foldl max b
  | [], b => ⟨Nat.le_refl b, fun n member => by simp at member⟩
  | x :: xs, b => by
    obtain ⟨low, all⟩ := foldl_max_le xs (max b x)
    rw [List.foldl_cons]
    refine ⟨Nat.le_trans (Nat.le_max_left b x) low, fun n member => ?_⟩
    rcases List.mem_cons.mp member with same | inside
    · rw [same]
      exact Nat.le_trans (Nat.le_max_right b x) low
    · exact all n inside

theorem latest_achieved {es : List Entry} {id : String} (present : ∃ e ∈ es, e.identity.id = id) :
    ∃ e ∈ es, e.identity.id = id ∧ e.identity.revision = latestIn es id := by
  obtain ⟨e₀, m₀, i₀⟩ := present
  have bound := foldl_max_le ((es.filter fun e => e.identity.id == id).map
    fun e => e.identity.revision) 0
  rcases foldl_max_cases ((es.filter fun e => e.identity.id == id).map
    fun e => e.identity.revision) 0 with zero | inside
  · refine ⟨e₀, m₀, i₀, ?_⟩
    have le := bound.2 e₀.identity.revision
      (List.mem_map.mpr ⟨e₀, List.mem_filter.mpr ⟨m₀, by simp [i₀]⟩, rfl⟩)
    unfold latestIn
    omega
  · obtain ⟨e, filtered, revIs⟩ := List.mem_map.mp inside
    obtain ⟨m, idIs⟩ := List.mem_filter.mp filtered
    exact ⟨e, m, by simpa using idIs, revIs⟩

theorem latestIn_absent {es : List Entry} {id : String} (absent : ¬ ∃ e ∈ es, e.identity.id = id) :
    latestIn es id = 0 := by
  have empty : (es.filter fun e => e.identity.id == id) = [] := by
    rw [List.filter_eq_nil_iff]
    intro e member same
    exact absent ⟨e, member, by simpa using same⟩
  simp [latestIn, empty]

theorem latestIn_self (es : List Entry) (e : Entry) :
    latestIn (es ++ [e]) e.identity.id = max (latestIn es e.identity.id) e.identity.revision := by
  simp [latestIn, List.filter_append, List.foldl_append]

theorem latestIn_other (es : List Entry) (e : Entry) {id : String} (other : e.identity.id ≠ id) :
    latestIn (es ++ [e]) id = latestIn es id := by
  simp [latestIn, List.filter_append, other]

theorem mem_candidates_heads (s : State) (x : IndexItem) :
    x ∈ indexCandidates s .entryHeads ↔ HeadSet s.entries.toList x := by
  simp only [indexCandidates, FvapiProof.Store.Hist.filter_eq,
    FvapiProof.Store.TierB.latestEntryRevision_listMeaning, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨e, ⟨member, latest⟩, rfl⟩
    refine ⟨e.identity.id, ?_, e, member, rfl⟩
    have revIs : e.identity.revision = latestIn s.entries.toList e.identity.id := by
      unfold latestIn
      simpa using latest
    rw [← revIs]
  · rintro ⟨id, rfl, present⟩
    obtain ⟨e, member, idIs, revIs⟩ := latest_achieved present
    refine ⟨e, ⟨member, ?_⟩, ?_⟩
    · simp only [beq_iff_eq]
      rw [revIs, idIs]
      rfl
    · rw [entryId_eq (b := ⟨id, latestIn s.entries.toList id⟩) idIs revIs]

theorem heads_key {id : String} {n : Nat} : indexKey (.entryHead ⟨id, n⟩) = [.text id] := rfl

/-- Setting a head at or above the recorded one. -/
theorem heads_set {es : List Entry} {e : Entry} {c : IndexChunks} (shape : Shape c)
    (members : ∀ x, x ∈ c.flatten ↔ HeadSet es x)
    (le : latestIn es e.identity.id ≤ e.identity.revision) :
    Shape (c.apply (.set (.entryHead e.identity))) ∧
      ∀ x, x ∈ (c.apply (.set (.entryHead e.identity))).flatten ↔ HeadSet (es ++ [e]) x := by
  obtain ⟨shape', flat'⟩ := apply_step shape (.set (.entryHead e.identity))
  have topIs : latestIn (es ++ [e]) e.identity.id = e.identity.revision := by
    rw [latestIn_self]
    exact Nat.max_eq_right le
  refine ⟨shape', fun x => ?_⟩
  rw [flat', mem_editList_set _ x shape.ascending, members x]
  constructor
  · rintro (⟨⟨id, rfl, present⟩, keyNe⟩ | rfl)
    · have ne : e.identity.id ≠ id := by
        intro same
        apply keyNe
        simp [indexKey, same]
      obtain ⟨e', m, idIs⟩ := present
      exact ⟨id, by rw [latestIn_other es e ne], e', List.mem_append_left _ m, idIs⟩
    · refine ⟨e.identity.id, ?_, e, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩
      rw [topIs]
  · rintro ⟨id, rfl, present⟩
    by_cases same : e.identity.id = id
    · right
      rw [← same, topIs]
    · left
      obtain ⟨e', m, idIs⟩ := present
      rcases List.mem_append.mp m with old | single
      · refine ⟨⟨id, by rw [latestIn_other es e same], e', old, idIs⟩, ?_⟩
        intro keySame
        apply same
        simpa [indexKey] using keySame.symm
      · rw [List.mem_singleton] at single
        rw [single] at idIs
        exact absurd idIs same

/-- One NEW entry on the entry-heads sidecar. -/
theorem heads_step {es : List Entry} {e : Entry} {c : IndexChunks} (shape : Shape c)
    (members : ∀ x, x ∈ c.flatten ↔ HeadSet es x) :
    Shape (c.applyEntry .entryHeads e) ∧
      ∀ x, x ∈ (c.applyEntry .entryHeads e).flatten ↔ HeadSet (es ++ [e]) x := by
  have found := find?_eq (layout_of_shape shape) [.text e.identity.id]
  unfold IndexChunks.applyEntry
  simp only
  rw [found]
  by_cases present : ∃ e' ∈ es, e'.identity.id = e.identity.id
  · have hit : findItem [.text e.identity.id] c.flatten =
        some (.entryHead ⟨e.identity.id, latestIn es e.identity.id⟩) :=
      (findItem_some shape.ascending).mpr ⟨(members _).mpr ⟨_, rfl, present⟩, rfl⟩
    rw [hit]
    simp only
    by_cases le : latestIn es e.identity.id ≤ e.identity.revision
    · simp only [le, ↓reduceIte]
      exact heads_set shape members le
    · simp only [le, ↓reduceIte]
      have topIs : latestIn (es ++ [e]) e.identity.id = latestIn es e.identity.id := by
        rw [latestIn_self]
        exact Nat.max_eq_left (by omega)
      refine ⟨shape, fun x => (members x).trans ?_⟩
      constructor
      · rintro ⟨id, rfl, e', m, idIs⟩
        refine ⟨id, ?_, e', List.mem_append_left _ m, idIs⟩
        by_cases same : e.identity.id = id
        · rw [← same, topIs]
        · rw [latestIn_other es e same]
      · rintro ⟨id, rfl, e', m, idIs⟩
        by_cases same : e.identity.id = id
        · refine ⟨id, ?_, ?_⟩
          · rw [← same, topIs]
          · rw [← same]
            exact present
        · refine ⟨id, by rw [latestIn_other es e same], ?_⟩
          rcases List.mem_append.mp m with old | single
          · exact ⟨e', old, idIs⟩
          · rw [List.mem_singleton] at single
            rw [single] at idIs
            exact absurd idIs same
  · have miss : findItem [.text e.identity.id] c.flatten = none := by
      rw [findItem_none shape.ascending]
      intro x member keyIs
      obtain ⟨id, rfl, e', m, idIs⟩ := (members x).mp member
      have same : id = e.identity.id := by simpa [indexKey] using keyIs
      exact present ⟨e', m, idIs.trans same⟩
    rw [miss]
    simp only
    exact heads_set shape members (by rw [latestIn_absent present]; exact Nat.zero_le _)

theorem heads_fold : ∀ (new old : List Entry) {c : IndexChunks}, Shape c →
    (∀ x, x ∈ c.flatten ↔ HeadSet old x) →
    Shape (new.foldl (IndexChunks.applyEntry .entryHeads) c) ∧
      ∀ x, x ∈ (new.foldl (IndexChunks.applyEntry .entryHeads) c).flatten ↔ HeadSet (old ++ new) x
  | [], old, _, shape, members => ⟨shape, by simpa using members⟩
  | e :: es, old, c, shape, members => by
    obtain ⟨shape', members'⟩ := heads_step shape members (e := e)
    have rest := heads_fold es (old ++ [e]) shape' members'
    rw [List.foldl_cons]
    simpa using rest

/-- SW-K2 semantic half, entry heads: the sidecar after the batch's NEW entries holds exactly the
sealed state's head candidates. -/
theorem heads_extend {before state : State} (grows : before.entries.toList <+: state.entries.toList)
    {c : IndexChunks} (shape : Shape c)
    (members : ∀ x, x ∈ c.flatten ↔ x ∈ indexCandidates before .entryHeads) :
    Shape ((state.entries.drop before.entries.length).foldl
        (IndexChunks.applyEntry .entryHeads) c) ∧
      ∀ x, x ∈ ((state.entries.drop before.entries.length).foldl
        (IndexChunks.applyEntry .entryHeads) c).flatten ↔
        x ∈ indexCandidates state .entryHeads := by
  obtain ⟨tail, stateIs⟩ := grows
  have newIs : state.entries.drop before.entries.length = tail := by
    rw [FvapiProof.Store.Hist.drop_eq, FvapiProof.Store.Hist.length_eq, ← stateIs, List.drop_left]
  rw [newIs]
  have folded := heads_fold tail before.entries.toList shape
    (fun x => (members x).trans (mem_candidates_heads before x))
  refine ⟨folded.1, fun x => (folded.2 x).trans ?_⟩
  rw [mem_candidates_heads state x, ← stateIs]

#print axioms heads_extend

end Heads

section Rows

/-- The newest revision of row `(caller, id)` in `rs`. -/
def latestL (rs : List Row) (caller id : String) : Option Row :=
  rs.reverse.find? fun r => r.caller == caller && r.id == id

/-- `r` is its row's newest revision in `rs`. -/
def IsLatest (rs : List Row) (r : Row) : Prop := latestL rs r.caller r.id = some r

theorem latestL_append_hit (rs : List Row) (r : Row) {caller id : String} (c : r.caller = caller)
    (i : r.id = id) : latestL (rs ++ [r]) caller id = some r := by
  subst c
  subst i
  simp [latestL]

theorem latestL_append_miss (rs : List Row) (r : Row) {caller id : String}
    (other : ¬ (r.caller = caller ∧ r.id = id)) :
    latestL (rs ++ [r]) caller id = latestL rs caller id := by
  have hb : (r.caller == caller && r.id == id) = false := by
    cases hb : (r.caller == caller && r.id == id)
    · rfl
    · exact absurd (by simpa using hb) other
  simp [latestL, hb]

theorem latestL_spec {rs : List Row} {caller id : String} {last : Row}
    (found : latestL rs caller id = some last) :
    last ∈ rs ∧ last.caller = caller ∧ last.id = id := by
  have member := List.mem_reverse.mp (List.mem_of_find?_eq_some found)
  have props := List.find?_some found
  simp only [Bool.and_eq_true, beq_iff_eq] at props
  exact ⟨member, props⟩

theorem isLatest_mem {rs : List Row} {r : Row} (latest : IsLatest rs r) : r ∈ rs :=
  (latestL_spec latest).1

theorem isLatest_append {rs : List Row} {r a : Row} :
    IsLatest (rs ++ [r]) a ↔ a = r ∨ (IsLatest rs a ∧ ¬ (r.caller = a.caller ∧ r.id = a.id)) := by
  unfold IsLatest
  by_cases h : r.caller = a.caller ∧ r.id = a.id
  · rw [latestL_append_hit rs r h.1 h.2]
    constructor
    · intro e
      exact Or.inl (Option.some.inj e).symm
    · rintro (e | ⟨-, bad⟩)
      · rw [e]
      · exact absurd h bad
  · rw [latestL_append_miss rs r h]
    constructor
    · intro e
      exact Or.inr ⟨e, h⟩
    · rintro (e | ⟨e, -⟩)
      · exact absurd ⟨by rw [e], by rw [e]⟩ h
      · exact e

/-- The rows index set: each present row at its newest revision. -/
def RowSet (rs : List Row) (x : IndexItem) : Prop :=
  ∃ r, IsLatest rs r ∧ x = .row r.caller r.id r.revision

theorem mem_candidates_rows (s : State) (x : IndexItem) :
    x ∈ indexCandidates s .rows ↔ RowSet s.revisions.toList x := by
  simp only [indexCandidates, FvapiProof.Store.TierB.currentRows_listMeaning,
    FvapiProof.Store.TierB.latestRow_listMeaning, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨r, ⟨member, current⟩, rfl⟩
    cases found : s.revisions.toList.reverse.find?
        (fun y => y.caller == r.caller && y.id == r.id) with
    | none =>
      rw [found] at current
      simp at current
    | some last =>
      rw [found] at current
      have revIs : last.revision = r.revision := by simpa using current
      obtain ⟨-, callerIs, idIs⟩ := latestL_spec (rs := s.revisions.toList) found
      refine ⟨last, ?_, ?_⟩
      · show latestL _ last.caller last.id = some last
        rw [callerIs, idIs]
        exact found
      · rw [callerIs, idIs, revIs]
  · rintro ⟨r, latest, rfl⟩
    refine ⟨r, ⟨isLatest_mem latest, ?_⟩, rfl⟩
    have found : s.revisions.toList.reverse.find?
        (fun y => y.caller == r.caller && y.id == r.id) = some r := latest
    rw [found]
    simp

theorem rows_step {rs : List Row} {r : Row} {c : IndexChunks} (shape : Shape c)
    (members : ∀ x, x ∈ c.flatten ↔ RowSet rs x) :
    Shape (c.applyRow .rows r) ∧ ∀ x, x ∈ (c.applyRow .rows r).flatten ↔ RowSet (rs ++ [r]) x := by
  obtain ⟨shape', flat'⟩ := apply_step shape (.set (.row r.caller r.id r.revision))
  refine ⟨shape', fun x => ?_⟩
  show x ∈ (c.apply (.set (.row r.caller r.id r.revision))).flatten ↔ _
  rw [flat', mem_editList_set _ x shape.ascending, members x]
  constructor
  · rintro (⟨⟨a, latest, rfl⟩, keyNe⟩ | rfl)
    · have other : ¬ (r.caller = a.caller ∧ r.id = a.id) := by
        rintro ⟨c₁, i₁⟩
        apply keyNe
        simp [indexKey, c₁, i₁]
      exact ⟨a, isLatest_append.mpr (Or.inr ⟨latest, other⟩), rfl⟩
    · exact ⟨r, isLatest_append.mpr (Or.inl rfl), rfl⟩
  · rintro ⟨a, latest, rfl⟩
    rcases isLatest_append.mp latest with same | ⟨old, other⟩
    · right
      rw [same]
    · left
      refine ⟨⟨a, old, rfl⟩, fun keySame => other ?_⟩
      simp [indexKey] at keySame
      exact ⟨keySame.1.symm, keySame.2.symm⟩

theorem rows_fold : ∀ (new old : List Row) {c : IndexChunks}, Shape c →
    (∀ x, x ∈ c.flatten ↔ RowSet old x) →
    Shape (new.foldl (IndexChunks.applyRow .rows) c) ∧
      ∀ x, x ∈ (new.foldl (IndexChunks.applyRow .rows) c).flatten ↔ RowSet (old ++ new) x
  | [], old, _, shape, members => ⟨shape, by simpa using members⟩
  | r :: rs, old, c, shape, members => by
    obtain ⟨shape', members'⟩ := rows_step shape members (r := r)
    have rest := rows_fold rs (old ++ [r]) shape' members'
    rw [List.foldl_cons]
    simpa using rest

/-- SW-K2 semantic half, rows: the sidecar after the batch's NEW revisions holds exactly the
sealed state's row candidates (each row at its newest revision). -/
theorem rows_extend {before state : State}
    (grows : before.revisions.toList <+: state.revisions.toList) {c : IndexChunks}
    (shape : Shape c) (members : ∀ x, x ∈ c.flatten ↔ x ∈ indexCandidates before .rows) :
    Shape ((state.revisions.drop before.revisions.length).foldl (IndexChunks.applyRow .rows) c) ∧
      ∀ x, x ∈ ((state.revisions.drop before.revisions.length).foldl
        (IndexChunks.applyRow .rows) c).flatten ↔ x ∈ indexCandidates state .rows := by
  obtain ⟨tail, stateIs⟩ := grows
  have newIs : state.revisions.drop before.revisions.length = tail := by
    rw [FvapiProof.Store.Hist.drop_eq, FvapiProof.Store.Hist.length_eq, ← stateIs, List.drop_left]
  rw [newIs]
  have folded := rows_fold tail before.revisions.toList shape
    (fun x => (members x).trans (mem_candidates_rows before x))
  refine ⟨folded.1, fun x => (folded.2 x).trans ?_⟩
  rw [mem_candidates_rows state x, ← stateIs]

#print axioms rows_extend

end Rows

section OpenMiss

abbrev Opened (r : Row) : Prop :=
  r.origin.kind = .miss ∧ (r.state = .queued ∨ r.state = .beingProved)

abbrev MissItem (r : Row) : IndexItem := .openMiss r.caller r.origin.keys r.id r.revision

/-- The open-miss index set: each row whose newest revision is an open miss. -/
def MissSet (rs : List Row) (x : IndexItem) : Prop := ∃ r, IsLatest rs r ∧ Opened r ∧ x = MissItem r

/-- At most one open miss row per caller + keys (E-A39 / `OpenMissUnique` on a list). -/
def OpenUnique (rs : List Row) : Prop :=
  ∀ a b, IsLatest rs a → IsLatest rs b → Opened a → Opened b → a.caller = b.caller →
    a.origin.keys = b.origin.keys → a.id = b.id

theorem optionAtom_inj {a b : Option String} (same : optionAtom a = optionAtom b) : a = b := by
  cases a <;> cases b <;> simp_all [optionAtom]

theorem keys_eq {k l : Keys} (s : k.spec = l.spec) (a : k.artifact = l.artifact)
    (t : k.statement = l.statement) : k = l := by
  cases k
  cases l
  simp_all

theorem missKey_eq {a b : Row} (same : indexKey (MissItem a) = indexKey (MissItem b)) :
    a.caller = b.caller ∧ a.origin.keys = b.origin.keys := by
  simp only [indexKey, List.cons.injEq, KeyAtom.text.injEq] at same
  obtain ⟨c, s, t, u, -⟩ := same
  exact ⟨c, keys_eq (optionAtom_inj s) (optionAtom_inj t) (optionAtom_inj u)⟩

theorem missKey_of {a b : Row} (c : a.caller = b.caller) (k : a.origin.keys = b.origin.keys) :
    indexKey (MissItem a) = indexKey (MissItem b) := by
  simp only [indexKey, c, k]

theorem mem_candidates_miss (s : State)
    (versions : ∀ a ∈ s.revisions.toList, ∀ b ∈ s.revisions.toList, a.caller = b.caller →
      a.id = b.id → a.revision = b.revision → a = b) (x : IndexItem) :
    x ∈ indexCandidates s .openMiss ↔ MissSet s.revisions.toList x := by
  simp only [indexCandidates, FvapiProof.Store.TierB.currentRows_listMeaning,
    FvapiProof.Store.TierB.latestRow_listMeaning, List.mem_filterMap, List.mem_filter]
  constructor
  · rintro ⟨r, ⟨member, current⟩, chosen⟩
    split at chosen
    · rename_i opened
      cases found : s.revisions.toList.reverse.find?
          (fun y => y.caller == r.caller && y.id == r.id) with
      | none =>
        rw [found] at current
        simp at current
      | some last =>
        rw [found] at current
        have revIs : last.revision = r.revision := by simpa using current
        obtain ⟨lastIn, callerIs, idIs⟩ := latestL_spec (rs := s.revisions.toList) found
        have same := versions last lastIn r member callerIs idIs revIs
        subst same
        refine ⟨last, ?_, opened, (Option.some.inj chosen).symm⟩
        show latestL _ last.caller last.id = some last
        exact found
    · cases chosen
  · rintro ⟨r, latest, opened, rfl⟩
    refine ⟨r, ⟨isLatest_mem latest, ?_⟩, ?_⟩
    · have found : s.revisions.toList.reverse.find?
          (fun y => y.caller == r.caller && y.id == r.id) = some r := latest
      rw [found]
      simp
    · split
      · rfl
      · rename_i bad
        exact absurd opened bad

theorem missSet_append {rs : List Row} {r : Row} {x : IndexItem} :
    MissSet (rs ++ [r]) x ↔ (Opened r ∧ x = MissItem r) ∨
      ∃ a, IsLatest rs a ∧ ¬ (r.caller = a.caller ∧ r.id = a.id) ∧ Opened a ∧ x = MissItem a := by
  constructor
  · rintro ⟨a, latest, opened, rfl⟩
    rcases isLatest_append.mp latest with same | ⟨old, other⟩
    · rw [same] at opened ⊢
      exact Or.inl ⟨opened, rfl⟩
    · exact Or.inr ⟨a, old, other, opened, rfl⟩
  · rintro (⟨opened, rfl⟩ | ⟨a, old, other, opened, rfl⟩)
    · exact ⟨r, isLatest_append.mpr (Or.inl rfl), opened, rfl⟩
    · exact ⟨a, isLatest_append.mpr (Or.inr ⟨old, other⟩), opened, rfl⟩

/-- One NEW revision on the open-miss sidecar: an open miss sets its row's item, a closing
revision erases it while the item still names its row, anything else leaves the sidecar alone. -/
theorem miss_step {rs : List Row} {r : Row} {c : IndexChunks} (shape : Shape c)
    (members : ∀ x, x ∈ c.flatten ↔ MissSet rs x)
    (origin : ∀ a ∈ rs, a.caller = r.caller → a.id = r.id → a.origin = r.origin)
    (uniqueOld : OpenUnique rs) (uniqueNew : OpenUnique (rs ++ [r])) :
    Shape (c.applyRow .openMiss r) ∧
      ∀ x, x ∈ (c.applyRow .openMiss r).flatten ↔ MissSet (rs ++ [r]) x := by
  have sameKey : ∀ a, IsLatest rs a → r.caller = a.caller → r.id = a.id →
      indexKey (MissItem a) = indexKey (MissItem r) := by
    intro a latest c₁ i₁
    have o := origin a (isLatest_mem latest) c₁.symm i₁.symm
    exact missKey_of c₁.symm (by rw [o])
  unfold IndexChunks.applyRow
  simp only
  split
  · rename_i miss
    split
    · rename_i opened
      have openedR : Opened r := ⟨miss, opened⟩
      show Shape (c.apply (.set (MissItem r))) ∧
        ∀ x, x ∈ (c.apply (.set (MissItem r))).flatten ↔ MissSet (rs ++ [r]) x
      obtain ⟨shape', flat'⟩ := apply_step shape (.set (MissItem r))
      refine ⟨shape', fun x => ?_⟩
      rw [flat', mem_editList_set _ x shape.ascending, members x, missSet_append]
      constructor
      · rintro (⟨⟨a, latest, openA, rfl⟩, keyNe⟩ | rfl)
        · exact Or.inr ⟨a, latest, fun h => keyNe (sameKey a latest h.1 h.2), openA, rfl⟩
        · exact Or.inl ⟨openedR, rfl⟩
      · rintro (⟨-, rfl⟩ | ⟨a, latest, other, openA, rfl⟩)
        · exact Or.inr rfl
        · refine Or.inl ⟨⟨a, latest, openA, rfl⟩, fun keySame => other ?_⟩
          obtain ⟨c₁, k₁⟩ := missKey_eq keySame
          have i₁ := uniqueNew a r (isLatest_append.mpr (Or.inr ⟨latest, other⟩))
            (isLatest_append.mpr (Or.inl rfl)) openA openedR c₁ k₁
          exact ⟨c₁.symm, i₁.symm⟩
    · rename_i closed
      have notOpened : ¬ Opened r := fun o => closed o.2
      rw [find?_eq (layout_of_shape shape)]
      by_cases had : ∃ prev, IsLatest rs prev ∧ Opened prev ∧ r.caller = prev.caller ∧
          r.id = prev.id
      · obtain ⟨prev, latest, openP, c₁, i₁⟩ := had
        have keyP := sameKey prev latest c₁ i₁
        have hit : findItem (indexKey (MissItem r)) c.flatten = some (MissItem prev) :=
          (findItem_some shape.ascending).mpr ⟨(members _).mpr ⟨prev, latest, openP, rfl⟩, keyP⟩
        rw [hit]
        simp only
        split
        · show Shape (c.apply (.erase (indexKey (MissItem r)))) ∧
            ∀ x, x ∈ (c.apply (.erase (indexKey (MissItem r)))).flatten ↔ MissSet (rs ++ [r]) x
          obtain ⟨shape', flat'⟩ := apply_step shape (.erase (indexKey (MissItem r)))
          refine ⟨shape', fun x => ?_⟩
          rw [flat', mem_editList_erase _ x shape.ascending, members x, missSet_append]
          constructor
          · rintro ⟨⟨a, latestA, openA, rfl⟩, keyNe⟩
            exact Or.inr ⟨a, latestA, fun h => keyNe (sameKey a latestA h.1 h.2), openA, rfl⟩
          · rintro (⟨bad, -⟩ | ⟨a, latestA, other, openA, rfl⟩)
            · exact absurd bad notOpened
            · refine ⟨⟨a, latestA, openA, rfl⟩, fun keySame => other ?_⟩
              obtain ⟨c₂, k₂⟩ := missKey_eq keySame
              have ka : a.origin.keys = prev.origin.keys := by
                rw [k₂, origin prev (isLatest_mem latest) c₁.symm i₁.symm]
              have i₂ := uniqueOld a prev latestA latest openA openP (c₂.trans c₁) ka
              exact ⟨c₂.symm, i₁.trans i₂.symm⟩
        · rename_i differs
          exact absurd i₁.symm differs
      · have keep : ∀ x, MissSet rs x ↔ MissSet (rs ++ [r]) x := by
          intro x
          rw [missSet_append]
          constructor
          · rintro ⟨a, latest, openA, rfl⟩
            exact Or.inr ⟨a, latest, fun h => had ⟨a, latest, openA, h.1, h.2⟩, openA, rfl⟩
          · rintro (⟨bad, -⟩ | ⟨a, latest, -, openA, rfl⟩)
            · exact absurd bad notOpened
            · exact ⟨a, latest, openA, rfl⟩
        cases found : findItem (indexKey (MissItem r)) c.flatten with
        | none =>
          simp only
          exact ⟨shape, fun x => (members x).trans (keep x)⟩
        | some y =>
          obtain ⟨member, keyY⟩ := (findItem_some shape.ascending).mp found
          obtain ⟨a, latest, openA, rfl⟩ := (members y).mp member
          simp only
          split
          · rename_i same
            obtain ⟨c₂, -⟩ := missKey_eq keyY
            exact absurd ⟨a, latest, openA, c₂.symm, same.symm⟩ had
          · exact ⟨shape, fun x => (members x).trans (keep x)⟩
  · rename_i notMiss
    refine ⟨shape, fun x => (members x).trans ?_⟩
    rw [missSet_append]
    constructor
    · rintro ⟨a, latest, openA, rfl⟩
      have other : ¬ (r.caller = a.caller ∧ r.id = a.id) := by
        rintro ⟨c₂, i₂⟩
        apply notMiss
        rw [← origin a (isLatest_mem latest) c₂.symm i₂.symm]
        exact openA.1
      exact Or.inr ⟨a, latest, other, openA, rfl⟩
    · rintro (⟨bad, -⟩ | ⟨a, latest, -, openA, rfl⟩)
      · exact absurd bad.1 notMiss
      · exact ⟨a, latest, openA, rfl⟩

theorem miss_fold : ∀ (new old : List Row) {c : IndexChunks}, Shape c →
    (∀ x, x ∈ c.flatten ↔ MissSet old x) →
    (∀ a ∈ old ++ new, ∀ b ∈ old ++ new, a.caller = b.caller → a.id = b.id →
      a.origin = b.origin) →
    (∀ n, n ≤ (old ++ new).length → OpenUnique ((old ++ new).take n)) →
    Shape (new.foldl (IndexChunks.applyRow .openMiss) c) ∧
      ∀ x, x ∈ (new.foldl (IndexChunks.applyRow .openMiss) c).flatten ↔ MissSet (old ++ new) x
  | [], old, _, shape, members, _, _ => ⟨shape, by simpa using members⟩
  | r :: rs, old, c, shape, members, origins, unique => by
    have full : old ++ r :: rs = (old ++ [r]) ++ rs := by simp
    have uniqueOld : OpenUnique old := by
      have part := unique old.length (by simp)
      rwa [List.take_left] at part
    have uniqueNew : OpenUnique (old ++ [r]) := by
      have part := unique (old.length + 1) (by simp)
      rwa [full, List.take_left' (by simp)] at part
    have origin : ∀ a ∈ old, a.caller = r.caller → a.id = r.id → a.origin = r.origin :=
      fun a member c i => origins a (List.mem_append_left _ member) r
        (List.mem_append_right _ (List.mem_cons_self ..)) c i
    obtain ⟨shape', members'⟩ := miss_step shape members origin uniqueOld uniqueNew
    have rest := miss_fold rs (old ++ [r]) shape' members' (by rw [← full]; exact origins)
      (by rw [← full]; exact unique)
    rw [List.foldl_cons]
    simpa using rest

/-- SW-K2 semantic half, open misses: the sidecar after the batch's NEW revisions holds exactly
the sealed state's open-miss candidates, given per-row version uniqueness, one origin per row and
open-miss uniqueness at every revision prefix (each from `State.Valid`). -/
theorem miss_extend {before state : State}
    (grows : before.revisions.toList <+: state.revisions.toList)
    (versions : ∀ a ∈ state.revisions.toList, ∀ b ∈ state.revisions.toList, a.caller = b.caller →
      a.id = b.id → a.revision = b.revision → a = b)
    (origins : ∀ a ∈ state.revisions.toList, ∀ b ∈ state.revisions.toList,
      a.caller = b.caller → a.id = b.id → a.origin = b.origin)
    (unique : ∀ n, n ≤ state.revisions.toList.length → OpenUnique (state.revisions.toList.take n))
    {c : IndexChunks} (shape : Shape c)
    (members : ∀ x, x ∈ c.flatten ↔ x ∈ indexCandidates before .openMiss) :
    Shape ((state.revisions.drop before.revisions.length).foldl
        (IndexChunks.applyRow .openMiss) c) ∧
      ∀ x, x ∈ ((state.revisions.drop before.revisions.length).foldl
        (IndexChunks.applyRow .openMiss) c).flatten ↔ x ∈ indexCandidates state .openMiss := by
  obtain ⟨tail, stateIs⟩ := grows
  have newIs : state.revisions.drop before.revisions.length = tail := by
    rw [FvapiProof.Store.Hist.drop_eq, FvapiProof.Store.Hist.length_eq, ← stateIs, List.drop_left]
  rw [newIs]
  have inState : ∀ a ∈ before.revisions.toList, a ∈ state.revisions.toList := fun a member => by
    rw [← stateIs]
    exact List.mem_append_left _ member
  have folded := miss_fold tail before.revisions.toList shape
    (fun x => (members x).trans (mem_candidates_miss before
      (fun a ma b mb => versions a (inState a ma) b (inState b mb)) x))
    (by rw [stateIs]; exact origins) (by rw [stateIs]; exact unique)
  refine ⟨folded.1, fun x => (folded.2 x).trans ?_⟩
  rw [mem_candidates_miss state versions x, ← stateIs]

#print axioms miss_extend

end OpenMiss

section Idempotency

/-- The idempotency item one origin binds (a request with a key). -/
def originItem (o : Origin) : Option IndexItem :=
  if o.kind = .request then o.idempotency.map fun key => .idempotency o.caller key o.id else none

def originNew (o : Origin) : List IndexItem := (originItem o).toList

theorem mem_originNew {o : Origin} {x : IndexItem} :
    x ∈ originNew o ↔
      o.kind = .request ∧ ∃ key, o.idempotency = some key ∧ x = .idempotency o.caller key o.id := by
  unfold originNew originItem
  cases hk : o.kind <;> cases hi : o.idempotency <;> simp

theorem applyOrigin_eq (c : IndexChunks) (o : Origin) :
    c.applyOrigin .idempotency o = (originNew o).foldl (fun c x => c.apply (.insert x)) c := by
  unfold IndexChunks.applyOrigin originNew originItem
  cases hk : o.kind <;> cases hi : o.idempotency <;> simp

theorem mem_candidates_idem (s : State) (x : IndexItem) :
    x ∈ indexCandidates s .idempotency ↔ ∃ o ∈ s.origins.toList, x ∈ originNew o := by
  simp only [indexCandidates, FvapiProof.Store.Hist.filterMap_eq, List.mem_filterMap, originNew,
    originItem, Option.mem_toList]

theorem idem_inj {R : List Origin}
    (unique : ∀ a ∈ R, ∀ b ∈ R, ∀ key, a.caller = b.caller → a.kind = .request →
      b.kind = .request → a.idempotency = some key → b.idempotency = some key → a = b) :
    ∀ x y, (∃ o ∈ R, x ∈ originNew o) → (∃ o ∈ R, y ∈ originNew o) →
      indexKey x = indexKey y → x = y := by
  rintro x y ⟨a, ma, xa⟩ ⟨b, mb, yb⟩ same
  obtain ⟨ra, ka, ia, rfl⟩ := mem_originNew.mp xa
  obtain ⟨rb, kb, ib, rfl⟩ := mem_originNew.mp yb
  simp [indexKey] at same
  obtain ⟨c, k⟩ := same
  subst k
  have equal := unique a ma b mb ka c ra rb ia ib
  subst equal
  rfl

theorem idem_fold {R : List Origin}
    (inj : ∀ x y, (∃ o ∈ R, x ∈ originNew o) → (∃ o ∈ R, y ∈ originNew o) →
      indexKey x = indexKey y → x = y) :
    ∀ (new old : List Origin) {c : IndexChunks}, (∀ o ∈ old ++ new, o ∈ R) → Shape c →
      (∀ x, x ∈ c.flatten ↔ ∃ o ∈ old, x ∈ originNew o) →
      Shape (new.foldl (IndexChunks.applyOrigin .idempotency) c) ∧
      ∀ x, x ∈ (new.foldl (IndexChunks.applyOrigin .idempotency) c).flatten ↔
        ∃ o ∈ old ++ new, x ∈ originNew o
  | [], old, _, _, shape, members => ⟨shape, by simpa using members⟩
  | o :: os, old, c, within, shape, members => by
    have own : ∀ z ∈ c.flatten, ∃ o' ∈ R, z ∈ originNew o' := by
      intro z member
      obtain ⟨o', m, inside⟩ := (members z).mp member
      exact ⟨o', within o' (List.mem_append_left _ m), inside⟩
    have newOwn : ∀ x ∈ originNew o, ∃ o' ∈ R, x ∈ originNew o' :=
      fun x inside => ⟨o, within o (List.mem_append_right _ (List.mem_cons_self ..)), inside⟩
    obtain ⟨shape', -, members'⟩ := insert_fold inj (originNew o) shape own newOwn
    have step : ∀ x, x ∈ ((originNew o).foldl (fun c x => c.apply (.insert x)) c).flatten ↔
        ∃ o' ∈ old ++ [o], x ∈ originNew o' := by
      intro x
      rw [members' x, members x]
      constructor
      · rintro (⟨o', member, inside⟩ | inside)
        · exact ⟨o', List.mem_append_left _ member, inside⟩
        · exact ⟨o, List.mem_append_right _ (List.mem_singleton_self _), inside⟩
      · rintro ⟨o', member, inside⟩
        rcases List.mem_append.mp member with old' | single
        · exact Or.inl ⟨o', old', inside⟩
        · rw [List.mem_singleton] at single
          rw [single] at inside
          exact Or.inr inside
    have rest := idem_fold inj os (old ++ [o]) (by
      intro o' member
      apply within
      simpa using member) shape' step
    rw [List.foldl_cons, applyOrigin_eq]
    simpa using rest

/-- SW-K2 semantic half, idempotency keys: the sidecar after the batch's NEW origins holds exactly
the sealed state's idempotency candidates, given one request origin per caller + key. -/
theorem idem_extend {before state : State} (grows : before.origins.toList <+: state.origins.toList)
    (unique : ∀ a ∈ state.origins.toList, ∀ b ∈ state.origins.toList, ∀ key,
      a.caller = b.caller → a.kind = .request → b.kind = .request → a.idempotency = some key →
        b.idempotency = some key → a = b)
    {c : IndexChunks} (shape : Shape c)
    (members : ∀ x, x ∈ c.flatten ↔ x ∈ indexCandidates before .idempotency) :
    Shape ((state.origins.drop before.origins.length).foldl
        (IndexChunks.applyOrigin .idempotency) c) ∧
      ∀ x, x ∈ ((state.origins.drop before.origins.length).foldl
        (IndexChunks.applyOrigin .idempotency) c).flatten ↔
        x ∈ indexCandidates state .idempotency := by
  obtain ⟨tail, stateIs⟩ := grows
  have newIs : state.origins.drop before.origins.length = tail := by
    rw [FvapiProof.Store.Hist.drop_eq, FvapiProof.Store.Hist.length_eq, ← stateIs, List.drop_left]
  rw [newIs]
  have folded := idem_fold (R := state.origins.toList) (idem_inj unique) tail
    before.origins.toList (by rw [stateIs]; exact fun o member => member) shape
    (fun x => (members x).trans (mem_candidates_idem before x))
  refine ⟨folded.1, fun x => (folded.2 x).trans ?_⟩
  rw [mem_candidates_idem state x, ← stateIs]

#print axioms idem_extend

end Idempotency

section Assembly

theorem foldl_fixed {α : Type} {f : IndexChunks → α → IndexChunks} (fixed : ∀ c a, f c a = c) :
    ∀ (l : List α) (c : IndexChunks), l.foldl f c = c
  | [], _ => rfl
  | a :: as, c => by
    rw [List.foldl_cons, fixed]
    exact foldl_fixed fixed as c

/-- One kind's sidecar after the batch from `before` to `state` (`IndexSidecar.extend`'s
per-kind step). -/
abbrev Extended (kind : IndexKind) (before state : State) (c : IndexChunks) : IndexChunks :=
  c.extend kind (state.entries.drop before.entries.length)
    (state.revisions.drop before.revisions.length) (state.origins.drop before.origins.length)

/-- The sealed state extends the previous one (chronological histories). -/
structure Grows (before state : State) : Prop where
  entries : before.entries.toList <+: state.entries.toList
  revisions : before.revisions.toList <+: state.revisions.toList
  origins : before.origins.toList <+: state.origins.toList

/-- The row + origin facts of the sealed state the keyed kinds rely on (from `State.Valid`). -/
structure RowFacts (state : State) : Prop where
  versions : ∀ a ∈ state.revisions.toList, ∀ b ∈ state.revisions.toList, a.caller = b.caller →
    a.id = b.id → a.revision = b.revision → a = b
  origins : ∀ a ∈ state.revisions.toList, ∀ b ∈ state.revisions.toList, a.caller = b.caller →
    a.id = b.id → a.origin = b.origin
  unique : ∀ n, n ≤ state.revisions.toList.length → OpenUnique (state.revisions.toList.take n)
  requests : ∀ a ∈ state.origins.toList, ∀ b ∈ state.origins.toList, ∀ key,
    a.caller = b.caller → a.kind = .request → b.kind = .request → a.idempotency = some key →
      b.idempotency = some key → a = b

/-- SW-K2 semantic half, every kind: the sidecar after the batch keeps its shape and holds exactly
the sealed state's candidates. -/
theorem kind_extend (kind : IndexKind) {before state : State} (grows : Grows before state)
    (facts : RowFacts state) {c : IndexChunks} (shape : Shape c)
    (members : ∀ x, x ∈ c.flatten ↔ x ∈ indexCandidates before kind) :
    Shape (Extended kind before state c) ∧
      ∀ x, x ∈ (Extended kind before state c).flatten ↔ x ∈ indexCandidates state kind := by
  unfold Extended IndexChunks.extend
  cases kind with
  | entries =>
    rw [foldl_fixed (f := IndexChunks.applyRow .entries) (fun _ _ => rfl),
      foldl_fixed (f := IndexChunks.applyOrigin .entries) (fun _ _ => rfl)]
    exact insertKind_extend (Or.inl rfl) grows.entries shape members
  | spec =>
    rw [foldl_fixed (f := IndexChunks.applyRow .spec) (fun _ _ => rfl),
      foldl_fixed (f := IndexChunks.applyOrigin .spec) (fun _ _ => rfl)]
    exact insertKind_extend (Or.inr (Or.inl rfl)) grows.entries shape members
  | digest =>
    rw [foldl_fixed (f := IndexChunks.applyRow .digest) (fun _ _ => rfl),
      foldl_fixed (f := IndexChunks.applyOrigin .digest) (fun _ _ => rfl)]
    exact insertKind_extend (Or.inr (Or.inr (Or.inl rfl))) grows.entries shape members
  | subject =>
    rw [foldl_fixed (f := IndexChunks.applyRow .subject) (fun _ _ => rfl),
      foldl_fixed (f := IndexChunks.applyOrigin .subject) (fun _ _ => rfl)]
    exact insertKind_extend (Or.inr (Or.inr (Or.inr rfl))) grows.entries shape members
  | entryHeads =>
    rw [foldl_fixed (f := IndexChunks.applyRow .entryHeads) (fun _ _ => rfl),
      foldl_fixed (f := IndexChunks.applyOrigin .entryHeads) (fun _ _ => rfl)]
    exact heads_extend grows.entries shape members
  | rows =>
    rw [foldl_fixed (f := IndexChunks.applyEntry .rows) (fun _ _ => rfl),
      foldl_fixed (f := IndexChunks.applyOrigin .rows) (fun _ _ => rfl)]
    exact rows_extend grows.revisions shape members
  | openMiss =>
    rw [foldl_fixed (f := IndexChunks.applyEntry .openMiss) (fun _ _ => rfl),
      foldl_fixed (f := IndexChunks.applyOrigin .openMiss) (fun _ _ => rfl)]
    exact miss_extend grows.revisions facts.versions facts.origins facts.unique shape members
  | idempotency =>
    rw [foldl_fixed (f := IndexChunks.applyEntry .idempotency) (fun _ _ => rfl),
      foldl_fixed (f := IndexChunks.applyRow .idempotency) (fun _ _ => rfl)]
    exact idem_extend grows.origins facts.requests shape members

end Assembly

section Frozen

def atomNum : KeyAtom → Bool
  | .number _ => true
  | _ => false

theorem atomCompare_lt : ∀ {a b : KeyAtom}, atomNum a = atomNum b → AtomLess a b →
    atomCompare a b = .lt
  | .absent, .text _, _, _ => rfl
  | .text s, .text t, _, less => by
    show compareOfLessAndEq s t = .lt
    exact compareOfLessAndEq_eq_lt.mpr less
  | .number m, .number n, _, less => Nat.compare_eq_lt.mpr less
  | .absent, .absent, _, less => False.elim less
  | .absent, .number _, sort, _ => by simp [atomNum] at sort
  | .text _, .absent, _, less => False.elim less
  | .text _, .number _, sort, _ => by simp [atomNum] at sort
  | .number _, .absent, sort, _ => by simp [atomNum] at sort
  | .number _, .text _, sort, _ => by simp [atomNum] at sort

/-- On keys of one atom sort per position (one index's keys), P22's `KeyLess` = `keyCompare`'s
strict order. -/
theorem keyCompare_lt : ∀ {a b : List KeyAtom}, a.map atomNum = b.map atomNum → KeyLess a b →
    keyCompare a b = .lt
  | [], [], _, less => False.elim less
  | [], _ :: _, sort, _ => by simp at sort
  | _ :: _, [], sort, _ => by simp at sort
  | x :: xs, y :: ys, sort, less => by
    simp only [List.map_cons, List.cons.injEq] at sort
    rcases less with atom | ⟨same, rest⟩
    · show List.compareLex atomCompare (x :: xs) (y :: ys) = .lt
      rw [List.compareLex_cons_cons, atomCompare_lt sort.1 atom]
      rfl
    · subst same
      show List.compareLex atomCompare (x :: xs) (x :: ys) = .lt
      rw [List.compareLex_cons_cons, ReflCmp.compare_self (cmp := atomCompare)]
      exact keyCompare_lt sort.2 rest

theorem atomLess_of_lt : ∀ {a b : KeyAtom}, atomNum a = atomNum b → atomCompare a b = .lt →
    AtomLess a b
  | .absent, .text _, _, _ => trivial
  | .text s, .text t, _, less => by
    have unfolded : compareOfLessAndEq s t = .lt := less
    exact compareOfLessAndEq_eq_lt.mp unfolded
  | .number _, .number _, _, less => Nat.compare_eq_lt.mp less
  | .absent, .absent, _, less => by cases less
  | .absent, .number _, sort, _ => by simp [atomNum] at sort
  | .text _, .absent, _, less => by cases less
  | .text _, .number _, sort, _ => by simp [atomNum] at sort
  | .number _, .absent, sort, _ => by simp [atomNum] at sort
  | .number _, .text _, sort, _ => by simp [atomNum] at sort

theorem keyLess_of_lt : ∀ {a b : List KeyAtom}, a.map atomNum = b.map atomNum →
    keyCompare a b = .lt → KeyLess a b
  | [], [], _, less => by cases less
  | [], _ :: _, sort, _ => by simp at sort
  | _ :: _, [], sort, _ => by simp at sort
  | x :: xs, y :: ys, sort, less => by
    simp only [List.map_cons, List.cons.injEq] at sort
    have unfolded : List.compareLex atomCompare (x :: xs) (y :: ys) = .lt := less
    rw [List.compareLex_cons_cons] at unfolded
    cases h : atomCompare x y with
    | lt => exact Or.inl (atomLess_of_lt sort.1 h)
    | eq =>
      rw [h] at unfolded
      exact Or.inr ⟨LawfulEqCmp.eq_of_compare h, keyLess_of_lt sort.2 unfolded⟩
    | gt =>
      rw [h] at unfolded
      cases unfolded

/-- On keys of one atom sort per position (one index's keys), `keyCompare`'s strict order = P22's
`KeyLess` (equality = structural equality: `LawfulEqCmp keyCompare`). -/
theorem keyCompare_lt_iff {a b : List KeyAtom} (sort : a.map atomNum = b.map atomNum) :
    keyCompare a b = .lt ↔ KeyLess a b :=
  ⟨keyLess_of_lt sort, keyCompare_lt sort⟩

#print axioms keyCompare_lt_iff

def itemKind : IndexItem → IndexKind
  | .entry _ => .entries
  | .entryHead _ => .entryHeads
  | .spec _ _ => .spec
  | .digest _ _ => .digest
  | .subject _ _ => .subject
  | .row _ _ _ => .rows
  | .openMiss _ _ _ _ => .openMiss
  | .idempotency _ _ _ => .idempotency

@[simp] theorem atomNum_optionAtom (o : Option String) : atomNum (optionAtom o) = false := by
  cases o <;> rfl

@[simp] theorem atomNum_text (s : String) : atomNum (.text s) = false := rfl

@[simp] theorem atomNum_number (n : Nat) : atomNum (.number n) = true := rfl

theorem sort_of_kind {x y : IndexItem} (same : itemKind x = itemKind y) :
    (indexKey x).map atomNum = (indexKey y).map atomNum := by
  cases x <;> cases y <;> simp_all [itemKind, indexKey, entryKey]

theorem candidates_kind (s : State) (kind : IndexKind) (x : IndexItem)
    (member : x ∈ indexCandidates s kind) : itemKind x = kind := by
  cases kind with
  | entries =>
    obtain ⟨e, -, inside⟩ := (mem_candidates_insertKind (Or.inl rfl) s x).mp member
    obtain ⟨a, rfl⟩ := entryNew_shaped (Or.inl rfl) e x inside
    rfl
  | spec =>
    obtain ⟨e, -, inside⟩ := (mem_candidates_insertKind (Or.inr (Or.inl rfl)) s x).mp member
    obtain ⟨k, a, rfl⟩ := entryNew_shaped (Or.inr (Or.inl rfl)) e x inside
    rfl
  | digest =>
    obtain ⟨e, -, inside⟩ :=
      (mem_candidates_insertKind (Or.inr (Or.inr (Or.inl rfl))) s x).mp member
    obtain ⟨k, a, rfl⟩ := entryNew_shaped (Or.inr (Or.inr (Or.inl rfl))) e x inside
    rfl
  | subject =>
    obtain ⟨e, -, inside⟩ :=
      (mem_candidates_insertKind (Or.inr (Or.inr (Or.inr rfl))) s x).mp member
    obtain ⟨k, a, rfl⟩ := entryNew_shaped (Or.inr (Or.inr (Or.inr rfl))) e x inside
    rfl
  | entryHeads =>
    obtain ⟨id, rfl, -⟩ := (mem_candidates_heads s x).mp member
    rfl
  | rows =>
    obtain ⟨r, -, rfl⟩ := (mem_candidates_rows s x).mp member
    rfl
  | openMiss =>
    simp only [indexCandidates, List.mem_filterMap] at member
    obtain ⟨r, -, chosen⟩ := member
    split at chosen
    · cases chosen
      rfl
    · cases chosen
  | idempotency =>
    obtain ⟨o, -, inside⟩ := (mem_candidates_idem s x).mp member
    obtain ⟨-, key, -, rfl⟩ := mem_originNew.mp inside
    rfl

theorem mem_index (s : State) (kind : IndexKind) (x : IndexItem) :
    x ∈ index s kind ↔ x ∈ indexCandidates s kind := by
  simp only [index, List.mem_mergeSort, List.mem_eraseDups]

/-- The frozen `index` of a valid state ascends in `keyCompare` (P22 order on one kind's keys). -/
theorem index_ascending (s : State) (valid : (FvapiSpec.StoreModel.toState s).Valid)
    (kind : IndexKind) : ItemsAscending (index s kind) := by
  have exact := FvapiProof.Store.Model.indexExact s kind valid
  have sorted := List.pairwise_map.mp exact.2.1
  refine sorted.imp_of_mem ?_
  intro a b ma mb less
  have prodLess := (FvapiProof.Store.Model.indexKeyLessExact a b).mpr less
  exact keyCompare_lt (sort_of_kind ((candidates_kind s kind a ((mem_index s kind a).mp ma)).trans
    (candidates_kind s kind b ((mem_index s kind b).mp mb)).symm)) prodLess

/-- A strictly ascending list with exactly the candidates as members = the frozen `index`. -/
theorem eq_index {s : State} (valid : (FvapiSpec.StoreModel.toState s).Valid) {kind : IndexKind}
    {L : List IndexItem} (asc : ItemsAscending L)
    (members : ∀ x, x ∈ L ↔ x ∈ indexCandidates s kind) : L = index s kind :=
  ascending_unique asc (index_ascending s valid kind) fun x =>
    (members x).trans (mem_index s kind x).symm

/-- SW-K2 semantic half, one kind: a sidecar whose projection = the previous sealed state's frozen
`index` projects, after the batch, to the new sealed state's frozen `index`, keeping its shape. -/
theorem extend_index (kind : IndexKind) {before state : State} (grows : Grows before state)
    (facts : RowFacts state) (valid : (FvapiSpec.StoreModel.toState state).Valid)
    {c : IndexChunks} (shape : Shape c) (exact : c.flatten = index before kind) :
    Shape (Extended kind before state c) ∧
      (Extended kind before state c).flatten = index state kind := by
  have members : ∀ x, x ∈ c.flatten ↔ x ∈ indexCandidates before kind := fun x => by
    rw [exact, mem_index]
  obtain ⟨shape', members'⟩ := kind_extend kind grows facts shape members
  exact ⟨shape', eq_index valid shape'.ascending members'⟩

#print axioms extend_index

end Frozen

section Facts

theorem inj_of_nodup_map {α β : Type} {f : α → β} : ∀ {l : List α}, (l.map f).Nodup →
    ∀ {x y : α}, x ∈ l → y ∈ l → f x = f y → x = y
  | [], _, _, _, mx, _, _ => by simp at mx
  | _ :: _, nodup, _, _, mx, my, same => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at nodup
    obtain ⟨notIn, rest⟩ := nodup
    rcases List.mem_cons.mp mx with hx | mx' <;> rcases List.mem_cons.mp my with hy | my'
    · rw [hx, hy]
    · rw [hx] at same
      exact absurd ⟨_, my', same.symm⟩ notIn
    · rw [hy] at same
      exact absurd ⟨_, mx', same⟩ notIn
    · exact inj_of_nodup_map rest mx' my' same

/-- The spec's newest same-row revision over mapped rows = the mapped `latestL`. -/
theorem latestRow_map (rs : List Row) (caller id : String) :
    (rs.map FvapiSpec.StoreModel.toRow).reverse.find? (fun r => r.caller == caller && r.id == id) =
      (latestL rs caller id).map FvapiSpec.StoreModel.toRow := by
  rw [← List.map_reverse, List.find?_map]
  rfl

/-- `State.Valid` supplies the row + origin facts of the keyed kinds. -/
theorem rowFacts_of_valid {state : State} (valid : (FvapiSpec.StoreModel.toState state).Valid) :
    RowFacts state := by
  have revMem : ∀ r ∈ state.revisions.toList,
      FvapiSpec.StoreModel.toRow r ∈ (FvapiSpec.StoreModel.toState state).revisions :=
    fun r member => by
      simp only [FvapiSpec.StoreModel.toState, FvapiSpec.StoreModel.chron_eq]
      exact List.mem_map_of_mem member
  have originMem : ∀ o ∈ state.origins.toList,
      FvapiSpec.StoreModel.toOrigin o ∈ (FvapiSpec.StoreModel.toState state).origins :=
    fun o member => by
      simp only [FvapiSpec.StoreModel.toState, FvapiSpec.StoreModel.chron_eq]
      exact List.mem_map_of_mem member
  have toRow_inj : ∀ {a b : Row},
      FvapiSpec.StoreModel.toRow a = FvapiSpec.StoreModel.toRow b → a = b := by
    intro a b same
    have back := congrArg FvapiSpec.StoreModel.fromRow same
    simpa only [FvapiSpec.StoreModel.rowRoundTrip] using back
  have toOrigin_inj : ∀ {a b : Origin},
      FvapiSpec.StoreModel.toOrigin a = FvapiSpec.StoreModel.toOrigin b → a = b := by
    intro a b same
    have back := congrArg FvapiSpec.StoreModel.fromOrigin same
    simpa only [FvapiSpec.StoreModel.originRoundTrip] using back
  have parts := valid
  obtain ⟨_, _, _, _, _, originsNodup, _, _, _, _, _, requestUnique, _, rows, _⟩ := parts
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a ma b mb caller id revision
    exact toRow_inj (FvapiProof.Store.Model.rowVersionUnique _ valid _ _ (revMem a ma)
      (revMem b mb) caller id revision)
  · intro a ma b mb caller id
    have shapeA := (rows _ (revMem a ma)).1.1
    have shapeB := (rows _ (revMem b mb)).1.1
    have inA := (rows _ (revMem a ma)).2.1
    have inB := (rows _ (revMem b mb)).2.1
    have pair : ((FvapiSpec.StoreModel.toRow a).origin.caller,
        (FvapiSpec.StoreModel.toRow a).origin.id) =
        ((FvapiSpec.StoreModel.toRow b).origin.caller,
          (FvapiSpec.StoreModel.toRow b).origin.id) := by
      rw [← shapeA.1, ← shapeA.2.1, ← shapeB.1, ← shapeB.2.1]
      simp only [Prod.mk.injEq]
      exact ⟨caller, id⟩
    exact toOrigin_inj (inj_of_nodup_map originsNodup inA inB pair)
  · intro n bound a b la lb oa ob caller keys
    have history := FvapiProof.Store.Model.stateOpenMissHistory _ valid
    have lengthIs : (FvapiSpec.StoreModel.toState state).revisions.length =
        state.revisions.toList.length := by
      simp [FvapiSpec.StoreModel.toState]
    have spec := history n (by rw [lengthIs]; exact bound)
    have revsIs : (FvapiSpec.StoreModel.toState state).revisions.take n =
        (state.revisions.toList.take n).map FvapiSpec.StoreModel.toRow := by
      simp [FvapiSpec.StoreModel.toState, List.map_take]
    have current : ∀ r, IsLatest (state.revisions.toList.take n) r →
        FvapiSpec.StoreModel.toRow r ∈ FvapiSpec.Store.currentRows
          { FvapiSpec.StoreModel.toState state with
            revisions := (FvapiSpec.StoreModel.toState state).revisions.take n } := by
      intro r latest
      unfold FvapiSpec.Store.currentRows FvapiSpec.Store.latestRow
      simp only [revsIs]
      have found : latestL (state.revisions.toList.take n) (FvapiSpec.StoreModel.toRow r).caller
          (FvapiSpec.StoreModel.toRow r).id = some r := latest
      rw [List.mem_filter, latestRow_map, found]
      exact ⟨List.mem_map_of_mem (isLatest_mem latest), by simp⟩
    have opened : ∀ r, Opened r → (FvapiSpec.StoreModel.toRow r).origin.kind = .miss ∧
        (FvapiSpec.StoreModel.toRow r).Open := by
      rintro r ⟨miss, isOpen⟩
      refine ⟨congrArg FvapiSpec.StoreModel.toOriginKind miss, ?_⟩
      exact isOpen.imp
        (fun h => (congrArg FvapiSpec.StoreModel.toRowState h :
          FvapiSpec.StoreModel.toRowState r.state = FvapiSpec.StoreModel.toRowState .queued))
        (fun h => (congrArg FvapiSpec.StoreModel.toRowState h :
          FvapiSpec.StoreModel.toRowState r.state = FvapiSpec.StoreModel.toRowState .beingProved))
    obtain ⟨missA, openA⟩ := opened a oa
    obtain ⟨missB, openB⟩ := opened b ob
    exact spec _ _ (current a la) (current b lb) missA missB openA openB caller
      (congrArg FvapiSpec.StoreModel.toKeys keys)
  · intro a ma b mb key caller ra rb ia ib
    exact toOrigin_inj (requestUnique _ (originMem a ma) _ (originMem b mb) key caller
      (congrArg FvapiSpec.StoreModel.toOriginKind ra)
      (congrArg FvapiSpec.StoreModel.toOriginKind rb) ia ib)

#print axioms rowFacts_of_valid

theorem sidecar_get_extend (side : IndexSidecar) (before state : State) (kind : IndexKind) :
    (side.extend before state).get kind = Extended kind before state (side.get kind) := by
  cases kind <;> rfl

/-- SW-K2 semantic half: every kind's sidecar after `IndexSidecar.extend` keeps its shape and
projects to the sealed state's frozen `index` (given the previous sealed state's exact sidecar, a
chronological extension and a valid sealed state). -/
theorem sidecar_extend {side : IndexSidecar} {before state : State} (grows : Grows before state)
    (valid : (FvapiSpec.StoreModel.toState state).Valid)
    (exact : ∀ kind, Shape (side.get kind) ∧ (side.get kind).flatten = index before kind) :
    ∀ kind, Shape ((side.extend before state).get kind) ∧
      ((side.extend before state).get kind).flatten = index state kind := by
  intro kind
  rw [sidecar_get_extend]
  exact extend_index kind grows (rowFacts_of_valid valid) valid (exact kind).1 (exact kind).2

#print axioms sidecar_extend

end Facts

end FvapiProof.Store.K2Index
