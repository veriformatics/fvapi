import FvapiProof.Store.Model.Index
import FvapiProof.Store.Model.GuardBridge
import FvapiProof.Store.Model.OpenMiss
import FvapiProof.Store.Formats.Meaning
import FvapiProof.Store.SurfacePrivate
import FvapiSpec.Store.Formats
import FvapiProof.Store.HistModel

open private FvapiProof.Store.Model.lexLt FvapiProof.Store.Model.lexAsymm
  FvapiProof.Store.Model.lexTrichotomy FvapiProof.Store.Model.notLexTrans
  from FvapiProof.Store.Model.Index

namespace FvapiProof.Store.Model

open FvapiSpec.Store FvapiSpec.StoreModel Fvapi.Json

private theorem nodupMapInjective {α β : Type} (f : α → β) (items : List α)
    (unique : (items.map f).Nodup) (a b : α) (left : a ∈ items) (right : b ∈ items)
    (equal : f a = f b) : a = b := by
  induction items with
  | nil => simp at left
  | cons head tail ih =>
    obtain ⟨absent, unique⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp left with leftHead | leftTail
    · rcases List.mem_cons.mp right with rightHead | rightTail
      · exact leftHead.trans rightHead.symm
      · exact False.elim (absent (List.mem_map.mpr
          ⟨b, rightTail, equal.symm.trans (congrArg f leftHead)⟩))
    · rcases List.mem_cons.mp right with rightHead | rightTail
      · exact False.elim (absent (List.mem_map.mpr
          ⟨a, leftTail, equal.trans (congrArg f rightHead)⟩))
      · exact ih unique leftTail rightTail

private theorem findUnique {α : Type} (items : List α) (predicate : α → Bool) (wanted : α)
    (member : wanted ∈ items) (selected : predicate wanted = true)
    (unique : ∀ item ∈ items, predicate item = true → item = wanted) :
    items.find? predicate = some wanted := by
  induction items with
  | nil => simp at member
  | cons head tail ih =>
    by_cases atHead : predicate head = true
    · rw [List.find?_cons, atHead]
      exact congrArg some (unique head (by simp) atHead)
    · have inTail : wanted ∈ tail := by
        rcases List.mem_cons.mp member with same | inside
        · cases same
          exact False.elim (atHead selected)
        · exact inside
      rw [List.find?_cons, Bool.eq_false_iff.mpr atHead]
      exact ih inTail (fun item present => unique item (List.mem_cons_of_mem head present))

theorem rowVersionUnique (state : State) (valid : state.Valid) (a b : Row)
    (left : a ∈ state.revisions) (right : b ∈ state.revisions)
    (caller : a.caller = b.caller) (id : a.id = b.id) (revision : a.revision = b.revision) :
    a = b := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, origins, rows, _⟩ := valid
  have shape := (rows a left).1.1
  have sequence := (origins a.origin (rows a left).2.1).2.2.2
  rw [← shape.1, ← shape.2.1] at sequence
  have unique : (((state.revisions.filter fun row =>
      row.caller == a.caller && row.id == a.id).map Row.revision)).Nodup := by
    rw [sequence]
    exact List.nodup_range'
  apply nodupMapInjective Row.revision _ unique a b
  · simp only [List.mem_filter, Bool.and_eq_true, beq_iff_eq]
    exact ⟨left, True.intro, True.intro⟩
  · simp only [List.mem_filter, Bool.and_eq_true, beq_iff_eq]
    exact ⟨right, caller.symm, id.symm⟩
  · exact revision

theorem currentRowSelectedOfVersions (state : State)
    (unique : ∀ a b, a ∈ state.revisions → b ∈ state.revisions → a.caller = b.caller →
      a.id = b.id → a.revision = b.revision → a = b)
    (row : Row) (member : row ∈ currentRows state) :
    latestRow state row.caller row.id = some row := by
  obtain ⟨present, selected⟩ := List.mem_filter.mp member
  cases found : latestRow state row.caller row.id with
  | none => simp only [found, Option.map_none, Option.getD_none, Bool.false_eq_true] at selected
  | some actual =>
    have version : actual.revision = row.revision := by
      simpa only [found, Option.map_some, Option.getD_some, beq_iff_eq] using selected
    have inside := List.mem_reverse.mp (List.mem_of_find?_eq_some found)
    have keys := List.find?_some found
    simp only [Bool.and_eq_true, beq_iff_eq] at keys
    have same := unique actual row inside present keys.1 keys.2 version
    exact congrArg some same

theorem currentRowSelected (state : State) (valid : state.Valid) (row : Row)
    (member : row ∈ currentRows state) : latestRow state row.caller row.id = some row :=
  currentRowSelectedOfVersions state (rowVersionUnique state valid) row member

theorem selectedCurrentRow (state : State) (caller id : String) (row : Row)
    (selected : latestRow state caller id = some row) :
    row ∈ currentRows state ∧ row.caller = caller ∧ row.id = id := by
  have member := List.mem_reverse.mp (List.mem_of_find?_eq_some selected)
  have keys := List.find?_some selected
  simp only [Bool.and_eq_true, beq_iff_eq] at keys
  refine ⟨List.mem_filter.mpr ⟨member, ?_⟩, keys⟩
  simp only [keys.1, keys.2, selected, Option.map_some, Option.getD_some, beq_self_eq_true]

theorem currentMissSelectedOfSelection (state : State)
    (selectedCurrent : ∀ row ∈ currentRows state, latestRow state row.caller row.id = some row)
    (unique : ∀ a b, a ∈ currentRows state → b ∈ currentRows state → a.origin.kind = .miss →
      b.origin.kind = .miss → a.Open → b.Open → a.caller = b.caller →
      a.origin.keys = b.origin.keys → a.id = b.id)
    (row : Row) (member : row ∈ currentRows state) (miss : row.origin.kind = .miss)
    (opened : row.Open) : coalescingRow state row.caller row.origin.keys = some row := by
  apply findUnique (currentRows state) _ row member
  · simp only [beq_self_eq_true, miss, Bool.true_and, Bool.and_true, Bool.or_eq_true,
      beq_iff_eq]
    exact opened
  · intro actual present selected
    have properties := selected
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at properties
    have sameId := unique actual row present member properties.1.1.2 miss properties.2 opened
      properties.1.1.1 properties.1.2
    have actualAt := selectedCurrent actual present
    have rowAt := selectedCurrent row member
    rw [properties.1.1.1, sameId, rowAt] at actualAt
    exact Option.some.inj actualAt.symm

theorem currentMissSelected (state : State) (valid : state.Valid) (row : Row)
    (member : row ∈ currentRows state) (miss : row.origin.kind = .miss) (opened : row.Open) :
    coalescingRow state row.caller row.origin.keys = some row := by
  have stateValid := valid
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, history, _⟩ := stateValid
  have unique := openMissUniqueOfHistory state history
  exact currentMissSelectedOfSelection state (currentRowSelected state valid) unique row member
    miss opened

theorem requestOriginSelectedOfUnique (state : State)
    (unique : ∀ a ∈ state.origins, ∀ b ∈ state.origins, ∀ key, a.caller = b.caller →
      a.kind = .request → b.kind = .request → a.idempotency = some key →
      b.idempotency = some key → a = b)
    (origin : Origin) (member : origin ∈ state.origins) (request : origin.kind = .request)
    (key : String) (keyAt : origin.idempotency = some key) :
    idempotentOrigin state origin.caller key = some origin := by
  apply findUnique state.origins _ origin member
  · simp only [request, keyAt, beq_self_eq_true, Bool.and_self]
  · intro actual present selected
    have properties := selected
    simp only [Bool.and_eq_true, beq_iff_eq] at properties
    exact unique actual present origin member key properties.1.1 properties.1.2 request
      properties.2 keyAt

theorem requestOriginSelected (state : State) (valid : state.Valid) (origin : Origin)
    (member : origin ∈ state.origins) (request : origin.kind = .request)
    (key : String) (keyAt : origin.idempotency = some key) :
    idempotentOrigin state origin.caller key = some origin := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, unique, _⟩ := valid
  exact requestOriginSelectedOfUnique state unique origin member request key keyAt

theorem rowIndexDenotesOfSelection (state : State)
    (selected : ∀ row ∈ currentRows state, latestRow state row.caller row.id = some row)
    (caller id : String) (revision : Nat) : IndexDenotes state .rows (.row caller id revision) ↔
      ∃ row ∈ currentRows state,
        row.caller = caller ∧ row.id = id ∧ row.revision = revision := by
  constructor
  · rintro ⟨row, found, version⟩
    obtain ⟨member, keys⟩ := selectedCurrentRow state caller id row found
    exact ⟨row, member, keys.1, keys.2, version⟩
  · rintro ⟨row, member, rfl, rfl, version⟩
    exact ⟨row, selected row member, version⟩

theorem missIndexDenotesOfSelection (state : State)
    (selected : ∀ row ∈ currentRows state, row.origin.kind = .miss → row.Open →
      coalescingRow state row.caller row.origin.keys = some row)
    (caller : String) (keys : Keys)
    (id : String) (revision : Nat) :
    IndexDenotes state .openMiss (.openMiss caller keys id revision) ↔
      ∃ row ∈ currentRows state, row.origin.kind = .miss ∧ row.Open ∧
        row.caller = caller ∧ row.origin.keys = keys ∧ row.id = id ∧ row.revision = revision := by
  constructor
  · rintro ⟨row, found, idAt, version⟩
    have member := List.mem_of_find?_eq_some found
    have properties := List.find?_some found
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at properties
    exact ⟨row, member, properties.1.1.2, properties.2, properties.1.1.1,
      properties.1.2, idAt, version⟩
  · rintro ⟨row, member, miss, opened, rfl, rfl, idAt, version⟩
    exact ⟨row, selected row member miss opened, idAt, version⟩

theorem idempotencyIndexDenotesOfSelection (state : State)
    (selected : ∀ origin ∈ state.origins, origin.kind = .request → ∀ key,
      origin.idempotency = some key → idempotentOrigin state origin.caller key = some origin)
    (caller key row : String) :
    IndexDenotes state .idempotency (.idempotency caller key row) ↔
      ∃ origin ∈ state.origins, origin.kind = .request ∧ origin.idempotency = some key ∧
        origin.caller = caller ∧ origin.id = row := by
  constructor
  · rintro ⟨origin, found, rowAt⟩
    have member := List.mem_of_find?_eq_some found
    have properties := List.find?_some found
    simp only [Bool.and_eq_true, beq_iff_eq] at properties
    exact ⟨origin, member, properties.1.2, properties.2, properties.1.1, rowAt⟩
  · rintro ⟨origin, member, request, keyAt, rfl, rowAt⟩
    exact ⟨origin, selected origin member request key keyAt, rowAt⟩

private theorem subjectCandidate (entry : Fvapi.Store.Entry) (item : IndexItem) :
    (((Fvapi.Store.member (Fvapi.Store.field entry.payload "subject") "artifact_sha256").bind
      Value.asStr?).map (fun hash => toIndexItem (.subject hash entry.identity)) = some item) ↔
      ∃ hash, Fvapi.Store.member (Fvapi.Store.field entry.payload "subject") "artifact_sha256" =
        some (.str hash) ∧ IndexItem.subject hash (toEntryId entry.identity) = item := by
  cases observed : Fvapi.Store.member (Fvapi.Store.field entry.payload "subject")
      "artifact_sha256" with
  | none => simp only [Option.bind_none, Option.map_none, reduceCtorEq, false_and, exists_false]
  | some value =>
    cases value <;> simp [Value.asStr?, toIndexItem, toEntryId]

private theorem idempotencyCandidate (origin : Fvapi.Store.Origin) (item : IndexItem) :
    ((if origin.kind = .request then origin.idempotency.map (fun key =>
      Fvapi.Store.IndexItem.idempotency origin.caller key origin.id) else none).map
        toIndexItem = some item) ↔
      ∃ key, origin.kind = .request ∧ origin.idempotency = some key ∧
        IndexItem.idempotency origin.caller key origin.id = item := by
  by_cases request : origin.kind = .request
  · cases keyAt : origin.idempotency <;> simp [request, toIndexItem]
  · simp only [request, ↓reduceIte, Option.map_none, reduceCtorEq, false_and, exists_false]

private theorem indexMissKind (kind : Fvapi.Store.OriginKind) :
    toOriginKind kind = .miss ↔ kind = .miss := by cases kind <;> simp [toOriginKind]

private theorem indexRequestKind (kind : Fvapi.Store.OriginKind) :
    toOriginKind kind = .request ↔ kind = .request := by cases kind <;> simp [toOriginKind]

private theorem indexOpenState (state : Fvapi.Store.RowState) :
    toRowState state = .queued ∨ toRowState state = .beingProved ↔
      state = .queued ∨ state = .beingProved := by cases state <;> simp [toRowState]

theorem indexCandidatesMemOfSelections (state : Fvapi.Store.State)
    (selectedCurrent : ∀ row ∈ currentRows (toState state),
      latestRow (toState state) row.caller row.id = some row)
    (selectedMiss : ∀ row ∈ currentRows (toState state), row.origin.kind = .miss → row.Open →
      coalescingRow (toState state) row.caller row.origin.keys = some row)
    (selectedRequest : ∀ origin ∈ (toState state).origins, origin.kind = .request → ∀ key,
      origin.idempotency = some key →
        idempotentOrigin (toState state) origin.caller key = some origin)
    (kind : Fvapi.Store.IndexKind) (item : IndexItem) :
    item ∈ (Fvapi.Store.indexCandidates state kind).map toIndexItem ↔
      IndexDenotes (toState state) (toIndexKind kind) item := by
  cases kind with
  | entries =>
    simp only [Fvapi.Store.indexCandidates, FvapiProof.Store.Hist.map_eq,
      List.map_map, Function.comp_def, toIndexItem]
    cases item <;> simp [toIndexKind, IndexDenotes, Formats.entries_exists_exact, toEntry]
  | entryHeads =>
    simp only [Fvapi.Store.indexCandidates, FvapiProof.Store.Hist.filter_eq, List.map_map,
      Function.comp_def, toIndexItem]
    cases item <;> simp [toIndexKind, IndexDenotes, Formats.entries_exists_exact, toEntry,
      ← latestEntryRevisionExact, toEntryId, and_assoc]
    constructor
    · rintro ⟨entry, member, revision, rfl⟩
      exact ⟨entry, member, rfl, revision⟩
    · rintro ⟨entry, member, same, revision⟩
      refine ⟨entry, member, ?_, same⟩
      cases same
      exact revision
  | spec =>
    simp only [Fvapi.Store.indexCandidates, FvapiProof.Store.Hist.flatMap_eq, List.map_flatMap,
      List.map_map,
      Function.comp_def, toIndexItem]
    cases item <;> simp [toIndexKind, IndexDenotes, Formats.entries_exists_exact, toEntry,
      Formats.array_equal, Formats.text_equal]
    constructor
    · rintro ⟨entry, member, target, present, key, same⟩
      exact ⟨entry, member, same, target, present, key⟩
    · rintro ⟨entry, member, same, target, present, key⟩
      exact ⟨entry, member, target, present, key, same⟩
  | digest =>
    simp only [Fvapi.Store.indexCandidates, FvapiProof.Store.Hist.flatMap_eq, List.map_flatMap,
      List.map_map,
      Function.comp_def, toIndexItem]
    cases item <;> simp [toIndexKind, IndexDenotes, Formats.entries_exists_exact, toEntry,
      Formats.array_equal, Formats.text_equal]
    constructor
    · rintro ⟨entry, member, target, present, key, same⟩
      exact ⟨entry, member, same, target, present, key⟩
    · rintro ⟨entry, member, same, target, present, key⟩
      exact ⟨entry, member, target, present, key, same⟩
  | subject =>
    simp only [Fvapi.Store.indexCandidates, FvapiProof.Store.Hist.filterMap_eq, List.map_filterMap,
      List.mem_filterMap]
    simp only [Function.comp_def, Option.map_map]
    simp only [subjectCandidate]
    cases item <;> simp [toIndexKind, IndexDenotes, Formats.entries_exists_exact, toEntry]
    constructor
    · rintro ⟨entry, member, hash, observed, same, idAt⟩
      cases same
      exact ⟨entry, member, idAt, observed⟩
    · rintro ⟨entry, member, idAt, observed⟩
      exact ⟨entry, member, _, observed, rfl, idAt⟩
  | rows =>
    simp only [Fvapi.Store.indexCandidates, List.map_map, Function.comp_def, toIndexItem]
    cases item <;> simp only [toIndexKind, List.mem_map, IndexItem.row.injEq, reduceCtorEq,
      and_false, exists_false, IndexDenotes]
    change _ ↔ IndexDenotes (toState state) .rows (.row _ _ _)
    rw [rowIndexDenotesOfSelection (toState state) selectedCurrent, ← currentRowsExact,
      Formats.list_exists_map_exact]
    rfl
  | openMiss =>
    simp only [Fvapi.Store.indexCandidates, List.map_filterMap, List.mem_filterMap]
    simp only [Option.map_ite, toIndexItem]
    cases item <;> simp [toIndexKind, IndexDenotes, Option.ite_none_right_eq_some]
    change _ ↔ IndexDenotes (toState state) .openMiss (.openMiss _ _ _ _)
    rw [missIndexDenotesOfSelection (toState state) selectedMiss, ← currentRowsExact,
      Formats.list_exists_map_exact]
    simp only [toRow, toOrigin, Row.Open, indexMissKind, indexOpenState, and_assoc]
  | idempotency =>
    simp only [Fvapi.Store.indexCandidates, FvapiProof.Store.Hist.filterMap_eq, List.map_filterMap,
      List.mem_filterMap]
    simp only [idempotencyCandidate]
    cases item <;> simp [toIndexKind, IndexDenotes]
    change _ ↔ IndexDenotes (toState state) .idempotency (.idempotency _ _ _)
    rw [idempotencyIndexDenotesOfSelection (toState state) selectedRequest]
    change _ ↔ ∃ origin ∈ state.origins.toList.map toOrigin, _
    rw [Formats.list_exists_map_exact]
    simp only [toOrigin, indexRequestKind, FvapiProof.Store.Hist.mem_toList]
    constructor
    · rintro ⟨origin, member, request, key, keyAt, caller, rfl, rowAt⟩
      exact ⟨origin, member, request, keyAt, caller, rowAt⟩
    · rintro ⟨origin, member, request, keyAt, caller, rowAt⟩
      exact ⟨origin, member, request, _, keyAt, caller, rfl, rowAt⟩

theorem indexCandidatesMem (state : Fvapi.Store.State) (valid : (toState state).Valid)
    (kind : Fvapi.Store.IndexKind) (item : IndexItem) :
    item ∈ (Fvapi.Store.indexCandidates state kind).map toIndexItem ↔
      IndexDenotes (toState state) (toIndexKind kind) item :=
  indexCandidatesMemOfSelections state (currentRowSelected _ valid) (currentMissSelected _ valid)
    (requestOriginSelected _ valid) kind item

private abbrev indexLex := FvapiProof.Store.Model.lexLt

private def indexAtom : Fvapi.Store.KeyAtom → KeyAtom
  | .absent => .absent | .text value => .text value | .number value => .number value

private theorem atomLessMapped (a b : Fvapi.Store.KeyAtom) :
    Fvapi.Store.AtomLess a b ↔ AtomLess (indexAtom a) (indexAtom b) := by
  cases a <;> cases b <;> rfl

private theorem keyLessMapped (a b : List Fvapi.Store.KeyAtom) :
    Fvapi.Store.KeyLess a b ↔ KeyLess (a.map indexAtom) (b.map indexAtom) := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons head tail ih =>
    cases b with
    | nil => rfl
    | cons other rest =>
      simp only [Fvapi.Store.KeyLess, KeyLess, List.map_cons, atomLessMapped, ih]
      have injective : indexAtom head = indexAtom other ↔ head = other := by
        cases head <;> cases other <;> simp [indexAtom]
      rw [injective]

private theorem optionAtomMapped (value : Option String) :
    indexAtom (Fvapi.Store.optionAtom value) = optionAtom value := by cases value <;> rfl

private theorem indexKeyMapped (item : Fvapi.Store.IndexItem) :
    (Fvapi.Store.indexKey item).map indexAtom = indexKey (toIndexItem item) := by
  cases item <;> simp only [Fvapi.Store.indexKey, indexKey, Fvapi.Store.entryKey, entryKey,
    toIndexItem, toEntryId, toKeys, List.map_cons, List.map_nil, optionAtomMapped] <;> rfl

theorem indexKeyLessExact (a b : Fvapi.Store.IndexItem) :
    Fvapi.Store.KeyLess (Fvapi.Store.indexKey a) (Fvapi.Store.indexKey b) ↔
      KeyLess (indexKey (toIndexItem a)) (indexKey (toIndexItem b)) := by
  simpa only [indexKeyMapped] using keyLessMapped (Fvapi.Store.indexKey a) (Fvapi.Store.indexKey b)

theorem indexExactOfDenotation (state : Fvapi.Store.State) (kind : Fvapi.Store.IndexKind)
    (candidates : ∀ item, item ∈ (Fvapi.Store.indexCandidates state kind).map toIndexItem ↔
      IndexDenotes (toState state) (toIndexKind kind) item) :
    IndexExact (toState state) (toIndexKind kind)
      ((Fvapi.Store.index state kind).map toIndexItem) := by
  classical
  let result := (Fvapi.Store.index state kind).map toIndexItem
  let initial := (Fvapi.Store.indexCandidates state kind).eraseDups
  have members : ∀ item, item ∈ result ↔ IndexDenotes (toState state) (toIndexKind kind) item := by
    intro item
    rw [← candidates item]
    simp only [result, Fvapi.Store.index, List.mem_map, List.mem_mergeSort, List.mem_eraseDups]
  have denoted (item : Fvapi.Store.IndexItem) (member : item ∈ initial) :
      IndexDenotes (toState state) (toIndexKind kind) (toIndexItem item) := by
    apply (candidates _).mp
    exact List.mem_map.mpr ⟨item, List.mem_eraseDups.mp member, rfl⟩
  have mapped : result = (initial.map toIndexItem).mergeSort (fun a b =>
      decide (¬ indexLex (indexKey b) (indexKey a))) := by
    apply List.map_mergeSort
    intro a left b right
    have comparison := (indexKeyLessExact b a).trans
      (indexOrdering (denoted b right) (denoted a left)).symm
    simp only [comparison, decide_not]
  have sourceUnique : (Fvapi.Store.index state kind).Nodup :=
    (eraseDupsNodup (Fvapi.Store.indexCandidates state kind)).perm
      (List.mergeSort_perm initial _).symm
  have unique : result.Nodup := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp (fun different equal => different (by
      simpa only [indexItemRoundTrip] using congrArg fromIndexItem equal)) sourceUnique
  have keysUnique : (result.map indexKey).Nodup := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp_of_mem (fun left right different equal =>
      different (indexKeyInjective ((members _).mp left) ((members _).mp right) equal)) unique
  have sorted := List.pairwise_mergeSort
    (le := fun a b : IndexItem => decide (¬ indexLex (indexKey b) (indexKey a)))
    (by
      intro a b c first second
      simp only [decide_eq_true_eq] at first second ⊢
      exact FvapiProof.Store.Model.notLexTrans _ _ _ first second)
    (by
      intro a b
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      by_cases reverse : indexLex (indexKey b) (indexKey a)
      · exact Or.inr (FvapiProof.Store.Model.lexAsymm reverse)
      · exact Or.inl reverse) (initial.map toIndexItem)
  rw [← mapped] at sorted
  simp only [decide_eq_true_eq] at sorted
  refine ⟨keysUnique, ?_, members⟩
  apply List.Pairwise.imp_of_mem (p := sorted.and unique)
  intro a b left right ordering
  have first := (members a).mp left
  have second := (members b).mp right
  apply (indexOrdering first second).mp
  rcases FvapiProof.Store.Model.lexTrichotomy (indexKey a) (indexKey b) with less | equal | reverse
  · exact less
  · exact False.elim (ordering.2 (indexKeyInjective first second equal))
  · exact False.elim (ordering.1 reverse)

theorem indexExact (state : Fvapi.Store.State) (kind : Fvapi.Store.IndexKind)
    (valid : (toState state).Valid) :
    IndexExact (toState state) (toIndexKind kind)
      ((Fvapi.Store.index state kind).map toIndexItem) :=
  indexExactOfDenotation state kind (indexCandidatesMem state valid kind)

theorem indexFieldExact (base : PureSurface) :
    IndexExactFor (FvapiSpec.Store.Formats.bindIndex base) := by
  intro state kind valid
  have mappedValid : (toState (fromState state)).Valid := by
    simpa only [stateSpecRoundTrip] using valid
  simpa only [FvapiSpec.Store.Formats.bindIndex, stateSpecRoundTrip, indexKindSpecRoundTrip] using
    indexExact (fromState state) (fromIndexKind kind) mappedValid

#print axioms indexFieldExact
#print axioms indexExact
#print axioms indexCandidatesMem
#print axioms rowVersionUnique

end FvapiProof.Store.Model
