import Fvapi.Store.Traversal
import Std.Data.HashMap

namespace Fvapi.Store

instance : Hashable ObjectKey :=
  ⟨fun key => mixHash (hash (key.space == .record)) (hash key.digest.hex)⟩

/-- `traverse`'s ReadCache, indexed: `entries` in insertion order, `index` = key → position of
its (unique) entry, `shades` = key → shade. The reference list's linear `cached`, whole-list
`blacken` map and `cache ++ [entry]` made a whole-closure visit (the per-batch seal) O(m²). -/
structure FastCache where
  entries : Array (ObjectKey × Bytes) := #[]
  index : Std.HashMap ObjectKey Nat := {}
  shades : Std.HashMap ObjectKey Shade := {}

def FastCache.entry (cache : FastCache) (key : ObjectKey) (bytes : Bytes) : CacheEntry :=
  ⟨key, bytes, cache.shades.getD key .gray⟩

def FastCache.toList (cache : FastCache) : ReadCache :=
  cache.entries.toList.map fun (key, bytes) => cache.entry key bytes

def FastCache.find? (cache : FastCache) (key : ObjectKey) : Option CacheEntry :=
  cache.index[key]?.bind fun position =>
    cache.entries[position]?.map fun (key, bytes) => cache.entry key bytes

def FastCache.blacken (cache : FastCache) (key : ObjectKey) : FastCache :=
  { cache with shades := cache.shades.insert key .black }

/-- Position read before the push: `size` evaluated after it kept the old array alive, so every
push copied the whole array (profiled at 131k objects: ≈ 40 % of a pure batch). -/
def FastCache.push (cache : FastCache) (key : ObjectKey) (bytes : Bytes) : FastCache :=
  let ⟨entries, index, shades⟩ := cache
  let position := entries.size
  { entries := entries.push (key, bytes)
    index := index.insert key position
    shades := shades.insert key .gray }

theorem FastCache.push_eq (cache : FastCache) (key : ObjectKey) (bytes : Bytes) :
    cache.push key bytes =
      { entries := cache.entries.push (key, bytes)
        index := cache.index.insert key cache.entries.size
        shades := cache.shades.insert key .gray } := by
  cases cache
  rfl

/-- `traverse` over the indexed cache: the same recursion, tasks, reads and errors. -/
def traverseFast (hash : Hash) (observed : ObjectObservations) (fuel : Nat)
    (cache : FastCache) (tasks : List VisitTask) (readsRev : List ObjectKey) :
    Except ReadError FastCache × List ObjectKey :=
  match tasks with
  | [] => (.ok cache, readsRev.reverse)
  | .finish key :: rest => traverseFast hash observed fuel (cache.blacken key) rest readsRev
  | .enter reference :: rest =>
    if ¬ reference.Valid then (.error (.corrupt .reference), readsRev.reverse)
    else
      let key := objectKey reference
      match cache.find? key with
      | some entry =>
        match readObject hash reference (.bytes entry.bytes) with
        | .error error => (.error error, readsRev.reverse)
        | .ok _ =>
          if entry.shade = .gray then (.error (.corrupt .graph), readsRev.reverse)
          else traverseFast hash observed fuel cache rest readsRev
      | none =>
        let source := observed key
        let readsRev := key :: readsRev
        match readObject hash reference source with
        | .error error => (.error error, readsRev.reverse)
        | .ok value =>
          match source with
          | .bytes bytes =>
            match fuel with
            | 0 => (.error (.corrupt .graph), readsRev.reverse)
            | remaining + 1 =>
              traverseFast hash observed remaining (cache.push key bytes)
                ((valueEdges value).map VisitTask.enter ++ .finish key :: rest) readsRev
          | _ => (.error (.corrupt .graph), readsRev.reverse)
termination_by (fuel, tasks.length)
decreasing_by all_goals simp_wf; omega

/-- Every hot caller starts from an empty cache; any other start keeps the reference path. -/
def visitListFast (hash : Hash) (observed : ObjectObservations) (cache : ReadCache)
    (references : List ObjectRef) : Except ReadError ReadCache × List ObjectKey :=
  match cache with
  | [] =>
    let (result, reads) := traverseFast hash observed addressKeyBudget {}
      (references.map VisitTask.enter) []
    (result.map FastCache.toList, reads)
  | _ => traverse hash observed addressKeyBudget cache (references.map VisitTask.enter) []


/-- `fast` represents the reference list `cache`: same entries + shades in order, unique keys,
exact index. -/
structure FastCache.Represents (fast : FastCache) (cache : ReadCache) : Prop where
  list : fast.toList = cache
  nodup : (fast.entries.toList.map Prod.fst).Nodup
  index : ∀ key position, fast.index[key]? = some position ↔
    ∃ h : position < fast.entries.size, fast.entries[position].1 = key

theorem FastCache.represents_empty : FastCache.Represents {} [] where
  list := rfl
  nodup := by simp
  index := by simp

theorem FastCache.find?_eq {fast : FastCache} {cache : ReadCache}
    (rep : fast.Represents cache) (key : ObjectKey) : fast.find? key = cached cache key := by
  rw [← rep.list]
  unfold FastCache.find? cached FastCache.toList
  rw [List.find?_map]
  cases hidx : fast.index[key]? with
  | none =>
    have absent : ∀ (position : Nat) (h : position < fast.entries.size),
        fast.entries[position].1 ≠ key := fun position h same =>
      by simpa [hidx] using (rep.index key position).mpr ⟨h, same⟩
    have : fast.entries.toList.find? ((fun item => item.key == key) ∘
        fun (pair : ObjectKey × Bytes) => fast.entry pair.1 pair.2) = none := by
      rw [List.find?_eq_none]
      intro pair member
      obtain ⟨position, h, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp member)
      simpa [FastCache.entry] using absent position h
    simp [this]
  | some position =>
    obtain ⟨h, same⟩ := (rep.index key position).mp hidx
    have first : fast.entries.toList.find? ((fun item => item.key == key) ∘
        fun (pair : ObjectKey × Bytes) => fast.entry pair.1 pair.2) =
        some fast.entries[position] := by
      rw [List.find?_eq_some_iff_getElem]
      refine ⟨by simp [FastCache.entry, same], position, by simpa using h, by simp, ?_⟩
      intro earlier before
      simp only [Function.comp, FastCache.entry, Bool.not_eq_true']
      rw [beq_eq_false_iff_ne]
      intro equal
      have distinct := List.pairwise_iff_getElem.mp rep.nodup earlier position
        (by simp; omega) (by simpa using h) before
      simp [same] at distinct
      exact distinct (by simpa using equal)
    simp [first, h]

theorem FastCache.blacken_represents {fast : FastCache} {cache : ReadCache}
    (rep : fast.Represents cache) (key : ObjectKey) :
    (fast.blacken key).Represents (Fvapi.Store.blacken cache key) where
  list := by
    rw [← rep.list]
    unfold FastCache.blacken FastCache.toList Fvapi.Store.blacken FastCache.entry
    simp only [List.map_map]
    apply List.map_congr_left
    intro pair _
    by_cases same : pair.1 = key
    · simp [same]
    · simp [same, Std.HashMap.getD_insert, Ne.symm same]
  nodup := rep.nodup
  index := rep.index

theorem FastCache.push_represents {fast : FastCache} {cache : ReadCache}
    (rep : fast.Represents cache) {key : ObjectKey} (absent : cached cache key = none)
    (bytes : Bytes) : (fast.push key bytes).Represents (cache ++ [⟨key, bytes, .gray⟩]) := by
  have missing : ∀ (position : Nat) (h : position < fast.entries.size),
      fast.entries[position].1 ≠ key := by
    intro position h same
    rw [← FastCache.find?_eq rep] at absent
    have hidx := (rep.index key position).mpr ⟨h, same⟩
    simp [FastCache.find?, hidx, h] at absent
  refine ⟨?_, ?_, ?_⟩
  · rw [← rep.list]
    rw [FastCache.push_eq]
    unfold FastCache.toList FastCache.entry
    simp only [Array.toList_push, List.map_append, List.map_cons, List.map_nil]
    congr 1
    · apply List.map_congr_left
      intro pair member
      obtain ⟨position, h, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp member)
      simp [Std.HashMap.getD_insert, Ne.symm (missing position h)]
    · simp
  · simp only [FastCache.push_eq, Array.toList_push, List.map_append, List.map_cons, List.map_nil]
    refine List.nodup_append.mpr ⟨rep.nodup, by simp, ?_⟩
    intro left leftMember right rightMember
    simp only [List.mem_singleton] at rightMember
    subst rightMember
    obtain ⟨pair, member, rfl⟩ := List.mem_map.mp leftMember
    obtain ⟨position, h, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp member)
    exact missing position h
  · intro other position
    simp only [FastCache.push_eq, Std.HashMap.getElem?_insert, Array.size_push]
    by_cases same : key = other
    · subst same
      constructor
      · intro found
        simp at found
        subst found
        exact ⟨by omega, by simp⟩
      · rintro ⟨h, entry⟩
        by_cases last : position = fast.entries.size
        · simp [last]
        · have inside : position < fast.entries.size := by omega
          rw [Array.getElem_push_lt inside] at entry
          exact absurd entry (missing position inside)
    · simp only [beq_iff_eq, same, ↓reduceIte]
      rw [rep.index other position]
      constructor
      · rintro ⟨h, entry⟩
        exact ⟨by omega, by rw [Array.getElem_push_lt h]; exact entry⟩
      · rintro ⟨h, entry⟩
        by_cases last : position = fast.entries.size
        · subst last
          simp at entry
          exact absurd entry same
        · have inside : position < fast.entries.size := by omega
          rw [Array.getElem_push_lt inside] at entry
          exact ⟨inside, entry⟩

/-- The indexed traversal computes `traverse`'s exact result, reads + errors. -/
theorem traverseFast_spec (hash : Hash) (observed : ObjectObservations) (fuel : Nat)
    (cache : ReadCache) (tasks : List VisitTask) (readsRev : List ObjectKey)
    (fast : FastCache) (rep : fast.Represents cache) :
    (traverseFast hash observed fuel fast tasks readsRev).2 =
        (traverse hash observed fuel cache tasks readsRev).2 ∧
      (traverseFast hash observed fuel fast tasks readsRev).1.map FastCache.toList =
        (traverse hash observed fuel cache tasks readsRev).1 := by
  match tasks with
  | [] =>
    unfold traverse traverseFast
    simp [Except.map, rep.list]
  | .finish key :: rest =>
    unfold traverse traverseFast
    exact traverseFast_spec hash observed fuel (Fvapi.Store.blacken cache key) rest readsRev
      (fast.blacken key) (FastCache.blacken_represents rep key)
  | .enter reference :: rest =>
    unfold traverse traverseFast
    by_cases valid : reference.Valid
    · simp only [valid, not_true_eq_false, ↓reduceIte, FastCache.find?_eq rep]
      rcases hc : cached cache (objectKey reference) with _ | entry
      · rcases hr : readObject hash reference (observed (objectKey reference)) with error | value
        · simp [Except.map]
        · rcases hs : observed (objectKey reference) with _ | _ | _ | bytes
          · simp [Except.map]
          · simp [Except.map]
          · simp [Except.map]
          · match fuel with
            | 0 => simp [Except.map]
            | remaining + 1 =>
              exact traverseFast_spec hash observed remaining
                (cache ++ [⟨objectKey reference, bytes, .gray⟩])
                ((valueEdges value).map VisitTask.enter ++ .finish (objectKey reference) :: rest)
                (objectKey reference :: readsRev) (fast.push (objectKey reference) bytes)
                (FastCache.push_represents rep hc bytes)
      · rcases hr : readObject hash reference (.bytes entry.bytes) with error | value
        · simp [hr, Except.map]
        · by_cases gray : entry.shade = .gray
          · simp [hr, gray, Except.map]
          · simp only [hr, gray, ↓reduceIte]
            exact traverseFast_spec hash observed fuel cache rest readsRev fast rep
    · simp [valid, Except.map]
termination_by (fuel, tasks.length)
decreasing_by all_goals simp_wf; omega

@[csimp] theorem visitList_eq_fast : @visitList = @visitListFast := by
  funext hash observed cache references
  unfold visitList visitListFast
  cases cache with
  | nil =>
    have spec := traverseFast_spec hash observed addressKeyBudget [] (references.map
      VisitTask.enter) [] {} FastCache.represents_empty
    dsimp only
    rcases h : traverseFast hash observed addressKeyBudget {} (references.map VisitTask.enter) []
      with ⟨result, reads⟩
    rw [h] at spec
    exact Prod.ext spec.2.symm spec.1.symm
  | cons _ _ => rfl

end Fvapi.Store
