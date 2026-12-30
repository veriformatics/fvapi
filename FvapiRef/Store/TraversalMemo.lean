import Fvapi.Store.TraversalFast

namespace Fvapi.Store

/-- `readObject`'s success for these exact bytes, kept as the edges a traversal follows.
The proof travels with the entry, so a hit needs no external memo invariant. -/
structure MemoEntry (hash : Hash) where
  ref : ObjectRef
  bytes : Bytes
  edges : List ObjectRef
  valid : (readObject hash ref (.bytes bytes)).map valueEdges = .ok edges

/-- Decoded-object memo: the per-batch seal re-read + re-decoded the whole selected closure
(≈0.22 ms per history entry per batch); a hit costs one byte comparison. -/
abbrev DecodeMemo (hash : Hash) := Std.HashMap ObjectKey (MemoEntry hash)

def memoInsert (hash : Hash) (memo : DecodeMemo hash) (ref : ObjectRef) (bytes : Bytes) :
    Except ReadError (List ObjectRef) × DecodeMemo hash :=
  match h : (readObject hash ref (.bytes bytes)).map valueEdges with
  | .ok edges => (.ok edges, memo.insert (objectKey ref) ⟨ref, bytes, edges, h⟩)
  | .error error => (.error error, memo)

/-- `readObject`'s verdict + edges; an exact (reference, bytes) hit skips hash + decode. -/
def memoRead (hash : Hash) (memo : DecodeMemo hash) (ref : ObjectRef) (source : SourceRead) :
    Except ReadError (List ObjectRef) × DecodeMemo hash :=
  match source with
  | .bytes bytes =>
    match memo[objectKey ref]? with
    | some entry =>
      -- Observations hand back the memo's own byte list: pointer equality skips the
      -- element-wise compare (profiled ≈ 10 % of a 110k-history batch).
      have : Decidable (entry.bytes = bytes) :=
        withPtrEqDecEq entry.bytes bytes fun _ => inferInstance
      if entry.ref = ref ∧ entry.bytes = bytes then (.ok entry.edges, memo)
      else memoInsert hash memo ref bytes
    | none => memoInsert hash memo ref bytes
  | other => ((readObject hash ref other).map valueEdges, memo)

theorem memoInsert_fst (hash : Hash) (memo : DecodeMemo hash) (ref : ObjectRef) (bytes : Bytes) :
    (memoInsert hash memo ref bytes).1 = (readObject hash ref (.bytes bytes)).map valueEdges := by
  unfold memoInsert
  split <;> simp_all

theorem memoRead_fst (hash : Hash) (memo : DecodeMemo hash) (ref : ObjectRef)
    (source : SourceRead) :
    (memoRead hash memo ref source).1 = (readObject hash ref source).map valueEdges := by
  unfold memoRead
  cases source with
  | bytes bytes =>
    dsimp only
    split
    · next entry _ =>
      by_cases hit : entry.ref = ref ∧ entry.bytes = bytes
      · obtain ⟨same, equal⟩ := hit
        subst same equal
        simp only [and_self, ↓reduceIte]
        exact entry.valid.symm
      · simp only [hit, ↓reduceIte]
        exact memoInsert_fst hash memo ref bytes
    · exact memoInsert_fst hash memo ref bytes
  | missing => rfl
  | wrongNode => rfl
  | io => rfl

/-- `traverse` over the indexed cache with `memoRead` in place of `readObject`: same recursion,
tasks, reads and errors (`traverseMemo_spec`); the memo only grows. -/
def traverseMemo (hash : Hash) (observed : ObjectObservations) (fuel : Nat)
    (cache : FastCache) (memo : DecodeMemo hash) (tasks : List VisitTask)
    (readsRev : List ObjectKey) :
    (Except ReadError FastCache × List ObjectKey) × DecodeMemo hash :=
  match tasks with
  | [] => ((.ok cache, readsRev.reverse), memo)
  | .finish key :: rest => traverseMemo hash observed fuel (cache.blacken key) memo rest readsRev
  | .enter reference :: rest =>
    if ¬ reference.Valid then ((.error (.corrupt .reference), readsRev.reverse), memo)
    else
      let key := objectKey reference
      match cache.find? key with
      | some entry =>
        match memoRead hash memo reference (.bytes entry.bytes) with
        | (.error error, memo) => ((.error error, readsRev.reverse), memo)
        | (.ok _, memo) =>
          if entry.shade = .gray then ((.error (.corrupt .graph), readsRev.reverse), memo)
          else traverseMemo hash observed fuel cache memo rest readsRev
      | none =>
        let source := observed key
        let readsRev := key :: readsRev
        match memoRead hash memo reference source with
        | (.error error, memo) => ((.error error, readsRev.reverse), memo)
        | (.ok edges, memo) =>
          match source with
          | .bytes bytes =>
            match fuel with
            | 0 => ((.error (.corrupt .graph), readsRev.reverse), memo)
            | remaining + 1 =>
              traverseMemo hash observed remaining (cache.push key bytes) memo
                (edges.map VisitTask.enter ++ .finish key :: rest) readsRev
          | _ => ((.error (.corrupt .graph), readsRev.reverse), memo)
termination_by (fuel, tasks.length)
decreasing_by all_goals simp_wf; omega

theorem traverseMemo_spec (hash : Hash) (observed : ObjectObservations) (fuel : Nat)
    (fast : FastCache) (cache : ReadCache) (rep : fast.Represents hash cache)
    (memo : DecodeMemo hash) (tasks : List VisitTask) (readsRev : List ObjectKey) :
    (traverseMemo hash observed fuel fast memo tasks readsRev).1.map
        (Except.map FastCache.toList) id =
      traverse hash observed fuel cache tasks readsRev := by
  match tasks with
  | [] =>
    unfold traverseMemo traverse
    simp [Except.map, rep.list]
  | .finish key :: rest =>
    unfold traverseMemo traverse
    exact traverseMemo_spec hash observed fuel (fast.blacken key) _
      (FastCache.blacken_represents rep key) memo rest readsRev
  | .enter reference :: rest =>
    unfold traverseMemo traverse
    by_cases valid : reference.Valid
    · simp only [valid, not_true_eq_false, ↓reduceIte, FastCache.find?_eq rep]
      cases hc : cached cache (objectKey reference) with
      | some entry =>
        dsimp only
        have read := memoRead_fst hash memo reference (.bytes entry.bytes)
        rcases hm : memoRead hash memo reference (.bytes entry.bytes) with ⟨result, memo'⟩
        rw [hm] at read
        dsimp only at read
        cases hr : readObject hash reference (.bytes entry.bytes) with
        | error error =>
          rw [hr] at read
          simp only [Except.map] at read
          subst read
          rfl
        | ok value =>
          rw [hr] at read
          simp only [Except.map] at read
          subst read
          dsimp only
          by_cases gray : entry.shade = .gray
          · simp only [gray, ↓reduceIte]
            rfl
          · simp only [gray, ↓reduceIte]
            exact traverseMemo_spec hash observed fuel fast cache rep memo' rest readsRev
      | none =>
        dsimp only
        have read := memoRead_fst hash memo reference (observed (objectKey reference))
        rcases hm : memoRead hash memo reference (observed (objectKey reference)) with
          ⟨result, memo'⟩
        rw [hm] at read
        dsimp only at read
        cases hr : readObject hash reference (observed (objectKey reference)) with
        | error error =>
          rw [hr] at read
          simp only [Except.map] at read
          subst read
          rfl
        | ok value =>
          rw [hr] at read
          simp only [Except.map] at read
          subst read
          dsimp only
          cases hs : observed (objectKey reference) with
          | bytes bytes =>
            match fuel with
            | 0 => rfl
            | remaining + 1 =>
              exact traverseMemo_spec hash observed remaining
                (fast.push (objectKey reference) bytes) _ (FastCache.push_represents rep hc bytes)
                memo' ((valueEdges value).map VisitTask.enter ++
                  .finish (objectKey reference) :: rest) (objectKey reference :: readsRev)
          | missing => rfl
          | wrongNode => rfl
          | io => rfl
    · simp only [valid, not_false_eq_true, ↓reduceIte]
      rfl
termination_by (fuel, tasks.length)
decreasing_by all_goals simp_wf; omega

/-- `visitList` from an empty cache (every seal + startup caller), memo threaded. -/
def visitListMemo (hash : Hash) (observed : ObjectObservations) (memo : DecodeMemo hash)
    (references : List ObjectRef) :
    (Except ReadError ReadCache × List ObjectKey) × DecodeMemo hash :=
  let ((result, reads), memo) := traverseMemo hash observed addressKeyBudget {} memo
    (references.map VisitTask.enter) []
  ((result.map FastCache.toList, reads), memo)

theorem visitListMemo_fst (hash : Hash) (observed : ObjectObservations) (memo : DecodeMemo hash)
    (references : List ObjectRef) :
    (visitListMemo hash observed memo references).1 = visitList hash observed [] references := by
  unfold visitListMemo visitList
  rw [← traverseMemo_spec hash observed addressKeyBudget {} [] FastCache.represents_empty memo]
  rcases traverseMemo hash observed addressKeyBudget {} memo (references.map VisitTask.enter)
    [] with ⟨⟨result, reads⟩, memo'⟩
  rfl

end Fvapi.Store
