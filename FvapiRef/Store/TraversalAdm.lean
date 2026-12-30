import Fvapi.Store.TraversalFast

namespace Fvapi.Store

/-- E-A54 (3) enqueue analysis walk = `traverse` over an admission view, except at a key the view
lacks: a blob reference is recorded and passed (no cache entry, no fuel: a later read of a blob
has no edges, so the walk goes on to the siblings that availability may expose); a record
reference is uncertified (`none`). Every other read error ends the walk certified: a drain over
agreeing bytes stops on the same error. -/
def traverseAdm (hash : Hash) (observed : ObjectObservations) (fuel : Nat)
    (cache : ReadCache) (tasks : List VisitTask) (readsRev : List ObjectKey) :
    Option (List ObjectKey) :=
  match tasks with
  | [] => some readsRev.reverse
  | .finish key :: rest => traverseAdm hash observed fuel (blacken cache key) rest readsRev
  | .enter reference :: rest =>
    if ¬ reference.Valid then some readsRev.reverse
    else
      let key := objectKey reference
      match cached cache key with
      | some entry =>
        match readObject hash reference (.bytes entry.bytes) with
        | .error _ => some readsRev.reverse
        | .ok _ =>
          if entry.shade = .gray then some readsRev.reverse
          else traverseAdm hash observed fuel cache rest readsRev
      | none =>
        let source := observed key
        let readsRev := key :: readsRev
        match readObject hash reference source with
        | .error _ =>
          match source with
          | .missing =>
            match reference with
            | .blob _ => traverseAdm hash observed fuel cache rest readsRev
            | .record _ => none
          | _ => some readsRev.reverse
        | .ok value =>
          match source with
          | .bytes bytes =>
            match fuel with
            | 0 => some readsRev.reverse
            | remaining + 1 =>
              traverseAdm hash observed remaining (cache ++ [⟨key, bytes, .gray⟩])
                ((valueEdges value).map VisitTask.enter ++ .finish key :: rest) readsRev
          | _ => some readsRev.reverse
termination_by (fuel, tasks.length)
decreasing_by all_goals simp_wf; omega

/-- The analysis keys of one closure (reads in walk order, an absent blob each time reached). -/
def visitAdm (hash : Hash) (observed : ObjectObservations) (references : List ObjectRef) :
    Option (List ObjectKey) :=
  traverseAdm hash observed addressKeyBudget [] (references.map VisitTask.enter) []

/-- `traverseAdm` over the indexed cache (`traverseFast`'s representation). -/
def traverseAdmFast (hash : Hash) (observed : ObjectObservations) (fuel : Nat)
    (cache : FastCache) (tasks : List VisitTask) (readsRev : List ObjectKey) :
    Option (List ObjectKey) :=
  match tasks with
  | [] => some readsRev.reverse
  | .finish key :: rest => traverseAdmFast hash observed fuel (cache.blacken key) rest readsRev
  | .enter reference :: rest =>
    if ¬ reference.Valid then some readsRev.reverse
    else
      let key := objectKey reference
      match cache.find? key with
      | some entry =>
        match cache.recheck hash reference entry.bytes with
        | .error _ => some readsRev.reverse
        | .ok cache =>
          if entry.shade = .gray then some readsRev.reverse
          else traverseAdmFast hash observed fuel cache rest readsRev
      | none =>
        let source := observed key
        let readsRev := key :: readsRev
        match readObject hash reference source with
        | .error _ =>
          match source with
          | .missing =>
            match reference with
            | .blob _ => traverseAdmFast hash observed fuel cache rest readsRev
            | .record _ => none
          | _ => some readsRev.reverse
        | .ok value =>
          match source with
          | .bytes bytes =>
            match fuel with
            | 0 => some readsRev.reverse
            | remaining + 1 =>
              traverseAdmFast hash observed remaining (cache.push key bytes)
                ((valueEdges value).map VisitTask.enter ++ .finish key :: rest) readsRev
          | _ => some readsRev.reverse
termination_by (fuel, tasks.length)
decreasing_by all_goals simp_wf; omega

def visitAdmFast (hash : Hash) (observed : ObjectObservations) (references : List ObjectRef) :
    Option (List ObjectKey) :=
  traverseAdmFast hash observed addressKeyBudget {} (references.map VisitTask.enter) []

/-- The indexed analysis walk computes `traverseAdm`'s exact result. -/
theorem traverseAdmFast_spec (hash : Hash) (observed : ObjectObservations) (fuel : Nat)
    (cache : ReadCache) (tasks : List VisitTask) (readsRev : List ObjectKey)
    (fast : FastCache) (rep : fast.Represents hash cache) :
    traverseAdmFast hash observed fuel fast tasks readsRev =
      traverseAdm hash observed fuel cache tasks readsRev := by
  match tasks with
  | [] =>
    unfold traverseAdm traverseAdmFast
    rfl
  | .finish key :: rest =>
    unfold traverseAdm traverseAdmFast
    exact traverseAdmFast_spec hash observed fuel (Fvapi.Store.blacken cache key) rest readsRev
      (fast.blacken key) (FastCache.blacken_represents rep key)
  | .enter reference :: rest =>
    unfold traverseAdm traverseAdmFast
    by_cases valid : reference.Valid
    · simp only [valid, not_true_eq_false, ↓reduceIte, FastCache.find?_eq rep]
      rcases hc : cached cache (objectKey reference) with _ | entry
      · rcases hr : readObject hash reference (observed (objectKey reference)) with error | value
        · rcases hs : observed (objectKey reference) with _ | _ | _ | bytes
          · cases reference with
            | blob r =>
              exact traverseAdmFast_spec hash observed fuel cache rest
                (objectKey (.blob r) :: readsRev) fast rep
            | record r => rfl
          all_goals rfl
        · rcases hs : observed (objectKey reference) with _ | _ | _ | bytes
          · rfl
          · rfl
          · rfl
          · match fuel with
            | 0 => rfl
            | remaining + 1 =>
              exact traverseAdmFast_spec hash observed remaining
                (cache ++ [⟨objectKey reference, bytes, .gray⟩])
                ((valueEdges value).map VisitTask.enter ++ .finish (objectKey reference) :: rest)
                (objectKey reference :: readsRev) (fast.push (objectKey reference) bytes)
                (FastCache.push_represents rep hc bytes)
      · rcases hr : readObject hash reference (.bytes entry.bytes) with error | value
        · simp [(rep.recheck hc).1 error hr, hr]
        · obtain ⟨next, again, kept⟩ := (rep.recheck hc).2 value hr
          by_cases gray : entry.shade = .gray
          · simp [again, hr, gray]
          · simp only [again, hr, gray, ↓reduceIte]
            exact traverseAdmFast_spec hash observed fuel cache rest readsRev next kept
    · simp [valid]
termination_by (fuel, tasks.length)
decreasing_by all_goals simp_wf; omega

@[csimp] theorem visitAdm_eq_fast : @visitAdm = @visitAdmFast := by
  funext hash observed references
  unfold visitAdm visitAdmFast
  exact (traverseAdmFast_spec hash observed addressKeyBudget [] _ [] {}
    FastCache.represents_empty).symm

end Fvapi.Store
