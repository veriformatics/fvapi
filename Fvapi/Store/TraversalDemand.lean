import Fvapi.Store.Known
import Fvapi.Store.TraversalFast

namespace Fvapi.Store

/-- `traverseFast`'s arguments at one `.enter` task, frozen until its object is acquired, + what
the walk keeps of each cache entry, by position. -/
structure TraversalState where
  fuel : Nat
  cache : FastCache
  kept : Array (Option Known)
  tasks : List VisitTask
  readsRev : List ObjectKey

instance : Repr TraversalState where
  reprPrec state precedence := reprPrec state.readsRev.length precedence

inductive TraversalStep where
  | done (result : Except ReadError FastCache × List ObjectKey) (kept : Array (Option Known))
  | need (key : ObjectKey) (state : TraversalState)

/-- `recheck` that decodes no kept record again. -/
def FastCache.recheckKept (cache : FastCache) (kept : Array (Option Known)) (hash : Hash)
    (reference : ObjectRef) (bytes : Bytes) : Except ReadError FastCache :=
  let key := objectKey reference
  if cache.checked[key]? = some reference then .ok cache
  else if Known.accepts (cache.index[key]?.bind fun position => (kept[position]?).join) hash
      reference bytes then
    let ⟨entries, index, shades, checked⟩ := cache
    .ok ⟨entries, index, shades, checked.insert key reference⟩
  else cache.recheck hash reference bytes

/-- `traverseFast` up to its next read of an object `acquired` lacks; `.need` = the exact state
at that `.enter` task, read not yet performed. The model's startup re-ran the whole closure
visit (+ reconstruct) once per acquired object ⇒ O(m²) decodes per open. -/
def traverseUntil (hash : Hash) (acquired : ObjectKey → Option SourceRead) (fuel : Nat)
    (cache : FastCache) (kept : Array (Option Known)) (tasks : List VisitTask)
    (readsRev : List ObjectKey) : TraversalStep :=
  match tasks with
  | [] => .done (.ok cache, readsRev.reverse) kept
  | .finish key :: rest =>
    traverseUntil hash acquired fuel (cache.blacken key) kept rest readsRev
  | .enter reference :: rest =>
    if ¬ reference.Valid then .done (.error (.corrupt .reference), readsRev.reverse) kept
    else
      let key := objectKey reference
      match cache.find? key with
      | some entry =>
        match cache.recheckKept kept hash reference entry.bytes with
        | .error error => .done (.error error, readsRev.reverse) kept
        | .ok cache =>
          if entry.shade = .gray then .done (.error (.corrupt .graph), readsRev.reverse) kept
          else traverseUntil hash acquired fuel cache kept rest readsRev
      | none =>
        match acquired key with
        | none => .need key ⟨fuel, cache, kept, .enter reference :: rest, readsRev⟩
        | some source =>
          let readsRev := key :: readsRev
          match readKept hash reference source with
          | .error error => .done (.error error, readsRev.reverse) kept
          | .ok (value, record) =>
            match source with
            | .bytes bytes =>
              match fuel with
              | 0 => .done (.error (.corrupt .graph), readsRev.reverse) kept
              | remaining + 1 =>
                traverseUntil hash acquired remaining (cache.push key bytes) (kept.push record)
                  ((valueEdges value).map VisitTask.enter ++ .finish key :: rest) readsRev
            | _ => .done (.error (.corrupt .graph), readsRev.reverse) kept
termination_by (fuel, tasks.length)
decreasing_by all_goals simp_wf; omega

end Fvapi.Store
