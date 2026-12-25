import Fvapi.Store.Objects

namespace Fvapi.Store

inductive VisitTask where
  | enter (reference : ObjectRef)
  | finish (key : ObjectKey)

/-- Two namespaces ×256^64 byte spellings; only a fresh valid key consumes this budget. -/
def addressKeyBudget : Nat := 2 ^ 513 + 1

def traverse (hash : Hash) (observed : ObjectObservations) (fuel : Nat)
    (cache : ReadCache) (tasks : List VisitTask) (readsRev : List ObjectKey) :
    Except ReadError ReadCache × List ObjectKey :=
  match tasks with
  | [] => (.ok cache, readsRev.reverse)
  | .finish key :: rest => traverse hash observed fuel (blacken cache key) rest readsRev
  | .enter reference :: rest =>
    if ¬ reference.Valid then (.error (.corrupt .reference), readsRev.reverse)
    else
      let key := objectKey reference
      match cached cache key with
      | some entry =>
        match readObject hash reference (.bytes entry.bytes) with
        | .error error => (.error error, readsRev.reverse)
        | .ok _ =>
          if entry.shade = .gray then (.error (.corrupt .graph), readsRev.reverse)
          else traverse hash observed fuel cache rest readsRev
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
              traverse hash observed remaining (cache ++ [⟨key, bytes, .gray⟩])
                ((valueEdges value).map VisitTask.enter ++ .finish key :: rest) readsRev
          | _ => (.error (.corrupt .graph), readsRev.reverse)
termination_by (fuel, tasks.length)
decreasing_by all_goals simp_wf; omega

/-- Canonical DFS; reuse rechecks the edge's own kind/length before gray-cycle classification. -/
def visitList (hash : Hash) (observed : ObjectObservations) (cache : ReadCache)
    (references : List ObjectRef) : Except ReadError ReadCache × List ObjectKey :=
  traverse hash observed addressKeyBudget cache (references.map VisitTask.enter) []

def visit (hash : Hash) (observed : ObjectObservations) (cache : ReadCache)
    (reference : ObjectRef) : Except ReadError (ReadCache × ObjectValue) × List ObjectKey :=
  let (result, reads) := visitList hash observed cache [reference]
  match result with
  | .error error => (.error error, reads)
  | .ok final =>
    match cached final (objectKey reference) with
    | none => (.error (.corrupt .graph), reads)
    | some entry =>
      ((readObject hash reference (.bytes entry.bytes)).map (fun value => (final, value)), reads)

end Fvapi.Store
