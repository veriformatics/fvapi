import Fvapi.Store.TraversalFast

namespace Fvapi.Store

/-- `traverseFast`'s arguments at one `.enter` task, frozen until its object is acquired. -/
structure TraversalState where
  fuel : Nat
  cache : FastCache
  tasks : List VisitTask
  readsRev : List ObjectKey

instance : Repr TraversalState where
  reprPrec state precedence := reprPrec state.readsRev.length precedence

inductive TraversalStep where
  | done (result : Except ReadError FastCache × List ObjectKey)
  | need (key : ObjectKey) (state : TraversalState)

/-- `traverseFast` up to its next read of an object `acquired` lacks; `.need` = the exact state
at that `.enter` task, read not yet performed. The model's startup re-ran the whole closure
visit (+ reconstruct) once per acquired object ⇒ O(m²) decodes per open. -/
def traverseUntil (hash : Hash) (acquired : ObjectKey → Option SourceRead) (fuel : Nat)
    (cache : FastCache) (tasks : List VisitTask) (readsRev : List ObjectKey) : TraversalStep :=
  match tasks with
  | [] => .done (.ok cache, readsRev.reverse)
  | .finish key :: rest => traverseUntil hash acquired fuel (cache.blacken key) rest readsRev
  | .enter reference :: rest =>
    if ¬ reference.Valid then .done (.error (.corrupt .reference), readsRev.reverse)
    else
      let key := objectKey reference
      match cache.find? key with
      | some entry =>
        match readObject hash reference (.bytes entry.bytes) with
        | .error error => .done (.error error, readsRev.reverse)
        | .ok _ =>
          if entry.shade = .gray then .done (.error (.corrupt .graph), readsRev.reverse)
          else traverseUntil hash acquired fuel cache rest readsRev
      | none =>
        match acquired key with
        | none => .need key ⟨fuel, cache, .enter reference :: rest, readsRev⟩
        | some source =>
          let readsRev := key :: readsRev
          match readObject hash reference source with
          | .error error => .done (.error error, readsRev.reverse)
          | .ok value =>
            match source with
            | .bytes bytes =>
              match fuel with
              | 0 => .done (.error (.corrupt .graph), readsRev.reverse)
              | remaining + 1 =>
                traverseUntil hash acquired remaining (cache.push key bytes)
                  ((valueEdges value).map VisitTask.enter ++ .finish key :: rest) readsRev
            | _ => .done (.error (.corrupt .graph), readsRev.reverse)
termination_by (fuel, tasks.length)
decreasing_by all_goals simp_wf; omega

/-- `acquired` is a partial view of `observed`. -/
def Agrees (acquired : ObjectKey → Option SourceRead) (observed : ObjectObservations) : Prop :=
  ∀ key source, acquired key = some source → observed key = source

/-- A finished run is `target`; a suspension keeps it: `traverseFast` from the frozen state
under any agreeing `observed` reaches the same `target`. -/
def TraversalStep.Sound (hash : Hash) (acquired : ObjectKey → Option SourceRead)
    (observed : ObjectObservations) (target : Except ReadError FastCache × List ObjectKey) :
    TraversalStep → Prop
  | .done result => result = target
  | .need key state => acquired key = none ∧
      traverseFast hash observed state.fuel state.cache state.tasks state.readsRev = target

theorem traverseUntil_sound (hash : Hash) (acquired : ObjectKey → Option SourceRead)
    (observed : ObjectObservations) (agree : Agrees acquired observed) (fuel : Nat)
    (cache : FastCache) (tasks : List VisitTask) (readsRev : List ObjectKey) :
    (traverseUntil hash acquired fuel cache tasks readsRev).Sound hash acquired observed
      (traverseFast hash observed fuel cache tasks readsRev) := by
  match tasks with
  | [] =>
    unfold traverseUntil
    rw [traverseFast]
    rfl
  | .finish key :: rest =>
    unfold traverseUntil
    rw [traverseFast]
    exact traverseUntil_sound hash acquired observed agree fuel (cache.blacken key) rest readsRev
  | .enter reference :: rest =>
    by_cases valid : reference.Valid
    · cases hc : cache.find? (objectKey reference) with
      | some entry =>
        unfold traverseUntil
        rw [traverseFast]
        simp only [valid, not_true_eq_false, ↓reduceIte, hc]
        cases readObject hash reference (.bytes entry.bytes) with
        | error => rfl
        | ok _ =>
          dsimp only
          by_cases gray : entry.shade = .gray
          · simp only [gray, ↓reduceIte]
            rfl
          · simp only [gray, ↓reduceIte]
            exact traverseUntil_sound hash acquired observed agree fuel cache rest readsRev
      | none =>
        cases ha : acquired (objectKey reference) with
        | none =>
          unfold traverseUntil
          simp only [valid, not_true_eq_false, ↓reduceIte, hc, ha]
          exact ⟨ha, rfl⟩
        | some source =>
          have same := agree _ _ ha
          unfold traverseUntil
          rw [traverseFast]
          simp only [valid, not_true_eq_false, ↓reduceIte, hc, ha]
          rw [same]
          cases readObject hash reference source with
          | error => rfl
          | ok value =>
            dsimp only
            cases source with
            | bytes bytes =>
              match fuel with
              | 0 => rfl
              | remaining + 1 =>
                exact traverseUntil_sound hash acquired observed agree remaining
                  (cache.push (objectKey reference) bytes) ((valueEdges value).map
                    VisitTask.enter ++ .finish (objectKey reference) :: rest)
                  (objectKey reference :: readsRev)
            | missing => rfl
            | wrongNode => rfl
            | io => rfl
    · unfold traverseUntil
      rw [traverseFast]
      simp only [valid, not_false_eq_true, ↓reduceIte]
      rfl
termination_by (fuel, tasks.length)
decreasing_by all_goals simp_wf; omega

end Fvapi.Store
