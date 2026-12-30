import Fvapi.Bundle.Types
import Std.Data.HashSet.Lemmas

/-! What unpacking does, step by step (contract `docs/contracts/U8-bundles.md` D2). The names of a
way are handed on one by one: no step has a text with a `/` in it. -/
namespace Fvapi.Bundle

def way (path : String) : List String := (path.toList.splitOn '/').map String.ofList

/-- The directories on a way below `base`, the outermost first. -/
def above (base : List String) : List String → List (List String)
  | [] | [_] => []
  | name :: rest => (base ++ [name]) :: above (base ++ [name]) rest

/-- Each once, in the order in which the files need them. -/
def directories (content : Content) : List (List String) :=
  (content.flatMap fun file => above [] (way file.path)).foldl
    (fun known way => if known.contains way then known else known ++ [way]) []

/-- `directories` with a table of those that it has: an archive of the largest size has room for
200,000 of them. -/
def directoriesSeen (content : Content) : List (List String) :=
  ((content.flatMap fun file => above [] (way file.path)).foldl
    (fun state way =>
      if state.1.contains way then state else (state.1.insert way, state.2.push way))
    ((∅ : Std.HashSet (List String)), (#[] : Array (List String)))).2.toList

theorem seen_eq (ways : List (List String)) : ∀ (seen : Std.HashSet (List String))
    (known : Array (List String)), (∀ way, seen.contains way = known.toList.contains way) →
      (ways.foldl (fun state way =>
        if state.1.contains way then state else (state.1.insert way, state.2.push way))
          (seen, known)).2.toList =
        ways.foldl (fun known way => if known.contains way then known else known ++ [way])
          known.toList := by
  induction ways with
  | nil => intro _ _ _; rfl
  | cons way ways next =>
    intro seen known same
    rw [List.foldl_cons, List.foldl_cons, ← same way]
    by_cases there : seen.contains way = true
    · rw [ite_eq_left there, ite_eq_left there]
      exact next seen known same
    · rw [ite_eq_right there, ite_eq_right there, ← Array.toList_push]
      refine next _ _ fun other => ?_
      rw [Std.HashSet.contains_insert, Array.toList_push, List.contains_append, same other,
        Bool.or_comm]
      congr 1
      rw [Bool.eq_iff_iff, beq_iff_eq, List.contains_iff_mem, List.mem_singleton]
      exact eq_comm

@[csimp] theorem directories_eq_seen : @directories = @directoriesSeen := by
  funext content
  exact (seen_eq _ ∅ #[] fun _ => by simp).symm

def plan (content : Content) : List Step :=
  (directories content).map .directory ++
    content.map fun file => .file (way file.path) file.bytes

end Fvapi.Bundle
