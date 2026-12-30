import FvapiProof.Store.AdmissionWalk
import Fvapi.Store.DevBudget
import FvapiRef.Store.TraversalRoom

/-! Store walks SW-N8 (`docs/contracts/U4A-storewalk.md` `| SW-N8 |`): the charges under the cut
= the frozen charges. `traverseRoom_spec` / `traverseAdmRoom_spec`: a walk under the cut = the
frozen walk (F: its status + reads; A: its verdict + reads) with `Room.fold` over its new reads
(the reads accumulator laws `traverseFast_reads`, `traverseAdmFast_reads`). `fold_none`: a cut
names `left + 1` distinct unreported keys of the folded list. `dedup_eraseDups`: the keyed
first-occurrence dedup = `List.eraseDups`.
`chargedBytesCut_some` / `_none`, `chargedExceeds_eq`: F under the cut = the frozen F, a cut ⇒
`limit < F`. `admissionBytesCut_some` / `_none`: A under the cut = the frozen A, a cut ⇒ the
frozen A is uncertified or exceeds `limit`. `admWalk` (proof-only) keeps the frozen A walk's reads
on every exit; `traverseAdmTrace_exact`: the shipped A walk's verdict, cut decision, final room and
report trace on every completed exit, certified or not, = `admWalk`'s (the trace newest first: its
reverse = the start's reads then `admWalk`'s; consultant-75 G3);
`traverseAdmRoom_exact`: the guard's view (the reads on a certified exit alone, as frozen). The
walk equalities and the site bridges (`chargedExceeds_eq`,
`admission_retained`, `enqueue_retained`) take no premise; the `_some` / `_none` lemmas are
conditional on their fit / cut equation alone. -/
namespace FvapiProof.Store.N8Cut

open Fvapi.Store Fvapi.Store.DevBudget

variable {hash : Fvapi.Store.Hash}

/-! ### The cut fold -/

theorem fold_cons (room : Room) (key : ObjectKey) (keys : List ObjectKey) :
    room.fold (key :: keys) = (room.step key).bind fun next => next.fold keys := by
  unfold Room.fold
  rw [List.foldlM_cons]
  rfl

theorem fold_append (room : Room) (first second : List ObjectKey) :
    room.fold (first ++ second) = (room.fold first).bind fun next => next.fold second := by
  unfold Room.fold
  rw [List.foldlM_append]
  rfl

/-- A cut names `left + 1` pairwise distinct keys of the list that were not reported before. -/
theorem fold_none : ∀ (keys : List ObjectKey) (room : Room), room.fold keys = none →
    ∃ fresh : List ObjectKey, fresh.Nodup ∧ fresh.length = room.left + 1 ∧
      ∀ key ∈ fresh, key ∈ keys ∧ room.seen.contains key = false
  | [], room, cut => by simp [Room.fold] at cut
  | key :: rest, room, cut => by
    rw [fold_cons] at cut
    by_cases reported : room.seen.contains key = true
    · have same : room.step key = some room := by simp [Room.step, reported]
      rw [same] at cut
      obtain ⟨fresh, nodup, length, members⟩ := fold_none rest room cut
      exact ⟨fresh, nodup, length, fun k member =>
        ⟨List.mem_cons_of_mem _ (members k member).1, (members k member).2⟩⟩
    · have absent : room.seen.contains key = false := by simpa using reported
      rcases hleft : room.left with _ | left
      · exact ⟨[key], by simp, by simp, fun k member => by
          rw [List.mem_singleton.mp member]
          exact ⟨List.mem_cons_self, absent⟩⟩
      · have stepped : room.step key = some ⟨room.seen.insert key, left⟩ := by
          simp [Room.step, absent, hleft]
        rw [stepped] at cut
        obtain ⟨fresh, nodup, length, members⟩ := fold_none rest ⟨room.seen.insert key, left⟩ cut
        have others : ∀ k ∈ fresh, k ≠ key ∧ room.seen.contains k = false := fun k member => by
          have inserted : (room.seen.insert key).contains k = false := (members k member).2
          rw [Std.HashSet.contains_insert, Bool.or_eq_false_iff] at inserted
          exact ⟨fun same => by simp [same] at inserted, inserted.2⟩
        refine ⟨key :: fresh, List.nodup_cons.mpr ⟨fun member => (others key member).1 rfl,
          nodup⟩, by simp [length], fun k member => ?_⟩
        rcases List.mem_cons.mp member with rfl | inside
        · exact ⟨List.mem_cons_self, absent⟩
        · exact ⟨List.mem_cons_of_mem _ (members k inside).1, (others k inside).2⟩

/-! ### The reads accumulator -/

/-- A walk's read list = its start's reads, then the reads of the same walk from none. -/
theorem traverseFast_reads (hash : Hash) (observed : ObjectObservations) (fuel : Nat)
    (cache : FastCache) (tasks : List VisitTask) (readsRev : List ObjectKey) :
    (traverseFast hash observed fuel cache tasks readsRev).2 =
      readsRev.reverse ++ (traverseFast hash observed fuel cache tasks []).2 := by
  match tasks with
  | [] =>
    unfold traverseFast
    simp
  | .finish key :: rest =>
    unfold traverseFast
    exact traverseFast_reads hash observed fuel (cache.blacken key) rest readsRev
  | .enter reference :: rest =>
    unfold traverseFast
    by_cases valid : reference.Valid
    · simp only [valid, not_true_eq_false, ↓reduceIte]
      rcases hc : cache.find? (objectKey reference) with _ | entry
      · rcases hr : readObject hash reference (observed (objectKey reference)) with error | value
        · simp
        · rcases hs : observed (objectKey reference) with _ | _ | _ | bytes
          · simp
          · simp
          · simp
          · match fuel with
            | 0 => simp
            | remaining + 1 =>
              show (traverseFast hash observed remaining (cache.push (objectKey reference) bytes)
                  ((valueEdges value).map VisitTask.enter ++ .finish (objectKey reference) :: rest)
                  (objectKey reference :: readsRev)).2 =
                readsRev.reverse ++ (traverseFast hash observed remaining
                  (cache.push (objectKey reference) bytes)
                  ((valueEdges value).map VisitTask.enter ++ .finish (objectKey reference) :: rest)
                  [objectKey reference]).2
              rw [traverseFast_reads hash observed remaining _ _ (objectKey reference :: readsRev),
                traverseFast_reads hash observed remaining _ _ [objectKey reference]]
              simp
      · rcases hr : cache.recheck hash reference entry.bytes with error | next
        · simp [hr]
        · by_cases gray : entry.shade = .gray
          · simp [hr, gray]
          · simp only [hr, gray, ↓reduceIte]
            exact traverseFast_reads hash observed fuel next rest readsRev
    · simp [valid]
termination_by (fuel, tasks.length)
decreasing_by all_goals simp_wf; omega

/-- The admission walk's result = its start's reads before the result of the same walk from
none. -/
theorem traverseAdmFast_reads (hash : Hash) (observed : ObjectObservations) (fuel : Nat)
    (cache : FastCache) (tasks : List VisitTask) (readsRev : List ObjectKey) :
    traverseAdmFast hash observed fuel cache tasks readsRev =
      (traverseAdmFast hash observed fuel cache tasks []).map (readsRev.reverse ++ ·) := by
  match tasks with
  | [] =>
    unfold traverseAdmFast
    simp
  | .finish key :: rest =>
    unfold traverseAdmFast
    exact traverseAdmFast_reads hash observed fuel (cache.blacken key) rest readsRev
  | .enter reference :: rest =>
    unfold traverseAdmFast
    by_cases valid : reference.Valid
    · simp only [valid, not_true_eq_false, ↓reduceIte]
      rcases hc : cache.find? (objectKey reference) with _ | entry
      · rcases hr : readObject hash reference (observed (objectKey reference)) with error | value
        · rcases hs : observed (objectKey reference) with _ | _ | _ | bytes
          · cases reference with
            | blob r =>
              show traverseAdmFast hash observed fuel cache rest
                  (objectKey (.blob r) :: readsRev) =
                (traverseAdmFast hash observed fuel cache rest [objectKey (.blob r)]).map
                  (readsRev.reverse ++ ·)
              rw [traverseAdmFast_reads hash observed fuel cache rest
                  (objectKey (.blob r) :: readsRev),
                traverseAdmFast_reads hash observed fuel cache rest [objectKey (.blob r)]]
              cases traverseAdmFast hash observed fuel cache rest [] <;> simp
            | record r => simp
          all_goals simp
        · rcases hs : observed (objectKey reference) with _ | _ | _ | bytes
          · simp
          · simp
          · simp
          · match fuel with
            | 0 => simp
            | remaining + 1 =>
              show traverseAdmFast hash observed remaining
                  (cache.push (objectKey reference) bytes)
                  ((valueEdges value).map VisitTask.enter ++ .finish (objectKey reference) :: rest)
                  (objectKey reference :: readsRev) =
                (traverseAdmFast hash observed remaining (cache.push (objectKey reference) bytes)
                  ((valueEdges value).map VisitTask.enter ++ .finish (objectKey reference) :: rest)
                  [objectKey reference]).map (readsRev.reverse ++ ·)
              rw [traverseAdmFast_reads hash observed remaining _ _
                  (objectKey reference :: readsRev),
                traverseAdmFast_reads hash observed remaining _ _ [objectKey reference]]
              cases traverseAdmFast hash observed remaining
                (cache.push (objectKey reference) bytes)
                ((valueEdges value).map VisitTask.enter ++ .finish (objectKey reference) :: rest)
                [] <;> simp
      · rcases hr : cache.recheck hash reference entry.bytes with error | next
        · simp [hr]
        · by_cases gray : entry.shade = .gray
          · simp [hr, gray]
          · simp only [hr, gray, ↓reduceIte]
            exact traverseAdmFast_reads hash observed fuel next rest readsRev
    · simp [valid]
termination_by (fuel, tasks.length)
decreasing_by all_goals simp_wf; omega

/-! ### The walks under the cut -/

/-- The F walk under the cut = the frozen walk's status (cache dropped) + reads, the cut folded
over its new reads. -/
theorem traverseRoom_spec (hash : Hash) (observed : ObjectObservations) (fuel : Nat)
    (cache : FastCache) (tasks : List VisitTask) (readsRev : List ObjectKey) (room : Room) :
    traverseRoom hash observed fuel cache tasks readsRev room =
      (room.fold (traverseFast hash observed fuel cache tasks []).2).map fun left =>
        ((traverseFast hash observed fuel cache tasks readsRev).1.map fun _ => (),
          readsRev.reverse ++ (traverseFast hash observed fuel cache tasks []).2, left) := by
  match tasks with
  | [] =>
    unfold traverseRoom traverseFast
    simp [Room.fold, Except.map]
  | .finish key :: rest =>
    unfold traverseRoom traverseFast
    exact traverseRoom_spec hash observed fuel (cache.blacken key) rest readsRev room
  | .enter reference :: rest =>
    unfold traverseRoom traverseFast
    by_cases valid : reference.Valid
    · simp only [valid, not_true_eq_false, ↓reduceIte]
      rcases hc : cache.find? (objectKey reference) with _ | entry
      · rcases hr : readObject hash reference (observed (objectKey reference)) with error | value
        · rcases hstep : room.step (objectKey reference) with _ | next <;>
            simp [hstep, Room.fold, Except.map]
        · rcases hs : observed (objectKey reference) with _ | _ | _ | bytes
          · rcases hstep : room.step (objectKey reference) with _ | next <;>
              simp [hstep, Room.fold, Except.map]
          · rcases hstep : room.step (objectKey reference) with _ | next <;>
              simp [hstep, Room.fold, Except.map]
          · rcases hstep : room.step (objectKey reference) with _ | next <;>
              simp [hstep, Room.fold, Except.map]
          · match fuel with
            | 0 =>
              rcases hstep : room.step (objectKey reference) with _ | next <;>
                simp [hstep, Room.fold, Except.map]
            | remaining + 1 =>
              have reads := traverseFast_reads hash observed remaining
                (cache.push (objectKey reference) bytes)
                ((valueEdges value).map VisitTask.enter ++ .finish (objectKey reference) :: rest)
                [objectKey reference]
              rcases hstep : room.step (objectKey reference) with _ | next
              · show (none : Option (Except ReadError Unit × List ObjectKey × Room)) =
                  (room.fold (traverseFast hash observed remaining
                    (cache.push (objectKey reference) bytes)
                    ((valueEdges value).map VisitTask.enter ++
                      .finish (objectKey reference) :: rest)
                    [objectKey reference]).2).map _
                rw [reads]
                simp [fold_cons, hstep, Except.map]
              · show traverseRoom hash observed remaining (cache.push (objectKey reference) bytes)
                    ((valueEdges value).map VisitTask.enter ++
                      .finish (objectKey reference) :: rest)
                    (objectKey reference :: readsRev) next =
                  (room.fold (traverseFast hash observed remaining
                    (cache.push (objectKey reference) bytes)
                    ((valueEdges value).map VisitTask.enter ++
                      .finish (objectKey reference) :: rest)
                    [objectKey reference]).2).map fun left =>
                      ((traverseFast hash observed remaining
                        (cache.push (objectKey reference) bytes)
                        ((valueEdges value).map VisitTask.enter ++
                          .finish (objectKey reference) :: rest)
                        (objectKey reference :: readsRev)).1.map fun _ => (),
                      readsRev.reverse ++ (traverseFast hash observed remaining
                        (cache.push (objectKey reference) bytes)
                        ((valueEdges value).map VisitTask.enter ++
                          .finish (objectKey reference) :: rest)
                        [objectKey reference]).2, left)
                rw [traverseRoom_spec hash observed remaining _ _
                  (objectKey reference :: readsRev) next, reads]
                simp [fold_cons, hstep, Except.map]
      · rcases hr : cache.recheck hash reference entry.bytes with error | next
        · simp [hr, Room.fold, Except.map]
        · by_cases gray : entry.shade = .gray
          · simp [hr, gray, Room.fold, Except.map]
          · simp only [hr, gray, ↓reduceIte]
            exact traverseRoom_spec hash observed fuel next rest readsRev room
    · simp [valid, Room.fold, Except.map]
termination_by (fuel, tasks.length)
decreasing_by all_goals simp_wf; omega

/-! ### The A walk's reads on every exit (reviewer-47 G3) -/

/-- The frozen admission walk with its reads kept on every exit (proof-only): `(certified, reads)`;
an absent record = `(false, the reads up to and including its key)`. `traverseAdmFast` = its
projection (`admWalk_frozen`). -/
def admWalk (hash : Hash) (observed : ObjectObservations) (fuel : Nat) (cache : FastCache)
    (tasks : List VisitTask) (readsRev : List ObjectKey) : Bool × List ObjectKey :=
  match tasks with
  | [] => (true, readsRev.reverse)
  | .finish key :: rest => admWalk hash observed fuel (cache.blacken key) rest readsRev
  | .enter reference :: rest =>
    if ¬ reference.Valid then (true, readsRev.reverse)
    else
      let key := objectKey reference
      match cache.find? key with
      | some entry =>
        match cache.recheck hash reference entry.bytes with
        | .error _ => (true, readsRev.reverse)
        | .ok cache =>
          if entry.shade = .gray then (true, readsRev.reverse)
          else admWalk hash observed fuel cache rest readsRev
      | none =>
        let source := observed key
        let readsRev := key :: readsRev
        match readObject hash reference source with
        | .error _ =>
          match source with
          | .missing =>
            match reference with
            | .blob _ => admWalk hash observed fuel cache rest readsRev
            | .record _ => (false, readsRev.reverse)
          | _ => (true, readsRev.reverse)
        | .ok value =>
          match source with
          | .bytes bytes =>
            match fuel with
            | 0 => (true, readsRev.reverse)
            | remaining + 1 =>
              admWalk hash observed remaining (cache.push key bytes)
                ((valueEdges value).map VisitTask.enter ++ .finish key :: rest) readsRev
          | _ => (true, readsRev.reverse)
termination_by (fuel, tasks.length)
decreasing_by all_goals simp_wf; omega

/-- `traverseAdmFast` = `admWalk`'s reads on a certified exit, `none` on an absent record. -/
theorem admWalk_frozen (hash : Hash) (observed : ObjectObservations) (fuel : Nat)
    (cache : FastCache) (tasks : List VisitTask) (readsRev : List ObjectKey) :
    traverseAdmFast hash observed fuel cache tasks readsRev =
      if (admWalk hash observed fuel cache tasks readsRev).1 then
        some (admWalk hash observed fuel cache tasks readsRev).2 else none := by
  match tasks with
  | [] =>
    unfold traverseAdmFast admWalk
    simp
  | .finish key :: rest =>
    unfold traverseAdmFast admWalk
    exact admWalk_frozen hash observed fuel (cache.blacken key) rest readsRev
  | .enter reference :: rest =>
    unfold traverseAdmFast admWalk
    by_cases valid : reference.Valid
    · simp only [valid, not_true_eq_false, ↓reduceIte]
      rcases hc : cache.find? (objectKey reference) with _ | entry
      · rcases hr : readObject hash reference (observed (objectKey reference)) with error | value
        · rcases hs : observed (objectKey reference) with _ | _ | _ | bytes
          · cases reference with
            | blob r =>
              exact admWalk_frozen hash observed fuel cache rest (objectKey (.blob r) :: readsRev)
            | record r => simp
          all_goals simp
        · rcases hs : observed (objectKey reference) with _ | _ | _ | bytes
          · simp
          · simp
          · simp
          · match fuel with
            | 0 => simp
            | remaining + 1 =>
              exact admWalk_frozen hash observed remaining (cache.push (objectKey reference) bytes)
                ((valueEdges value).map VisitTask.enter ++ .finish (objectKey reference) :: rest)
                (objectKey reference :: readsRev)
      · rcases hr : cache.recheck hash reference entry.bytes with error | next
        · simp [hr]
        · by_cases gray : entry.shade = .gray
          · simp [hr, gray]
          · simp only [hr, gray, ↓reduceIte]
            exact admWalk_frozen hash observed fuel next rest readsRev
    · simp [valid]
termination_by (fuel, tasks.length)
decreasing_by all_goals simp_wf; omega

/-- `admWalk`'s accumulator law: the verdict ignores the start's reads; they lead the reads. -/
theorem admWalk_reads (hash : Hash) (observed : ObjectObservations) (fuel : Nat)
    (cache : FastCache) (tasks : List VisitTask) (readsRev : List ObjectKey) :
    admWalk hash observed fuel cache tasks readsRev =
      ((admWalk hash observed fuel cache tasks []).1,
        readsRev.reverse ++ (admWalk hash observed fuel cache tasks []).2) := by
  match tasks with
  | [] =>
    unfold admWalk
    simp
  | .finish key :: rest =>
    unfold admWalk
    exact admWalk_reads hash observed fuel (cache.blacken key) rest readsRev
  | .enter reference :: rest =>
    unfold admWalk
    by_cases valid : reference.Valid
    · simp only [valid, not_true_eq_false, ↓reduceIte]
      rcases hc : cache.find? (objectKey reference) with _ | entry
      · rcases hr : readObject hash reference (observed (objectKey reference)) with error | value
        · rcases hs : observed (objectKey reference) with _ | _ | _ | bytes
          · cases reference with
            | blob r =>
              show admWalk hash observed fuel cache rest (objectKey (.blob r) :: readsRev) =
                ((admWalk hash observed fuel cache rest [objectKey (.blob r)]).1,
                  readsRev.reverse ++
                    (admWalk hash observed fuel cache rest [objectKey (.blob r)]).2)
              rw [admWalk_reads hash observed fuel cache rest (objectKey (.blob r) :: readsRev),
                admWalk_reads hash observed fuel cache rest [objectKey (.blob r)]]
              simp
            | record r => simp
          all_goals simp
        · rcases hs : observed (objectKey reference) with _ | _ | _ | bytes
          · simp
          · simp
          · simp
          · match fuel with
            | 0 => simp
            | remaining + 1 =>
              show admWalk hash observed remaining (cache.push (objectKey reference) bytes)
                  ((valueEdges value).map VisitTask.enter ++ .finish (objectKey reference) :: rest)
                  (objectKey reference :: readsRev) =
                ((admWalk hash observed remaining (cache.push (objectKey reference) bytes)
                  ((valueEdges value).map VisitTask.enter ++ .finish (objectKey reference) :: rest)
                  [objectKey reference]).1,
                  readsRev.reverse ++ (admWalk hash observed remaining
                    (cache.push (objectKey reference) bytes)
                    ((valueEdges value).map VisitTask.enter ++
                      .finish (objectKey reference) :: rest) [objectKey reference]).2)
              rw [admWalk_reads hash observed remaining _ _ (objectKey reference :: readsRev),
                admWalk_reads hash observed remaining _ _ [objectKey reference]]
              simp
      · rcases hr : cache.recheck hash reference entry.bytes with error | next
        · simp [hr]
        · by_cases gray : entry.shade = .gray
          · simp [hr, gray]
          · simp only [hr, gray, ↓reduceIte]
            exact admWalk_reads hash observed fuel next rest readsRev
    · simp [valid]
termination_by (fuel, tasks.length)
decreasing_by all_goals simp_wf; omega

/-- The shipped A walk under the cut on EVERY exit = the frozen verdict (`admWalk`) with the cut
folded over the frozen walk's ordered reads: the cut decision and final room are the frozen DFS's,
and on every completed exit, certified or not, the returned report trace is newest first: its
reverse = the start's reads then `admWalk`'s, in order (consultant-75 G3: a fold cannot tell
`[k]` from `[k, k]`); a cut walk's frozen reads hold more distinct unreported keys than the room
(`fold_none`). -/
theorem traverseAdmTrace_exact (hash : Hash) (observed : ObjectObservations) (fuel : Nat)
    (cache : FastCache) (tasks : List VisitTask) (readsRev : List ObjectKey) (room : Room) :
    traverseAdmTrace hash observed fuel cache tasks readsRev room =
      (room.fold (admWalk hash observed fuel cache tasks []).2).map fun left =>
        ((admWalk hash observed fuel cache tasks []).1,
          (readsRev.reverse ++ (admWalk hash observed fuel cache tasks []).2).reverse, left) := by
  match tasks with
  | [] =>
    unfold traverseAdmTrace admWalk
    simp [Room.fold]
  | .finish key :: rest =>
    unfold traverseAdmTrace admWalk
    exact traverseAdmTrace_exact hash observed fuel (cache.blacken key) rest readsRev room
  | .enter reference :: rest =>
    unfold traverseAdmTrace admWalk
    by_cases valid : reference.Valid
    · simp only [valid, not_true_eq_false, ↓reduceIte]
      rcases hc : cache.find? (objectKey reference) with _ | entry
      · rcases hr : readObject hash reference (observed (objectKey reference)) with error | value
        · rcases hs : observed (objectKey reference) with _ | _ | _ | bytes
          · cases reference with
            | blob r =>
              have reads := admWalk_reads hash observed fuel cache rest [objectKey (.blob r)]
              rcases hstep : room.step (objectKey (.blob r)) with _ | next
              · simp [reads, fold_cons, hstep]
              · show traverseAdmTrace hash observed fuel cache rest
                    (objectKey (.blob r) :: readsRev) next = _
                rw [traverseAdmTrace_exact hash observed fuel cache rest
                  (objectKey (.blob r) :: readsRev) next, reads]
                simp [fold_cons, hstep]
            | record r =>
              rcases hstep : room.step (objectKey (.record r)) with _ | next <;>
                simp [hstep, Room.fold]
          all_goals
            rcases hstep : room.step (objectKey reference) with _ | next <;>
              simp [hstep, Room.fold]
        · rcases hs : observed (objectKey reference) with _ | _ | _ | bytes
          · rcases hstep : room.step (objectKey reference) with _ | next <;>
              simp [hstep, Room.fold]
          · rcases hstep : room.step (objectKey reference) with _ | next <;>
              simp [hstep, Room.fold]
          · rcases hstep : room.step (objectKey reference) with _ | next <;>
              simp [hstep, Room.fold]
          · match fuel with
            | 0 =>
              rcases hstep : room.step (objectKey reference) with _ | next <;>
                simp [hstep, Room.fold]
            | remaining + 1 =>
              have reads := admWalk_reads hash observed remaining
                (cache.push (objectKey reference) bytes)
                ((valueEdges value).map VisitTask.enter ++ .finish (objectKey reference) :: rest)
                [objectKey reference]
              rcases hstep : room.step (objectKey reference) with _ | next
              · simp [reads, fold_cons, hstep]
              · show traverseAdmTrace hash observed remaining
                    (cache.push (objectKey reference) bytes)
                    ((valueEdges value).map VisitTask.enter ++
                      .finish (objectKey reference) :: rest)
                    (objectKey reference :: readsRev) next =
                  (room.fold (admWalk hash observed remaining
                    (cache.push (objectKey reference) bytes)
                    ((valueEdges value).map VisitTask.enter ++
                      .finish (objectKey reference) :: rest) [objectKey reference]).2).map
                    fun left =>
                      ((admWalk hash observed remaining (cache.push (objectKey reference) bytes)
                          ((valueEdges value).map VisitTask.enter ++
                            .finish (objectKey reference) :: rest) [objectKey reference]).1,
                        (readsRev.reverse ++ (admWalk hash observed remaining
                          (cache.push (objectKey reference) bytes)
                          ((valueEdges value).map VisitTask.enter ++
                            .finish (objectKey reference) :: rest)
                          [objectKey reference]).2).reverse,
                        left)
                rw [traverseAdmTrace_exact hash observed remaining _ _
                  (objectKey reference :: readsRev) next, reads]
                simp [fold_cons, hstep]
      · rcases hr : cache.recheck hash reference entry.bytes with error | next
        · simp [hr, Room.fold]
        · by_cases gray : entry.shade = .gray
          · simp [hr, gray, Room.fold]
          · simp only [hr, gray, ↓reduceIte]
            exact traverseAdmTrace_exact hash observed fuel next rest readsRev room
    · simp [valid, Room.fold]
termination_by (fuel, tasks.length)
decreasing_by all_goals simp_wf; omega


/-- The guard's view (`traverseAdmRoom`, the trace projected) = the frozen verdict with the cut
folded over the frozen walk's ordered reads: a certified exit returns the start's reads then the
frozen reads, an uncertified exit `none` (as frozen). -/
theorem traverseAdmRoom_exact (hash : Hash) (observed : ObjectObservations) (fuel : Nat)
    (cache : FastCache) (tasks : List VisitTask) (readsRev : List ObjectKey) (room : Room) :
    traverseAdmRoom hash observed fuel cache tasks readsRev room =
      (room.fold (admWalk hash observed fuel cache tasks []).2).map fun left =>
        (if (admWalk hash observed fuel cache tasks []).1 then
          some (readsRev.reverse ++ (admWalk hash observed fuel cache tasks []).2) else none,
          left) := by
  unfold traverseAdmRoom
  rw [traverseAdmTrace_exact, Option.map_map]
  simp only [Function.comp_def, List.reverse_reverse]

/-- The A walk under the cut: on a certified frozen walk = its reads with the cut folded over
them; on an uncertified one (an absent record) = the cut or the same verdict. -/
theorem traverseAdmRoom_spec (hash : Hash) (observed : ObjectObservations) (fuel : Nat)
    (cache : FastCache) (tasks : List VisitTask) (readsRev : List ObjectKey) (room : Room) :
    (∀ news, traverseAdmFast hash observed fuel cache tasks [] = some news →
      traverseAdmRoom hash observed fuel cache tasks readsRev room =
        (room.fold news).map fun left => (some (readsRev.reverse ++ news), left)) ∧
    (traverseAdmFast hash observed fuel cache tasks [] = none →
      traverseAdmRoom hash observed fuel cache tasks readsRev room = none ∨
        ∃ left, traverseAdmRoom hash observed fuel cache tasks readsRev room =
          some (none, left)) := by
  rw [traverseAdmRoom_exact, admWalk_frozen]
  generalize admWalk hash observed fuel cache tasks [] = walk
  obtain ⟨certified, reads⟩ := walk
  cases certified with
  | true =>
    refine ⟨fun news found => ?_, fun absent => by simp at absent⟩
    have same : reads = news := by simpa using found
    subst same
    simp
  | false =>
    refine ⟨fun news found => by simp at found, fun _ => ?_⟩
    rcases hf : room.fold reads with _ | left
    · exact Or.inl (by simp)
    · exact Or.inr ⟨left, by simp⟩

/-! ### The keyed dedup = `eraseDups` -/

/-- `Cost.dedupStep`'s fold = `eraseDups`' loop from a list the set mirrors. -/
theorem dedup_loop : ∀ (keys reported : List ObjectKey) (set : Std.HashSet ObjectKey),
    (∀ k, set.contains k = true ↔ k ∈ reported) →
      (keys.foldl Cost.dedupStep (reported, set)).1.reverse =
        List.eraseDupsBy.loop (· == ·) keys reported
  | [], reported, _, _ => by simp [List.eraseDupsBy.loop]
  | key :: rest, reported, set, mirrors => by
    rw [List.foldl_cons]
    unfold List.eraseDupsBy.loop
    by_cases held : set.contains key = true
    · have any : reported.any (fun other => key == other) = true :=
        List.any_eq_true.mpr ⟨key, (mirrors key).mp held, by simp⟩
      have step : Cost.dedupStep (reported, set) key = (reported, set) := by
        simp [Cost.dedupStep, held]
      rw [step, any]
      exact dedup_loop rest reported set mirrors
    · have any : reported.any (fun other => key == other) = false := by
        rw [List.any_eq_false]
        intro other member same
        exact held ((mirrors key).mpr (eq_of_beq same ▸ member))
      have step : Cost.dedupStep (reported, set) key = (key :: reported, set.insert key) := by
        simp [Cost.dedupStep, held]
      rw [step, any]
      refine dedup_loop rest (key :: reported) (set.insert key) fun k => ?_
      rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, mirrors k, List.mem_cons]
      exact or_congr_left ⟨Eq.symm, Eq.symm⟩

theorem dedup_eraseDups (keys : List ObjectKey) :
    (keys.foldl Cost.dedupStep ([], {})).1.reverse = keys.eraseDups := by
  unfold List.eraseDups List.eraseDupsBy
  exact dedup_loop keys [] {} fun k => by simp

/-! ### F: one command, then the batch -/

/-- A command's raw reads: each root's own walk, in order (`keysOver` = their `eraseDups`). -/
def reads (hash : Hash) (observe : ObjectObservations) (command : Fvapi.Json.Value) :
    List ObjectKey :=
  (references command).flatMap fun reference => (visitList hash observe [] [reference]).2

theorem keysOver_reads (observe : ObjectObservations) (command : Fvapi.Json.Value) :
    keysOver hash observe command = (reads hash observe command).eraseDups := rfl

/-- `visitList`'s reads from an empty cache = the indexed walk's. -/
theorem visitList_reads (hash : Hash) (observed : ObjectObservations) (reference : ObjectRef) :
    (visitList hash observed [] [reference]).2 =
      (traverseFast hash observed addressKeyBudget {} [.enter reference] []).2 :=
  (traverseFast_spec hash observed addressKeyBudget [] [.enter reference] [] {}
    FastCache.represents_empty).1.symm

theorem keysOverRoom_go (observe : ObjectObservations) : ∀ (roots : List ObjectRef)
    (acc : List ObjectKey × Std.HashSet ObjectKey) (room : Room),
    keysOverRoom.go hash observe roots acc room =
      (room.fold (roots.flatMap fun reference =>
        (visitList hash observe [] [reference]).2)).map fun left =>
        (((roots.flatMap fun reference => (visitList hash observe [] [reference]).2).foldl
          Cost.dedupStep acc).1.reverse, left)
  | [], acc, room => by simp [keysOverRoom.go, Room.fold]
  | reference :: rest, acc, room => by
    unfold keysOverRoom.go
    rw [traverseRoom_spec, ← visitList_reads]
    simp only [List.flatMap_cons, fold_append, List.foldl_append, List.reverse_nil,
      List.nil_append]
    rcases hfold : room.fold (visitList hash observe [] [reference]).2 with _ | next
    · simp
    · simp [keysOverRoom_go observe rest _ next]

/-- A command under the cut = its frozen keys, the cut folded over its raw reads. -/
theorem keysOverRoom_spec (observe : ObjectObservations) (command : Fvapi.Json.Value)
    (room : Room) :
    keysOverRoom hash observe command room =
      (room.fold (reads hash observe command)).map fun left =>
        (keysOver hash observe command, left) := by
  unfold keysOverRoom
  rw [keysOverRoom_go, keysOver_reads, ← dedup_eraseDups]
  rfl

/-- A batch under the cut = its frozen per-command keys, the cut folded over every raw read. -/
theorem keysCut_spec (observe : ObjectObservations) : ∀ (commands : List Fvapi.Json.Value)
    (room : Room),
    keysCut hash observe commands room =
      (room.fold (commands.flatMap (reads hash observe))).map fun _ =>
        commands.map fun command => (command, keysOver hash observe command)
  | [], room => by simp [keysCut, Room.fold]
  | command :: rest, room => by
    unfold keysCut
    rw [keysOverRoom_spec]
    simp only [List.flatMap_cons, fold_append]
    rcases hfold : room.fold (reads hash observe command) with _ | next
    · simp
    · rcases hrest : next.fold (rest.flatMap (reads hash observe)) with _ | final <;>
        simp [hrest, keysCut_spec observe rest next]

/-- The frozen F's distinct keys (the batch union in first-occurrence order). -/
def batchKeys (hash : Hash) (observe : ObjectObservations) (commands : List Fvapi.Json.Value) :
    List ObjectKey :=
  ((((commands.map (commandCharge hash observe)).map (·.1)).flatten.foldl Cost.dedupStep
    ([], {})).1).reverse

theorem charged_ge (resident : ObjectKey → Bool) (observe : ObjectObservations)
    (frame : DevProtocol.Frame) (commands : List Fvapi.Json.Value) :
    128 * (batchKeys hash observe commands).length ≤
      chargedBytesBy hash resident observe frame commands :=
  Nat.le_add_left _ _

theorem mem_batchKeys (observe : ObjectObservations) (commands : List Fvapi.Json.Value)
    {key : ObjectKey} (member : key ∈ commands.flatMap (reads hash observe)) :
    key ∈ batchKeys hash observe commands := by
  obtain ⟨command, inBatch, inReads⟩ := List.mem_flatMap.mp member
  unfold batchKeys
  rw [(FvapiProof.Store.AdmissionWalk.dedup_reverse _).2 key]
  refine List.mem_flatten.mpr ⟨keysOver hash observe command, ?_, ?_⟩
  · exact List.mem_map.mpr ⟨commandCharge hash observe command, List.mem_map_of_mem inBatch, rfl⟩
  · rw [keysOver_reads]
    exact List.mem_eraseDups.mpr inReads

theorem chargedOf_frozen (resident : ObjectKey → Bool) (observe : ObjectObservations)
    (frame : DevProtocol.Frame) (commands : List Fvapi.Json.Value) :
    chargedOf resident observe frame ((commands.map fun command =>
        (command, keysOver hash observe command)).map fun pair =>
          commandChargeAt observe pair.1 pair.2) =
      chargedBytesBy hash resident observe frame commands := by
  rw [List.map_map]
  rfl

/-- SW-N8 F: a fit = the frozen charge. -/
theorem chargedBytesCut_some {limit : Nat} {resident : ObjectKey → Bool}
    {observe : ObjectObservations} {frame : DevProtocol.Frame}
    {commands : List Fvapi.Json.Value} {charged : Nat}
    (fit : chargedBytesCut hash limit resident observe frame commands = some charged) :
    charged = chargedBytesBy hash resident observe frame commands := by
  unfold chargedBytesCut at fit
  rw [keysCut_spec] at fit
  cases hfold : (⟨{}, limit / 128⟩ : Room).fold (commands.flatMap (reads hash observe)) with
  | none => simp [hfold] at fit
  | some left =>
    rw [hfold] at fit
    exact (Option.some.inj fit).symm.trans (chargedOf_frozen resident observe frame commands)

/-- SW-N8 F: a cut ⇒ the frozen charge exceeds the limit (more than `limit / 128` distinct
keys, 128 B each). -/
theorem chargedBytesCut_none {limit : Nat} {resident : ObjectKey → Bool}
    {observe : ObjectObservations} {frame : DevProtocol.Frame}
    {commands : List Fvapi.Json.Value}
    (cut : chargedBytesCut hash limit resident observe frame commands = none) :
    limit < chargedBytesBy hash resident observe frame commands := by
  unfold chargedBytesCut at cut
  rw [keysCut_spec] at cut
  cases hfold : (⟨{}, limit / 128⟩ : Room).fold (commands.flatMap (reads hash observe)) with
  | some left => simp [hfold] at cut
  | none =>
    obtain ⟨fresh, nodup, length, members⟩ := fold_none _ _ hfold
    have bound : fresh.length ≤ (batchKeys hash observe commands).length :=
      nodup.length_le_of_subset fun key member =>
        mem_batchKeys observe commands (members key member).1
    have charge := charged_ge (hash := hash) resident observe frame commands
    have size : fresh.length = limit / 128 + 1 := length
    omega

/-- SW-N8 F sites: the test under the cut = the frozen comparison. -/
theorem chargedExceeds_eq (limit : Nat) (resident : ObjectKey → Bool)
    (observe : ObjectObservations) (frame : DevProtocol.Frame)
    (commands : List Fvapi.Json.Value) :
    chargedExceeds hash limit resident observe frame commands =
      decide (limit < chargedBytesBy hash resident observe frame commands) := by
  unfold chargedExceeds
  cases hcut : chargedBytesCut hash limit resident observe frame commands with
  | none => simp [chargedBytesCut_none hcut]
  | some charged => simp [chargedBytesCut_some hcut]

/-! ### A: the command -/

/-- `visitAdm` = the indexed admission walk. -/
theorem visitAdm_fast (hash : Hash) (observed : ObjectObservations) (reference : ObjectRef) :
    visitAdm hash observed [reference] =
      traverseAdmFast hash observed addressKeyBudget {} [.enter reference] [] := by
  rw [visitAdm_eq_fast]
  rfl

theorem admissionKeysCut_go (view : ObjectObservations) : ∀ (roots : List ObjectRef)
    (acc : List ObjectKey × Std.HashSet ObjectKey) (room : Room),
    (∀ keys, admissionKeysCut.go hash view roots acc room = some keys →
      ∃ lists, roots.mapM (fun reference => visitAdm hash view [reference]) = some lists ∧
        keys = (lists.flatten.foldl Cost.dedupStep acc).1.reverse) ∧
    (admissionKeysCut.go hash view roots acc room = none →
      roots.mapM (fun reference => visitAdm hash view [reference]) = none ∨
        ∃ lists, roots.mapM (fun reference => visitAdm hash view [reference]) = some lists ∧
          room.fold lists.flatten = none)
  | [], acc, room => by
    refine ⟨fun keys found => ⟨[], rfl, ?_⟩, fun cut => ?_⟩
    · have same : some acc.1.reverse = some keys := found
      simpa using (Option.some.inj same).symm
    · have absurd : some acc.1.reverse = (none : Option (List ObjectKey)) := cut
      cases absurd
  | reference :: rest, acc, room => by
    have spec := traverseAdmRoom_spec hash view addressKeyBudget {} [.enter reference] [] room
    rw [← visitAdm_fast] at spec
    unfold admissionKeysCut.go
    rw [List.mapM_cons]
    rcases hroot : visitAdm hash view [reference] with _ | news
    · -- uncertified root: the cut or the same verdict, both `none`
      have verdict := spec.2 hroot
      refine ⟨fun keys found => ?_, fun _ => Or.inl (by simp)⟩
      rcases verdict with cut | ⟨left, absent⟩
      · simp [cut] at found
      · simp [absent] at found
    · have walked := spec.1 news hroot
      simp only [List.reverse_nil, List.nil_append] at walked
      rcases hfold : room.fold news with _ | next
      · -- the cut inside this root
        rw [hfold] at walked
        have cut : traverseAdmRoom hash view addressKeyBudget {} [.enter reference] [] room =
            none := walked
        refine ⟨fun keys found => by simp [cut] at found, fun _ => ?_⟩
        rcases hrest : rest.mapM (fun reference => visitAdm hash view [reference])
          with _ | lists
        · exact Or.inl (by simp)
        · exact Or.inr ⟨news :: lists, by simp, by simp [fold_append, hfold]⟩
      · rw [hfold] at walked
        have stepped : traverseAdmRoom hash view addressKeyBudget {} [.enter reference] []
            room = some (some news, next) := walked
        have ih := admissionKeysCut_go view rest (news.foldl Cost.dedupStep acc) next
        simp only [stepped]
        refine ⟨fun keys found => ?_, fun cut => ?_⟩
        · obtain ⟨lists, mapped, shape⟩ := ih.1 keys found
          exact ⟨news :: lists, by simp [mapped], by simp [shape, List.foldl_append]⟩
        · rcases ih.2 cut with absent | ⟨lists, mapped, folded⟩
          · exact Or.inl (by simp [absent])
          · exact Or.inr ⟨news :: lists, by simp [mapped], by simp [fold_append, hfold, folded]⟩

theorem admissionKeys_lists (view : ObjectObservations) (command : Fvapi.Json.Value) :
    admissionKeys hash view command =
      ((references command).mapM fun reference => visitAdm hash view [reference]).map
        fun lists => lists.flatten.eraseDups := rfl

/-- SW-N8 A keys: a fit = the frozen analysis keys. -/
theorem admissionKeysCut_some {view : ObjectObservations} {command : Fvapi.Json.Value}
    {room : Room} {keys : List ObjectKey}
    (fit : admissionKeysCut hash view command room = some keys) :
    admissionKeys hash view command = some keys := by
  obtain ⟨lists, mapped, shape⟩ := (admissionKeysCut_go view _ _ room).1 keys fit
  rw [admissionKeys_lists, mapped, shape, dedup_eraseDups]
  rfl

/-- SW-N8 A keys: a `none` = an uncertified frozen analysis, or one with more than
`limit / 128` distinct keys. -/
theorem admissionKeysCut_none {view : ObjectObservations} {command : Fvapi.Json.Value}
    {limit : Nat} (cut : admissionKeysCut hash view command ⟨{}, limit / 128⟩ = none) :
    admissionKeys hash view command = none ∨
      ∃ keys, admissionKeys hash view command = some keys ∧ limit < 128 * keys.length := by
  rcases (admissionKeysCut_go view _ _ _).2 cut with absent | ⟨lists, mapped, folded⟩
  · exact Or.inl (by rw [admissionKeys_lists, absent]; rfl)
  · refine Or.inr ⟨lists.flatten.eraseDups, by rw [admissionKeys_lists, mapped]; rfl, ?_⟩
    obtain ⟨fresh, nodup, length, members⟩ := fold_none _ _ folded
    have bound : fresh.length ≤ lists.flatten.eraseDups.length :=
      nodup.length_le_of_subset fun key member =>
        List.mem_eraseDups.mpr (members key member).1
    have size : fresh.length = limit / 128 + 1 := length
    omega

/-- The one map of claims = the fold that every absent blob made over them. -/
theorem assertedLengths_get (asserted : List ObjectRef) (key : ObjectKey) :
    (assertedLengths asserted).getD key 0 = assertedMax asserted key := by
  suffices ∀ lengths : Std.HashMap ObjectKey Nat,
      (asserted.foldl (fun lengths reference => lengths.insert (objectKey reference)
        (max (lengths.getD (objectKey reference) 0) reference.bytes)) lengths).getD key 0 =
      asserted.foldl (fun longest reference =>
        if objectKey reference == key then max longest reference.bytes else longest)
          (lengths.getD key 0) by
    have whole := this {}
    rw [Std.HashMap.getD_empty] at whole
    exact whole
  induction asserted with
  | nil => intro lengths; rfl
  | cons reference rest ih =>
    intro lengths
    rw [List.foldl_cons, List.foldl_cons, ih, Std.HashMap.getD_insert]
    by_cases same : objectKey reference = key <;> simp [same]

theorem admissionBytesBy_of (resident : ObjectKey → Bool) (view : ObjectObservations)
    (frame : DevProtocol.Frame) (command : Fvapi.Json.Value) :
    admissionBytesBy hash resident view frame command =
      (admissionKeys hash view command).map (admissionOf resident view frame command) := by
  unfold admissionBytesBy admissionOf
  simp only [assertedLengths_get]
  cases admissionKeys hash view command <;> rfl

theorem admissionOf_ge (resident : ObjectKey → Bool) (view : ObjectObservations)
    (frame : DevProtocol.Frame) (command : Fvapi.Json.Value) (keys : List ObjectKey) :
    128 * keys.length ≤ admissionOf resident view frame command keys :=
  Nat.le_add_left _ _

/-- SW-N8 A: a fit = the frozen charge. -/
theorem admissionBytesCut_some {limit : Nat} {resident : ObjectKey → Bool}
    {view : ObjectObservations} {frame : DevProtocol.Frame} {command : Fvapi.Json.Value}
    {charged : Nat}
    (fit : admissionBytesCut hash limit resident view frame command = some charged) :
    admissionBytesBy hash resident view frame command = some charged := by
  unfold admissionBytesCut at fit
  cases hkeys : admissionKeysCut hash view command ⟨{}, limit / 128⟩ with
  | none => simp [hkeys] at fit
  | some keys =>
    rw [hkeys] at fit
    rw [admissionBytesBy_of, admissionKeysCut_some hkeys]
    exact congrArg some (Option.some.inj fit)

/-- SW-N8 A: a `none` = the frozen charge is uncertified or exceeds the limit. -/
theorem admissionBytesCut_none {limit : Nat} {resident : ObjectKey → Bool}
    {view : ObjectObservations} {frame : DevProtocol.Frame} {command : Fvapi.Json.Value}
    (cut : admissionBytesCut hash limit resident view frame command = none) :
    admissionBytesBy hash resident view frame command = none ∨
      ∃ charged, admissionBytesBy hash resident view frame command = some charged ∧
        limit < charged := by
  unfold admissionBytesCut at cut
  cases hkeys : admissionKeysCut hash view command ⟨{}, limit / 128⟩ with
  | some keys => simp [hkeys] at cut
  | none =>
    rcases admissionKeysCut_none hkeys with absent | ⟨keys, found, over⟩
    · exact Or.inl (by rw [admissionBytesBy_of, absent]; rfl)
    · refine Or.inr ⟨admissionOf resident view frame command keys,
        by rw [admissionBytesBy_of, found]; rfl, ?_⟩
      have charge := admissionOf_ge resident view frame command keys
      omega

/-- SW-N8 enqueue site: the retained value under the cut = the frozen one, or both exceed the
limit (the ticket is refused alike: `enqueueTicket`'s `batch_retained_bytes` test). -/
theorem admission_retained (limit : Nat) (resident : ObjectKey → Bool)
    (view : ObjectObservations) (frame : DevProtocol.Frame) (command : Fvapi.Json.Value) :
    (admissionBytesCut hash limit resident view frame command).getD (limit + 1) =
        (admissionBytesBy hash resident view frame command).getD (limit + 1) ∨
      (limit < (admissionBytesCut hash limit resident view frame command).getD (limit + 1) ∧
        limit < (admissionBytesBy hash resident view frame command).getD (limit + 1)) := by
  cases hcut : admissionBytesCut hash limit resident view frame command with
  | some charged => exact Or.inl (by simp [admissionBytesCut_some hcut])
  | none =>
    rcases admissionBytesCut_none hcut with absent | ⟨charged, found, over⟩
    · exact Or.inl (by simp [absent])
    · exact Or.inr ⟨by simp, by simpa [found] using over⟩

/-! ### The enqueue site + a reachable cut -/

/-- `enqueueTicket` refuses every retained amount over `batchRetainedBytes` alike (its duplicate
test reads the id alone and runs first). -/
theorem enqueueTicket_over (limits : Limits) (queue : QueueState) (ticket : PendingTicket)
    {first second : Nat} (hfirst : limits.batchRetainedBytes < first)
    (hsecond : limits.batchRetainedBytes < second) :
    enqueueTicket limits queue { ticket with retained := first } =
      enqueueTicket limits queue { ticket with retained := second } := by
  unfold enqueueTicket
  by_cases dup : queue.contains ticket.id = true <;>
    simp [dup, hfirst, hsecond, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- The enqueue site under the cut = the frozen site: the ticket `DevRuntime.enqueue` hands to
`enqueueTicket` with the cut charge's `getD (limit + 1)` gives the frozen charge's result. -/
theorem enqueue_retained (limits : Limits) (queue : QueueState) (ticket : PendingTicket)
    (resident : ObjectKey → Bool) (view : ObjectObservations) (frame : DevProtocol.Frame)
    (command : Fvapi.Json.Value) :
    enqueueTicket limits queue
        { ticket with
          retained := (admissionBytesCut hash limits.batchRetainedBytes resident view
            frame command).getD
            (limits.batchRetainedBytes + 1) } =
      enqueueTicket limits queue
        { ticket with
          retained := (admissionBytesBy hash resident view frame command).getD
            (limits.batchRetainedBytes + 1) } := by
  rcases admission_retained limits.batchRetainedBytes resident view frame command with
    same | ⟨cutOver, frozenOver⟩
  · rw [same]
  · exact enqueueTicket_over limits queue ticket cutOver frozenOver

/-- The cut is reachable: with no room left, a walk stops (`none`) at its first valid
reference not yet reported, before reading it. -/
theorem traverseRoom_cut (hash : Hash) (observed : ObjectObservations) (fuel : Nat)
    (reference : ObjectRef) (rest : List VisitTask) (readsRev : List ObjectKey)
    (seen : Std.HashSet ObjectKey) (valid : reference.Valid)
    (fresh : seen.contains (objectKey reference) = false) :
    traverseRoom hash observed fuel {} (.enter reference :: rest) readsRev ⟨seen, 0⟩ = none := by
  unfold traverseRoom
  simp [valid, fresh, Room.step, FastCache.find?]

end FvapiProof.Store.N8Cut
