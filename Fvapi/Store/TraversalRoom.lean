import Fvapi.Store.TraversalAdm
import Std.Data.HashSet

/-! Store walks SW-N8 (`docs/contracts/U4A-storewalk.md` `| SW-N8 |`): the admission analysis
walks under a cut. `Room` = the keys reported so far + the distinct keys still allowed;
`traverseRoom` / `traverseAdmRoom` = `traverseFast` / `traverseAdmFast` (the same validity test,
cache, gray state, fuel, stop scope and read order) that take one unit of room at each newly
reported key and stop before reading the first key past it (`none`).
`FvapiProof.Store.N8Cut`: a walk that is not cut returns the frozen walk's status (F, the cache
dropped) + reads; the A walk (`traverseAdmTrace`) returns the frozen verdict + its report trace,
newest first, on every completed exit, certified or not (its reverse = the start's reads then the
proof-only `admWalk`'s), and its guard
view `traverseAdmRoom` the reads on a certified exit alone (as frozen); a cut walk's frozen reads
hold more distinct unreported keys than the room. -/
namespace Fvapi.Store

/-- The cut state: the keys reported so far, the distinct keys still allowed. -/
structure Room where
  seen : Std.HashSet ObjectKey
  left : Nat

/-- One reported key: a reported key is free; a new one takes one unit; none left = the cut. -/
def Room.step (room : Room) (key : ObjectKey) : Option Room :=
  if room.seen.contains key then some room
  else match room.left with
    | 0 => none
    | left + 1 => some ⟨room.seen.insert key, left⟩

/-- The cut folded over a read list (the walks' specification). -/
def Room.fold (room : Room) (keys : List ObjectKey) : Option Room :=
  keys.foldlM Room.step room

/-- `traverseFast` under the cut: its status (the cache dropped) + reads, `Room.step` at each
cache-miss key, before its read. -/
def traverseRoom (hash : Hash) (observed : ObjectObservations) (fuel : Nat)
    (cache : FastCache) (tasks : List VisitTask) (readsRev : List ObjectKey) (room : Room) :
    Option (Except ReadError Unit × List ObjectKey × Room) :=
  match tasks with
  | [] => some (.ok (), readsRev.reverse, room)
  | .finish key :: rest => traverseRoom hash observed fuel (cache.blacken key) rest readsRev room
  | .enter reference :: rest =>
    if ¬ reference.Valid then some (.error (.corrupt .reference), readsRev.reverse, room)
    else
      let key := objectKey reference
      match cache.find? key with
      | some entry =>
        match readObject hash reference (.bytes entry.bytes) with
        | .error error => some (.error error, readsRev.reverse, room)
        | .ok _ =>
          if entry.shade = .gray then some (.error (.corrupt .graph), readsRev.reverse, room)
          else traverseRoom hash observed fuel cache rest readsRev room
      | none =>
        match room.step key with
        | none => none
        | some room =>
          let source := observed key
          let readsRev := key :: readsRev
          match readObject hash reference source with
          | .error error => some (.error error, readsRev.reverse, room)
          | .ok value =>
            match source with
            | .bytes bytes =>
              match fuel with
              | 0 => some (.error (.corrupt .graph), readsRev.reverse, room)
              | remaining + 1 =>
                traverseRoom hash observed remaining (cache.push key bytes)
                  ((valueEdges value).map VisitTask.enter ++ .finish key :: rest) readsRev room
            | _ => some (.error (.corrupt .graph), readsRev.reverse, room)
termination_by (fuel, tasks.length)
decreasing_by all_goals simp_wf; omega

/-- `traverseAdmFast` under the cut, its report trace kept on every completed exit:
`some (certified, readsRev, room)` = the verdict (`false` = an absent record reached), the reported
keys newest first (the accumulator itself, no copy) and the room; `none` = the cut. -/
def traverseAdmTrace (hash : Hash) (observed : ObjectObservations) (fuel : Nat)
    (cache : FastCache) (tasks : List VisitTask) (readsRev : List ObjectKey) (room : Room) :
    Option (Bool × List ObjectKey × Room) :=
  match tasks with
  | [] => some (true, readsRev, room)
  | .finish key :: rest =>
    traverseAdmTrace hash observed fuel (cache.blacken key) rest readsRev room
  | .enter reference :: rest =>
    if ¬ reference.Valid then some (true, readsRev, room)
    else
      let key := objectKey reference
      match cache.find? key with
      | some entry =>
        match readObject hash reference (.bytes entry.bytes) with
        | .error _ => some (true, readsRev, room)
        | .ok _ =>
          if entry.shade = .gray then some (true, readsRev, room)
          else traverseAdmTrace hash observed fuel cache rest readsRev room
      | none =>
        match room.step key with
        | none => none
        | some room =>
          let source := observed key
          let readsRev := key :: readsRev
          match readObject hash reference source with
          | .error _ =>
            match source with
            | .missing =>
              match reference with
              | .blob _ => traverseAdmTrace hash observed fuel cache rest readsRev room
              | .record _ => some (false, readsRev, room)
            | _ => some (true, readsRev, room)
          | .ok value =>
            match source with
            | .bytes bytes =>
              match fuel with
              | 0 => some (true, readsRev, room)
              | remaining + 1 =>
                traverseAdmTrace hash observed remaining (cache.push key bytes)
                  ((valueEdges value).map VisitTask.enter ++ .finish key :: rest) readsRev room
            | _ => some (true, readsRev, room)
termination_by (fuel, tasks.length)
decreasing_by all_goals simp_wf; omega

/-- The admission guard's view of `traverseAdmTrace`: a certified exit's reads oldest first, an
uncertified exit's `none` (as frozen); the trace itself is dropped without a copy. -/
def traverseAdmRoom (hash : Hash) (observed : ObjectObservations) (fuel : Nat)
    (cache : FastCache) (tasks : List VisitTask) (readsRev : List ObjectKey) (room : Room) :
    Option (Option (List ObjectKey) × Room) :=
  (traverseAdmTrace hash observed fuel cache tasks readsRev room).map fun result =>
    (if result.1 then some result.2.1.reverse else none, result.2.2)

end Fvapi.Store
