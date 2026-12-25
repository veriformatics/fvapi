import Fvapi.Store.GraphBy

namespace Fvapi.Store

/-! Store walks SW-A3 (A3b): the writer-only attempt-position sidecar. `firsts` maps
(caller, id, p > 0) to the revision at which row (caller, id)'s attempt count first reached p;
`counts` = each row's largest attempt count so far. A revision inserts only the positions above
that count, so a non-attempt revision adds none. Exact for any chronological revision list: the
checker's tentative proposal is not yet validated, so exactness may not assume attempt growth. -/

/-- (caller, id, p) as a `GenKey` (tag 0) so `genCompare`'s order laws apply. -/
def positionKey (caller id : String) (position : Nat) : GenKey := (0, caller, id, position)

structure PositionIndex where
  firsts : Std.TreeMap GenKey Nat genCompare := {}
  counts : Std.TreeMap (String × String) Nat rowCompare := {}

/-- `revision` at the `count` positions of (caller, id) after `seen`. -/
def crossPositions (caller id : String) (revision : Nat) :
    Nat → Nat → Std.TreeMap GenKey Nat genCompare → Std.TreeMap GenKey Nat genCompare
  | 0, _, firsts => firsts
  | count + 1, seen, firsts =>
    crossPositions caller id revision count (seen + 1)
      (firsts.insert (positionKey caller id (seen + 1)) revision)

/-- One chronological revision: the positions it crosses above the row's count so far. -/
def PositionIndex.push (positions : PositionIndex) (row : Row) : PositionIndex :=
  let seen := (positions.counts.get? (row.caller, row.id)).getD 0
  let count := row.attempts.length
  if seen < count then
    { firsts := crossPositions row.caller row.id row.revision (count - seen) seen positions.firsts
      counts := positions.counts.insert (row.caller, row.id) count }
  else positions

def PositionIndex.extend (positions : PositionIndex) (revisions : List Row) : PositionIndex :=
  revisions.foldl PositionIndex.push positions

/-- Startup (both routes): the sidecar of a reconstructed state (K9's startup owner). -/
def PositionIndex.ofState (state : State) : PositionIndex :=
  ({} : PositionIndex).extend (state.revisions.drop 0)

def PositionIndex.first? (positions : PositionIndex) (caller id : String) (position : Nat) :
    Option Nat :=
  positions.firsts.get? (positionKey caller id position)

/-- `expectedStreamGenerationIdx` with the `.attempts` arm's revision read through `first` (the
sidecar + the serial NEW overlay) and the `.attempts` + `.evidence` generations through `gen` (the
N6a `introducedGenerationIdx` at the driver; a parameter so a keyed NEW generation overlay can take
its place); p = 0 and every other arm = the frozen oracle's. -/
def expectedStreamGenerationBy (first : String → String → Nat → Option Nat)
    (gen : LogicalRef → Option Nat) (state : State) : GenOracle := fun stream position =>
  if position = 0 then none else match stream with
  | .attempts caller id =>
    (first caller id position).bind fun revision => gen (.row caller id revision)
  | .evidence entry => gen (.admission entry)
  | _ => expectedStreamGeneration state stream position

end Fvapi.Store
