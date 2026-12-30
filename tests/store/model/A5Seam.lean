import Fvapi.Store.A3Overlay
import FvapiRef.Store.Commands

/-! SW-A5 thin seam (`docs/contracts/U4A-storewalk.md` `| SW-A5 |`: "small thin malformed groups and
MAX are separate evidence"): the shipped twin `basisInvalidA5` over startup's index
(`BasisIndex.ofState`, observed over a serial step's NEW events) beside the frozen `basisInvalid`,
on hand-built states (no native route builds them: a valid MAX basis needs ≥ MAX authority effects,
startup's `reconstruct` refuses malformed groups). (1) grid: committed bases (groups 1…G, ordinal
operations, the catalog = the entry roots) with NEW working events at G + 1; every lookup, check and
semantic-failure basis over a box (generation 0…G + 2, operation 0…H + 1, catalog 0…C + 1, decision
op H | H − 1, store ±, expected C | C − 1) → twin = frozen. (2) MAX: generation / operation at MAX
and MAX + 1, the working generation's operation there included → twin = frozen = stale; a committed
head at MAX → live, one generation past it → stale (the twin alone, over the index such a root
holds: no history of that length can be built here). (3) malformed groups (a gap, a later repeat, an
empty head group, descending): startup's grouping guard refuses each (asserted); twin vs frozen on
them = recorded (the twin's domain = committed states). Exit 0 iff every asserted case passes. -/

open Fvapi.Store Fvapi.Json

private def zeros (k : Nat) : String := String.ofList (List.replicate k '0')

private def blob (k : Nat) : BlobRef := ⟨⟨zeros 63 ++ toString k⟩, k⟩

private def ctx : Context := ⟨⟨"c", "c", "k", blob 1, blob 2⟩, 0, .null⟩

/-- Event `op` at generation `g`: an `.entry` root when `op` is listed, else an audit root. -/
private def event (entryOps : List Nat) (g op : Nat) : Event :=
  ⟨op, g, "x", "c", if entryOps.contains op then [.entry ⟨"e", op⟩] else [.audit op]⟩

/-- The generation of each event, chronological: `n` events per listed group, groups 1, 2, …. -/
private def gensOf : List Nat → Nat → List Nat
  | [], _ => []
  | n :: rest, g => List.replicate n g ++ gensOf rest (g + 1)

private def eventsOf (entryOps : List Nat) (gens : List Nat) (start : Nat) : List Event :=
  (List.range gens.length).zip gens |>.map fun (i, g) => event entryOps g (start + i + 1)

/-- A state over the given event generations (any order: malformed states too), its counters
derived (operation = the event count, catalog = the entry roots). -/
private def stateOf (generation : Nat) (entryOps : List Nat) (gens : List Nat) : State :=
  let events := eventsOf entryOps gens 0
  { store := zeros 32, generation, founder := "c",
    counters := { operation := events.length,
                  catalog := (events.filter fun e => entryOps.contains e.operation).length },
    authority := Hist.ofList events }

/-- A committed base (`sizes` = events per group) + `k` NEW events at G + 1 (generation kept). -/
private def serial (sizes : List Nat) (entryOps : List Nat) (k : Nat) : State × State :=
  let base := stateOf sizes.length entryOps (gensOf sizes 1)
  let fresh := eventsOf entryOps (List.replicate k (sizes.length + 1)) base.counters.operation
  let added := (fresh.filter fun e => entryOps.contains e.operation).length
  (base, { base with
    counters := { operation := base.counters.operation + k,
                  catalog := base.counters.catalog + added },
    authority := base.authority ++ fresh })

private def look (b : Basis) (expected : Nat) : Command :=
  .lookup ⟨ctx, {}, b, expected, none, none⟩

private def chk (b : Basis) (expected : Nat) : Command :=
  .check ⟨ctx, b, expected, ⟨"e", 1⟩, "s", blob 3, blob 4, true, true, .compiled, .null⟩

private def sem (b : Basis) : Command :=
  .semanticFailure ⟨ctx, "check", 404, "unknown_entry", b⟩

/-- The twin over the observed root index vs the frozen guard on `pre`. -/
private def agree (base pre : State) (c : Command) : Bool :=
  basisInvalidA5 ((BasisIndex.ofState base).observe (pre.authority.drop base.authority.length))
      pre c ==
    Decidable.decide (basisInvalid pre c)

/-- Every basis in the box, each as a lookup, a check and a semantic failure: the mismatch count
and the case count. -/
private def grid (base pre : State) : Nat × Nat := Id.run do
  let h := pre.counters.operation
  let cat := pre.counters.catalog
  let mut bad := 0
  let mut n := 0
  for g in List.range (pre.generation + 3) do
    for op in List.range (h + 2) do
      for c in List.range (cat + 2) do
        for dec in [h, h - 1] do
          for store in [pre.store, "other"] do
            let b : Basis := ⟨store, g, op, dec, c⟩
            for cmd in [look b cat, look b (cat - 1), chk b cat, chk b (cat - 1), sem b] do
              n := n + 1
              if !agree base pre cmd then bad := bad + 1
  return (bad, n)

def main : IO UInt32 := do
  let bad ← IO.mkRef 0
  let check (name : String) (ok : Bool) (detail : String) : IO Unit := do
    if ok then IO.println s!"a5-seam {name} PASS {detail}"
    else
      IO.println s!"a5-seam {name} FAIL {detail}"
      bad.modify (· + 1)
  -- (1) the grid: committed groups + NEW working events, entry roots at chosen operations
  for (name, sizes, entryOps, k) in [("genesis", ([] : List Nat), ([] : List Nat), 0),
      ("genesis-working", [], [1], 2), ("one-group", [2], [], 0), ("entry-head", [2, 1], [3], 0),
      ("groups", [2, 1, 4, 2], [3, 8], 0), ("groups-working", [2, 1, 4, 2], [3], 3),
      ("entry-working", [2, 1, 3], [3, 8], 3), ("singletons", [1, 1, 1, 1], [2, 4], 1)] do
    let (base, pre) := serial sizes entryOps k
    let (miss, n) := grid base pre
    check s!"grid-{name}" (miss == 0) s!"cases={n} mismatches={miss}"
  -- (2) MAX: a basis past every arm at MAX and MAX + 1 (both stale; the gen ≤ MAX conjunct)
  let (base, pre) := serial [2, 1, 4] [3] 2
  for (g, op) in [(maxNumber, 3), (maxNumber + 1, 3), (2, maxNumber), (2, maxNumber + 1),
      (maxNumber, maxNumber), (maxNumber + 1, maxNumber + 1), (4, maxNumber),
      (4, maxNumber + 1)] do
    let b : Basis := ⟨pre.store, g, op, pre.counters.operation, pre.counters.catalog⟩
    for (kind, cmd) in [("lookup", look b pre.counters.catalog), ("sem", sem b)] do
      check s!"max-{kind}-g{g}-op{op}" (agree base pre cmd &&
          Decidable.decide (basisInvalid pre cmd)) "twin = frozen = stale"
  let topIndex : BasisIndex := ({} : BasisIndex).step ⟨maxNumber, maxNumber, "x", "c", [.audit 1]⟩
  let topState : State := { store := zeros 32, generation := maxNumber, founder := "c",
                            counters := { operation := maxNumber } }
  for (name, g, live) in [("head", maxNumber, true), ("past-head", maxNumber + 1, false)] do
    check s!"max-{name}" (basisInvalidA5 (topIndex.withHead topState) topState
        (look ⟨topState.store, g, maxNumber, maxNumber, 0⟩ 0) == !live) s!"twin live = {live}"
  -- (3) malformed groups: startup's grouping guard refuses each; twin vs frozen recorded
  for (name, generation, gens) in [("gap", 3, [1, 1, 3]), ("repeat", 2, [1, 2, 1]),
      ("empty-head", 3, [1, 2, 2]), ("descending", 2, [2, 1])] do
    let s := stateOf generation [] gens
    check s!"malformed-{name}" (generationGroups (s.authority.map Event.generation) !=
      List.range' 1 s.generation) "startup refuses (groups ≠ 1…generation)"
    let (miss, n) := grid s s
    IO.println s!"a5-seam malformed-{name} INFO twin≠frozen {miss} of {n}"
  let n ← bad.get
  IO.println s!"a5-seam bad={n}"
  return if n == 0 then 0 else 1
