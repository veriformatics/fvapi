import Fvapi.Store.IndexParts
import FvapiRef.Store.IndexParts

/-! Store walks SW-K2 property probe: random edit sequences on one kind's sidecar (`IndexChunks`)
against an independent sorted-list model (filter + `mergeSort` by key), checking after every edit
that the parts flatten to the model and stay well formed (E-A56 P23: 1–1,024 items, at most one
part under 512, canonical bounds, the recorded short part). Fixed seeds; key spaces small enough to
collide and large enough to split, borrow and merge. Prints `index-parts: … PASS|FAIL`; rc 1 on a
failure (the first counterexample's seed, step and edit). -/

open Fvapi.Store

/-- xorshift64 (fixed seed ⇒ the gate reruns the same sequences). -/
private def next (s : UInt64) : UInt64 :=
  let s := s ^^^ (s <<< 13)
  let s := s ^^^ (s >>> 7)
  s ^^^ (s <<< 17)

private def item (key revision : Nat) : IndexItem := .row "founder" s!"{key + 100000}" revision

/-- Seed parts from an ascending item list: full parts of 1,024, the last one possibly short. -/
private def IndexChunks.ofItems (items : List IndexItem) : IndexChunks :=
  let rec go : Nat → Bool → List IndexItem → IndexChunks → IndexChunks
    | 0, _, _, acc => acc
    | _ + 1, _, [], acc => acc
    | fuel + 1, first, items, acc =>
      let part := items.take 1024
      let bound := partBound first part
      go fuel false (items.drop 1024)
        { parts := acc.parts.insert bound ⟨part, none⟩
          short := if part.length < 512 then some bound else acc.short }
  go items.length true items {}

private def insertSorted (x : IndexItem) : List IndexItem → List IndexItem
  | [] => [x]
  | y :: ys => if keyCompare (indexKey y) (indexKey x) == .lt then y :: insertSorted x ys
    else x :: y :: ys

/-- The model: the edit on one plain sorted list (filter, then sorted insert). -/
private def model (items : List IndexItem) : IndexEdit → List IndexItem
  | .insert x => if items.any (fun y => indexKey y == indexKey x) then items
    else insertSorted x items
  | .set x => insertSorted x (items.filter fun y => indexKey y != indexKey x)
  | .erase k => items.filter fun y => indexKey y != k

private def edit (seed : UInt64) (space : Nat) (eraseBias : Nat) : IndexEdit :=
  let key := (seed >>> 8).toNat % space
  let revision := (seed >>> 40).toNat % 3 + 1
  match (seed.toNat % 100) with
  | n => if n < eraseBias then .erase (indexKey (item key 1))
    else if n < eraseBias + 25 then .set (item key revision)
    else .insert (item key revision)

/-- `phases` = (steps, erase bias %) in order: growth, then drains that merge, borrow and
empty parts. -/
private def run (label : String) (seed : UInt64) (space : Nat) (phases : List (Nat × Nat)) :
    IO (Option String) := do
  let mut s := seed
  let mut chunks : IndexChunks := {}
  let mut items : List IndexItem := []
  let mut growths := 0
  let mut shrinks := 0
  let mut parts := 0
  let mut step := 0
  for (steps, eraseBias) in phases do
    for _ in [0:steps] do
      step := step + 1
      s := next s
      let e := edit s space eraseBias
      let before := chunks.parts.size
      chunks := chunks.apply e
      items := model items e
      if chunks.parts.size > before then growths := growths + 1
      if chunks.parts.size < before then shrinks := shrinks + 1
      parts := max parts chunks.parts.size
      if chunks.flatten != items then
        return some (s!"{label} seed={seed} step={step}: flatten ≠ model " ++
          s!"({chunks.flatten.length} vs {items.length})")
      if !chunks.wellFormed then
        return some s!"{label} seed={seed} step={step}: malformed"
  IO.println (s!"index-parts: {label} seed={seed} steps={step} items={items.length} " ++
    s!"max-parts={parts} growths={growths} shrinks={shrinks} PASS")
  return none

/-- Deterministic shapes from an `ofItems` seed (parts of 1,024, the last one short), driven by
`steps` keyed edits: borrows from the next part, merges, emptying the first part (re-keyed) and
the short last part. `rebounds` = edits that move a bound without changing the part count. -/
private def scenario (label : String) (seeded : Nat) (steps : List IndexEdit) :
    IO (Option String) := do
  let mut items := (List.range seeded).map fun key => item key 1
  let mut chunks := IndexChunks.ofItems items
  if !chunks.wellFormed then return some s!"{label}: seed malformed"
  let mut shrinks := 0
  let mut rebounds := 0
  let mut step := 0
  for e in steps do
    step := step + 1
    let before := chunks.parts.keys
    chunks := chunks.apply e
    items := model items e
    if chunks.parts.size < before.length then shrinks := shrinks + 1
    else if chunks.parts.size == before.length && chunks.parts.keys != before then
      rebounds := rebounds + 1
    if chunks.flatten != items then
      return some s!"{label} step={step}: flatten ≠ model"
    if !chunks.wellFormed then
      return some s!"{label} step={step}: malformed"
  IO.println (s!"index-parts: {label} seeded={seeded} steps={step} items={items.length} " ++
    s!"parts={chunks.parts.size} shrinks={shrinks} rebounds={rebounds} PASS")
  return none

private def erases (keys : List Nat) : List IndexEdit :=
  keys.map fun key => .erase (indexKey (item key 1))

def main : IO UInt32 := do
  let cases : List (String × UInt64 × Nat × List (Nat × Nat)) := [
    ("grow-only", 0x9e3779b97f4a7c15, 6000, [(8000, 0)]),
    ("churn-wide", 0xd1b54a32d192ed03, 5000, [(30000, 30)]),
    ("grow-drain", 0x8cb92ba72f3d8dd7, 6000, [(15000, 5), (15000, 92)]),
    ("cycles", 0x2545f4914f6cdd1d, 4000, [(8000, 5), (8000, 90), (8000, 5), (8000, 95)]),
    ("near-threshold", 0x94d049bb133111eb, 1100, [(4000, 10), (20000, 47), (6000, 97)])]
  let shapes : List (String × Nat × List IndexEdit) := [
    -- [1024, 1024, 100]: the first part falls to 511 beside the short last part → borrows.
    ("borrow-next", 2148, erases (List.range 700)),
    -- empty the short last part, then drain part 1 (short), then part 0 merges into it.
    ("merge-next", 2148, erases ((List.range 100).map (· + 2048) ++
      (List.range 600).map (· + 1424) ++ List.range 900)),
    -- the last part alone falls short beside a short first part → borrows from the previous.
    ("borrow-previous", 2148, erases ((List.range 520).map (· + 1024) ++
      (List.range 1600).map (fun k => 2047 - k)))]
  let mut failed := 0
  for (label, seeded, steps) in shapes do
    match ← scenario label seeded steps with
    | some message => IO.println s!"index-parts: FAIL {message}"; failed := failed + 1
    | none => pure ()
  for (label, seed, space, phases) in cases do
    match ← run label seed space phases with
    | some message => IO.println s!"index-parts: FAIL {message}"; failed := failed + 1
    | none => pure ()
  IO.println s!"index-parts: cases={cases.length + shapes.length} failed={failed}"
  return if failed = 0 then 0 else 1
