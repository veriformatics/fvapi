import Fvapi.Lookup

/-! What a lookup costs (contract `docs/contracts/U5-lookup.md` L11): discovery + order apart, by
the shape of the library. CPU does nothing else here: one thread, no store. -/
namespace tests.lookup.bench

open Fvapi.Json Fvapi.Store

private def digits (width n : Nat) : String :=
  let text := toString n
  String.ofList (List.replicate (width - text.length) '0') ++ text

/-- A target of its own for each `n`; by the names they ascend as the numbers do. -/
private def target (n : Nat) : Value :=
  let name := "spec." ++ digits 9 n
  .object [("spec_id", .str name), ("statement_digest", .str ("sd1:" ++ (sha256 name.toUTF8).hex)),
    ("module", .str "Library.Entry"), ("declaration", .str "Library.Entry.holds")]

private def entry (id : String) (revision : Nat) (targets : List Value) : Entry :=
  ⟨⟨id, revision⟩, .object [("subject", .object [("name", .str id)]), ("targets", .arr targets)]⟩

/-- The postings of the one key that is looked up are all that a lookup reads of an index. -/
private def shelf (key : String) (entries : List Entry) : Shelf :=
  entries.foldl (fun shelf entry => { shelf with
    spec := shelf.spec.apply (.insert (.spec key entry.identity))
    entries := shelf.entries.insert (entry.identity.id, entry.identity.revision) entry }) {}

private def id (n : Nat) : String := "entry." ++ digits 6 n

/-- All of them hold target 0. -/
private def shapes : List (String × (Unit → List Entry)) :=
  let common := target 0
  let own (count n : Nat) := entry (id n) 1
    (common :: (List.range (count - 1)).map fun k => target (1 + n * count + k))
  let range (n : Nat) := List.range n
  [("one", fun _ => (range 1).map (own 10)), ("hundred", fun _ => (range 100).map (own 10)),
    ("thousand", fun _ => (range 1000).map (own 10)), ("ids", fun _ => (range 10000).map (own 1)),
    ("revisions", fun _ => (range 10000).map fun n => entry "entry" (n + 1) [common]),
    ("chain", fun _ =>
      let targets := (range 256).map target
      (range 256).map fun n => entry (id n) 1 (targets.take (n + 1))),
    -- 5,000 sets C ∪ {a, b} below 5,000 larger ones that hold none of them (C = 180 targets).
    ("dense", fun _ =>
      let base := (range 180).map target
      let left := (range 71).map fun n => target (1000 + n)
      let right := (range 71).map fun n => target (2000 + n)
      ((range 5000).map fun n =>
        entry (id n) 1 (base ++ (left[n / 71]?).toList ++ (right[n % 71]?).toList)) ++
      ((range 2500).map fun n =>
        entry (id (5000 + n)) 1 (base ++ left ++ [target (3000 + n)])) ++
      (range 2500).map fun n => entry (id (7500 + n)) 1 (base ++ right ++ [target (6000 + n)]))]

@[noinline] private def timed {α : Type} (f : Unit → α) : IO (α × Nat) := do
  let start ← IO.monoNanosNow
  let value ← IO.lazyPure f
  return (value, (← IO.monoNanosNow) - start)

def main (names : List String) : IO UInt32 := do
  for (name, entries) in shapes do
    if !names.isEmpty && !names.contains name then continue
    let key := "spec.000000000"
    let shelf := shelf key (entries ())
    let keys : Keys := { spec := some key }
    -- The best of five: what else runs on the machine only adds.
    let mut found := (0, 0, 0)
    for turn in List.range 5 do
      let (candidates, discovery) ← timed fun _ => shelf.candidates keys
      let (order, ranking) ← timed fun _ => ranked candidates
      if turn = 0 || discovery + ranking < found.1 + found.2.1 then
        found := (discovery, ranking, order.length)
    IO.println (s!"{name}: candidates {found.2.2}, discovery {found.1 / 1000} µs, " ++
      s!"order {found.2.1 / 1000} µs")
  return 0

end tests.lookup.bench

def main := tests.lookup.bench.main
