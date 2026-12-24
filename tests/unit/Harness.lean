/-! Shared by the unit drivers `fvapi-unit-<domain>` (one executable each, so a changed module
rebuilds + stales its own domain's cases alone): a case, its timing, the report. -/

/-- One case: its name, whether it held, and its wall-clock in milliseconds. -/
structure Outcome where
  name : String
  ok : Bool
  ms : Nat

def check (name : String) (ok : Unit → Bool) : IO Outcome := do
  let t0 ← IO.monoMsNow
  let held := ok ()
  let t1 ← IO.monoMsNow
  IO.println s!"{if held then "PASS" else "FAIL"} {name}"
  return ⟨name, held, t1 - t0⟩

/-- Prints PASS|FAIL per case, then the slowest case; exits 1 when a case failed. -/
def report (cases : List (IO Outcome)) : IO UInt32 := do
  let results ← cases.mapM id
  let failed := (results.filter (!·.ok)).length
  match results.foldl (fun acc r => if r.ms ≥ acc.ms then r else acc) ⟨"", true, 0⟩ with
  | slowest => IO.println s!"slowest: {slowest.name} ({slowest.ms} ms)"
  IO.println s!"tests: {results.length - failed} passed, {failed} failed"
  return if failed == 0 then 0 else 1
