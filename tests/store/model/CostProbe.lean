import FvapiRef.Store.Cost

/-! E-A40 slice 1a measurement: the compiled `extend`'s real allocation count (runtime
heartbeats) against `Cost.extendCost` at histories 1,024 and 8,192 (request-replay shape).
Pre-fixed criterion: (i) observed ≤ modelled objects, (ii) modelled ≤ 4 × observed,
(iii) the model without the audits-spine copy charge falls below observed (the plant fires). -/

open Fvapi.Store Fvapi.Store.Cost

private def empty : BlobRef := ⟨⟨String.ofList (List.replicate 64 '0')⟩, 0⟩

private def context : Context := ⟨⟨"founder", "principal", "key", empty, empty⟩, 0, .null⟩

private def audit (ordinal : Nat) : Audit := ⟨ordinal, context, "request", 202, "replay"⟩

private def event (operation : Nat) : Event :=
  ⟨operation, 1, "request-replay", "founder", [.audit operation]⟩

private def history (h : Nat) : State :=
  { store := String.ofList (List.replicate 32 '0'), generation := 1,
    counters := ⟨h, h, 0, 0, 0⟩, founder := "founder",
    audits := Hist.ofList ((List.range h).map fun i => audit (i + 1)),
    authority := Hist.ofList ((List.range h).map fun i => event (i + 1)) }

/-- Heartbeats spent by one `extend` call; the tag reads `before` so the pure call cannot be
evaluated ahead of it, and `forced` is consumed by an IO branch before `after`. -/
private def probeExtend (s : State) (salt : Nat) : IO Nat := do
  let before ← IO.getNumHeartbeats
  let tag := if before == 0 then "request-replay-0" else "request-replay"
  let next := extend s tag "founder" [audit (s.audits.length + 1)] [] [] [] [] [] [] []
  let forced := next.audits.length + next.authority.length
  if forced == salt then IO.println "cost-probe: unreachable salt"
  let after ← IO.getNumHeartbeats
  return after - before

/-- The same window around an identity step: measurement overhead. -/
private def probeBaseline (s : State) (salt : Nat) : IO Nat := do
  let before ← IO.getNumHeartbeats
  let next := if before == 0 then { s with generation := 2 } else s
  let forced := next.audits.length + next.authority.length
  if forced == salt then IO.println "cost-probe: unreachable salt"
  let after ← IO.getNumHeartbeats
  return after - before

def main : IO UInt32 := do
  let mut failed := false
  for h in [1024, 8192] do
    let s := history h
    IO.println s!"cost-probe: history {s.audits.length} audits, {s.authority.length} events"
    let overhead ← probeBaseline s 0
    let observed ← probeExtend s 0
    let model := (extendCost s [audit (h + 1)] [] [] [] [] [] [] []).objects
    let planted := model - (append s.audits.length).objects
    let sound : Bool := observed ≤ model + overhead
    let useful : Bool := model ≤ 4 * observed
    let fires : Bool := planted < observed
    IO.println s!"cost-probe: h={h} observed={observed} overhead={overhead} model={model} \
      ratio={(model * 100) / (max 1 observed)}% planted={planted} sound={sound} useful={useful} \
      plant-fires={fires}"
    unless sound && useful && fires do failed := true
  if failed then
    IO.eprintln "cost-probe: FAIL"
    return 1
  IO.println "cost-probe: extend slice 1a PASS"
  return 0
