import FvapiRef.Store.CostTyped
import Fvapi.Store.Apply
import Fvapi.Store.Seal
import FvapiRef.Store.Apply
import FvapiRef.Store.Seal

/-! E-A40 slice 1b: the compiled `typedProposal` request arm (public entry `replayTyped`) vs
`Cost.typedRequestTwin`, and each charged callee vs its own twin charge, at the histories given
as arguments (default 1,024 and 8,192 pure request replays: the D-export-aggregate shape).
Pre-fixed criterion (sheet §8) on the replay path: observed ≤ twin, twin ≤ 4 × observed, twin
without the audits-spine copy < observed; every other row: observed ≤ twin. Observed = runtime
heartbeats (constructor path); `others` (closures) are checked by the uprobe observer
(`alloc-windows.sh`), which pairs its windows with these rows in order. -/

open Fvapi.Store Fvapi.Store.Cost Fvapi.Json

private def sampleId (value : Char) : String := String.ofList (List.replicate 32 value)

/-- Heartbeats spent by `f x`: `x` is read from a ref after the first counter read (opaque to the
compiler, so `f x` can neither float above the read nor be precomputed per constant input) and
`f x` is consumed by an IO branch before the second read. The probe keeps every input shared. -/
private def window {α β : Type} (x : α) (f : α → β) (consume : β → Nat) : IO Nat := do
  let cell ← IO.mkRef x
  let before ← IO.getNumHeartbeats
  let input ← cell.get
  if consume (f input) == 7777777 then IO.println "cost-probe: unreachable"
  let after ← IO.getNumHeartbeats
  return after - before

private def bit (b : Bool) : Nat := if b then 1 else 0

private def contextFor (caller : String) : Context :=
  let empty : BlobRef := ⟨sha256 .empty, 0⟩
  let captures : BlobRef := ⟨sha256 "{}".toUTF8, 2⟩
  let content := Value.object [("caller_id", .str caller), ("route", .str "request"),
    ("body_mode", .str (bodyMode "request")), ("captures", blobValue captures),
    ("query", blobValue empty), ("body", blobValue empty)]
  ⟨⟨"founder", "principal", "key", empty, empty⟩, 0, content⟩

private def requestContext : Context := contextFor "founder"

private def intent : Intent := ⟨"synthetic statement", none, none⟩

private def key : Option String := some "idempotency-key-1"

private def replayFacts : Facts := ⟨0, []⟩

/-- One request (created) then `h - 1` replays through the typed transition. -/
private def history (genesis : State) (h : Nat) : IO State := do
  let some first := replayTyped genesis (.request requestContext intent key)
      ⟨0, [.candidate (sampleId 'a')]⟩ |
    throw (IO.userError "cost-probe: first request rejected")
  let mut s := first
  for _ in [1:h] do
    let some next := replayTyped s (.request requestContext intent key) replayFacts |
      throw (IO.userError "cost-probe: replay rejected")
    s := next
  return s

/-- One row: observed heartbeats vs the twin's objects (sound = observed ≤ twin). -/
private def check (failed : IO.Ref Bool) (label : String) (observed : Nat) (model : Charge) :
    IO Unit := do
  let sound : Bool := observed ≤ model.objects
  IO.println s!"cost-probe: {label} observed={observed} model={model.objects} \
    others={model.others} sound={sound}"
  unless sound do failed.set true

/-- A typed-proposal path: `replayTyped` observed vs the twin and its closed bound B. -/
private def path (failed : IO.Ref Bool) (label : String) (s : State) (context : Context)
    (i : Intent) (k : Option String) (facts : Facts) : IO (Nat × Charge × Nat) := do
  let observed ← window (Command.request context i k)
    (fun c => replayTyped s c facts) (fun r => bit r.isSome)
  let model := (typedRequestTwin structuralPolicy s context i k facts).2
  let bound := requestBound s context i k facts
  check failed label observed model
  let covered : Bool := observed ≤ bound
  IO.println s!"cost-probe: {label} bound={bound} sound={covered}"
  unless covered do failed.set true
  return (observed, model, bound)

private def scalarSamples : List (String × Scalar × Value) :=
  [("ident", .ident, .str "spec.synthetic-1"), ("token", .token, .str "idempotency-key-1"),
   ("id128", .id128, .str (sampleId 'a')),
   ("sha256", .sha256, .str (String.ofList (List.replicate 64 'b'))),
   ("profileId", .profileId, .str ("sha256:" ++ String.ofList (List.replicate 64 'c'))),
   ("digest", .digest, .str ("sd1:" ++ String.ofList (List.replicate 64 'd'))),
   ("label", .label, .str "label-1"), ("spdx", .spdx, .str "Apache-2.0"),
   ("source", .source, .str "synthetic statement"), ("leanName", .leanName, .str "Foo.bar"),
   ("number", .number, .int 7), ("literal", .literal "x", .str "x")]

/-- Arguments = the histories to probe (default 1,024 and 8,192). -/
def main (args : List String) : IO UInt32 := do
  let failed ← IO.mkRef false
  let genesis ← match sealGenesis "founder" sha256 (sampleId '0') 0 with
    | .ok root => pure root.state
    | .error _ => throw (IO.userError "cost-probe: genesis")
  let histories := if args.isEmpty then [1024, 8192] else args.filterMap String.toNat?
  for h in histories do
    let s ← history genesis h
    IO.println s!"cost-probe: h={h} audits={s.audits.length} authority={s.authority.length} \
      origins={s.origins.length} revisions={s.revisions.length}"
    let (observed, model, bound) ←
      path failed s!"replay.h{h}" s requestContext intent key replayFacts
    -- Plant: the audits-spine copy charge dropped from the extend twin (and from B's stateSize).
    for (name, value) in [("twin", model.objects), ("bound", bound)] do
      let planted := value - (append s.audits.length).objects
      let useful : Bool := value ≤ 4 * observed
      let fires : Bool := planted < observed
      IO.println s!"cost-probe: replay.h{h} {name}={value} \
        ratio={(value * 100) / max 1 observed}% planted={planted} useful={useful} \
        plant-fires={fires}"
      unless useful && fires do failed.set true
    let _ ← path failed "mismatch" s requestContext ⟨"another statement", none, none⟩ key
      replayFacts
    let _ ← path failed "callerReference" s (contextFor "someone") intent key replayFacts
    let _ ← path failed "invalidFacts" s requestContext intent key ⟨maxNumber + 1, []⟩
    let _ ← path failed "created" s requestContext intent (some "idempotency-key-2")
      ⟨0, [.candidate (sampleId 'e')]⟩
    let _ ← path failed "entropyUnavailable" s requestContext intent
      (some "idempotency-key-3") replayFacts
    check failed "wellFormed" (← window (Command.request requestContext intent key)
      (fun c => decide (commandWellFormed replayFacts c)) bit)
      (wellFormedCharge requestContext intent key)
    check failed "replay" (← window key (fun k => requestReplay s requestContext k)
      (fun r => bit r.isSome)) (replayCharge s requestContext key)
    check failed "latestRow" (← window (sampleId 'a') (fun id => latestRow s "founder" id)
      (fun r => bit r.isSome)) (latestRowCharge s "founder" (sampleId 'a'))
    check failed "allocate.replay" (← window (Command.request requestContext intent key)
      (fun c => allocateCommand s c replayFacts) (fun r => r.2.length))
      (allocateRequestCharge s requestContext key replayFacts)
  let facts : Facts := ⟨0, [.candidate (sampleId 'a'), .candidate (sampleId 'b'), .unavailable]⟩
  check failed "facts.3" (← window facts (fun f => decide f.Valid) bit) (factsCharge facts)
  check failed "actorValid" (← window requestContext.actor (fun a => decide a.Valid) bit)
    (actorValidCharge requestContext.actor)
  check failed "contextValid" (← window requestContext (fun c => decide (c.Valid "request")) bit)
    (contextValidCharge requestContext)
  check failed "content" (← window requestContext.content
    (fun v => decide (PayloadAdmissible .requestContent v)) bit)
    (contentCharge requestContext.content)
  check failed "intentValid" (← window intent (fun i => decide i.Valid) bit)
    (intentValidCharge intent)
  for (label, kind, value) in scalarSamples do
    -- The first call initializes the kind's lazy closed terms (`lean_obj_once`, persistent: a
    -- one-time residual, e.g. spdx's `some ' '`); the twin charges the steady-state call.
    let cold ← window value (fun v => decide (ScalarDenotes kind v)) bit
    let warm ← window value (fun v => decide (ScalarDenotes kind v)) bit
    IO.println s!"cost-probe: scalar.{label} cold={cold}"
    check failed s!"scalar.{label}" warm (scalarCharge kind value)
  -- Observer controls (both observers): heap strings + arrays + closures.
  let shared := "shared-string"
  IO.println s!"cost-probe: control.splitOn observed={← window "abc:def" (fun t =>
    (t.splitOn ":").length) id}"
  IO.println s!"cost-probe: control.append observed={← window shared (fun t =>
    (t ++ "-x").length) id}"
  IO.println s!"cost-probe: control.toString observed={← window 123456 (fun n =>
    (toString n).length) id}"
  IO.println s!"cost-probe: control.array observed={← window 3 (fun n =>
    (Array.replicate n 0).size) id}"
  IO.println s!"cost-probe: control.closure observed={← window 5 (fun n =>
    fun m : Nat => m + n) (fun f => f 1)}"
  IO.println s!"cost-probe: control.shared={shared.length}"
  if ← failed.get then
    IO.eprintln "cost-probe: FAIL"
    return 1
  IO.println "cost-probe: typed slice 1b PASS"
  return 0
