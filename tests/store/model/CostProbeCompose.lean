import FvapiRef.Store.CostCompose
import Fvapi.Store.Apply
import Fvapi.Store.Seal
import FvapiRef.Store.Apply
import FvapiRef.Store.Seal

/-! E-A40 slice 2b probe: a FIFO prefix of request tickets (created / replay / mismatch / caller
reference, cycled) over the 1,024-replay basis, every intermediate state kept alive (shared, as
the twin charges). Observed = heartbeats over the whole compiled prefix (`replayTyped` per
ticket); twin = Σ `typedRequestTwin`; E = `prefixBound` folded from the basis summary; plant =
the same bound read at the basis summary for every ticket (no folding): must fall below observed.
Arguments = prefix lengths (default 256). -/

open Fvapi.Store Fvapi.Store.Cost Fvapi.Json

private def sampleId (value : Char) : String := String.ofList (List.replicate 32 value)

/-- A distinct 32-hex-character id per index. -/
private def hexId (n : Nat) : String :=
  let digits := String.ofList (Nat.toDigits 16 n)
  String.ofList (List.replicate (32 - digits.length) '0') ++ digits

private def window {α β : Type} (x : α) (f : α → β) (consume : β → Nat) : IO Nat := do
  let cell ← IO.mkRef x
  let before ← IO.getNumHeartbeats
  let input ← cell.get
  if consume (f input) == 7777777 then IO.println "cost-probe-compose: unreachable"
  let after ← IO.getNumHeartbeats
  return after - before

private def contextFor (caller : String) : Context :=
  let empty : BlobRef := ⟨sha256 .empty, 0⟩
  let captures : BlobRef := ⟨sha256 "{}".toUTF8, 2⟩
  let content := Value.object [("caller_id", .str caller), ("route", .str "request"),
    ("body_mode", .str (bodyMode "request")), ("captures", blobValue captures),
    ("query", blobValue empty), ("body", blobValue empty)]
  ⟨⟨"founder", "principal", "key", empty, empty⟩, 0, content⟩

private def intent : Intent := ⟨"synthetic statement", none, none⟩

private def key : Option String := some "idempotency-key-1"

private def replayFacts : Facts := ⟨0, []⟩

private def basis (genesis : State) (h : Nat) : IO State := do
  let some first := replayTyped genesis (.request (contextFor "founder") intent key)
      ⟨0, [.candidate (sampleId 'a')]⟩ |
    throw (IO.userError "cost-probe-compose: first request rejected")
  let mut s := first
  for _ in [1:h] do
    let some next := replayTyped s (.request (contextFor "founder") intent key) replayFacts |
      throw (IO.userError "cost-probe-compose: replay rejected")
    s := next
  return s

private def ticket (n : Nat) : RequestTicket :=
  match n % 4 with
  | 0 => (contextFor "founder", intent, some s!"key-new-{n}", ⟨0, [.candidate (hexId (n + 1))]⟩)
  | 1 => (contextFor "founder", intent, key, replayFacts)
  | 2 => (contextFor "founder", ⟨"another statement", none, none⟩, key, replayFacts)
  | _ => (contextFor "someone", intent, key, replayFacts)

/-- The compiled prefix; every state stays referenced by `kept` (shared, as in a batch). -/
private def runPrefix (tickets : List RequestTicket) (s : State) : List State :=
  (tickets.foldl (fun (state, kept) (context, i, k, facts) =>
    ((replayTyped state (.request context i k) facts).getD state, state :: kept))
    (s, [])).2

def main (args : List String) : IO UInt32 := do
  let genesis ← match sealGenesis "founder" sha256 (sampleId '0') 0 with
    | .ok root => pure root.state
    | .error _ => throw (IO.userError "cost-probe-compose: genesis")
  let s ← basis genesis 1024
  let lengths := if args.isEmpty then [256] else args.filterMap String.toNat?
  let mut failed := false
  for k in lengths do
    let tickets := (List.range k).map ticket
    let observed ← window s (runPrefix tickets) List.length
    let twin := (runTwin structuralPolicy s tickets).2
    let envelope := prefixBound (summary s) tickets
    let plant := (tickets.map fun (context, i, key, facts) =>
      requestBoundOf (summary s) context i key facts).sum
    let sound := decide (observed ≤ twin) && decide (twin ≤ envelope)
    let useful := decide (envelope ≤ 4 * observed)
    let fires := decide (plant < observed)
    IO.println s!"cost-probe-compose: k={k} observed={observed} twin={twin} envelope={envelope} \
      plant={plant} ratio={(envelope * 100) / max 1 observed}% sound={sound} useful={useful} \
      plant-fires={fires}"
    unless sound && useful && fires do failed := true
  if failed then
    IO.eprintln "cost-probe-compose: FAIL"
    return 1
  IO.println "cost-probe-compose: slice 2b PASS"
  return 0
