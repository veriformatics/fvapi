import Fvapi.Store.Seal
import Fvapi.Store.Apply
import FvapiRef.Store.Startup
import FvapiRef.Store.Seal

/-! Tier B M4 §3 synthetic cohorts (`docs/contracts/U4A-tierb-m4.md`): one fresh process per grid
point, each region an exported `@[noinline]` function called twice through ref'd closures (cold,
then warm graded by `tests/store/tierb/m4-probe.py rp`). Stock = `List Attempt` (the red
baseline); an arm swaps the attempt representation and keeps every export name.
- N2s: `latestAttempt`, `attemptCount`, the `AttemptEvolution` + `Row.Shape` decisions over A
  attempts; cases chain (numbers 1..A, events 1..A: Shape holds) | gap (one event gap: Shape
  fails) | dup (duplicate (number, version) pairs) | ooo (out-of-order versions); target number
  newest | oldest | absent.
- N3s: the update decision (`decide structuralPolicy`) on a held row whose A attempts end at
  `maxNumber`: (a) the next number, (b) the next version ⇒ result 1 =
  `.overflow "attempt_number"`, 2 = `"attempt_version"`, 0 = other.
- T1-err: a genuine root = `startup` over a store the driver sealed (f1 H, exported by
  `m4-probe.py rp t1err`: DIR holds `CURRENT`, `manifest.txt` lines `record|blob HEX` + one file
  per HEX), its `.entries` view tampered to `covered = operation + 2`, one more authority event
  whose root = an existing audit ⇒ `sealBatchMemo` = `.error (.corrupt .graph)` (result 1) before
  any tail work. -/

open Fvapi.Store Fvapi.Json

private def zeros (k : Nat) : String := String.ofList (List.replicate k '0')

private def blob0 : BlobRef := ⟨⟨zeros 64⟩, 0⟩

/-- A `claim` request context that passes `Context.Valid "claim"` + `Context.CallerBound`. -/
private def claimCtx : Context :=
  ⟨⟨"founder", "principal", "key", blob0, blob0⟩, 0,
    jsonObject [("caller_id", .str "founder"), ("route", .str "claim"), ("body_mode", .str "json"),
      ("captures", blobValue blob0), ("query", blobValue blob0), ("body", blobValue blob0)]⟩

private def rowId : String := "0000000000000000000000000000000a"

private def origin : Origin :=
  ⟨"founder", rowId, .miss, ⟨some "spec-m4", none, none⟩, none, none, 0, 1⟩

private def row (attempts : Hist Attempt) : Row :=
  ⟨"founder", rowId, 1, origin, .beingProved, 1, none, attempts, none, none, 1, 0⟩

private def att (number version event : Nat) : Attempt :=
  ⟨number, version, event, .active, 0, 100, none⟩

/-- N2s attempt lists (length A). -/
def attempts (a : Nat) : String → List Attempt
  | "gap" => (List.range a).map fun i => att (i + 1) 1 (if i + 1 = a then a + 1 else i + 1)
  | "dup" => (List.range a).map fun i => att (i / 2 + 1) 1 (i + 1)
  | "ooo" => (List.range a).map fun i => att 1 (if i % 2 = 0 then i + 2 else i) (i + 1)
  | _ => (List.range a).map fun i => att (i + 1) 1 (i + 1)

@[noinline, export m4_rd_latest_attempt]
def rdLatestAttempt (xs : Hist Attempt) (k : Nat) : Nat :=
  match latestAttempt xs k with | some a => a.version | none => 0

@[noinline, export m4_rd_attempt_count]
def rdAttemptCount (xs : Hist Attempt) (k : Nat) : Nat := attemptCount xs + k

/-- `next` is prebuilt by the caller (§3: callbacks + inputs built outside the region). -/
@[noinline, export m4_rd_attempt_evolution]
def rdAttemptEvolution (xs : Hist Attempt) (next : Attempt) : Nat :=
  if AttemptEvolution xs next then 1 else 0

@[noinline, export m4_rd_row_shape]
def rdRowShape (r : Row) (k : Nat) : Nat := if r.Shape then k + 1 else 0

/-- N3s held state: one row R whose A attempts end at `maxNumber` (mode a: numbers, mode b: versions
of number 1). -/
def heldState (a : Nat) (mode : String) : State :=
  let xs := if mode = "b" then (List.range a).map fun i => att 1 (maxNumber - a + 1 + i) (i + 1)
    else (List.range a).map fun i => att (maxNumber - a + 1 + i) 1 (i + 1)
  { store := zeros 32, generation := 1, counters := { operation := 1, request := 1, change := 1 },
    founder := "founder", origins := Hist.ofList [origin],
    revisions := Hist.ofList [row (Hist.ofList xs)] }

def heldUpdate (a : Nat) (mode : String) : Command :=
  let next := if mode = "b" then att 1 (maxNumber + 1) (a + 1) else att (maxNumber + 1) 1 (a + 1)
  .update ⟨claimCtx, rowId, 1, "claim", .beingProved, none, none, none, some next⟩

@[noinline, export m4_rd_overflow]
def rdOverflow (s : State) (c : Command) : Nat :=
  let base : CandidateData := {}
  match (decide structuralPolicy sha256 ⟨s, c, ⟨1, []⟩, base.address, base.observe⟩).outcome with
  | .error (.semantic (.overflow "attempt_number")) => 1
  | .error (.semantic (.overflow "attempt_version")) => 2
  | _ => 0

private def big : Nat := 1000000000

private def limits : Limits := ⟨big, big, big, big, big, big, big, big, big, big, big, big⟩

/-- The exported store: CURRENT bytes + the object map (`manifest.txt` = `record|blob HEX` per file
`HEX`). -/
def loadStore (dir : System.FilePath) : IO (Bytes × Std.HashMap ObjectKey Bytes) := do
  let current ← IO.FS.readBinFile (dir / "CURRENT")
  let mut map : Std.HashMap ObjectKey Bytes := {}
  for line in ← IO.FS.lines (dir / "manifest.txt") do
    match line.splitOn " " with
    | [space, hex] =>
      map := map.insert ⟨if space = "blob" then .blob else .record, ⟨hex⟩⟩
        (← IO.FS.readBinFile (dir / hex))
    | _ => pure ()
  return (current, map)

@[noinline, export m4_rd_seal_err]
def rdSealErr (r : SealedRoot) (h : Nat) : Nat :=
  let views := r.layout.views.set .entries { covered := h + 2 }
  let tampered := { r with layout := { r.layout with views } }
  let next :=
    { r.state with
      generation := r.state.generation + 1,
      counters := { r.state.counters with operation := h + 1 },
      authority := r.state.authority.pushMany
        [⟨h + 1, r.state.generation + 1, "request-replay", r.state.founder, [.audit 1]⟩] }
  match sealBatchMemo r.state.founder sha256 limits tampered next r.data 0 {} with
  | .error (.corrupt .graph) => 1
  | _ => 0

/-- One mode: `n2s A CASE TARGET` | `n3s A MODE` | `t1err H DIR` ⇒ (exit code, the
`m4-rd: … results=[cold…, warm…]` line; empty on a usage error). -/
def runMode (args : List String) (reps : List Nat := [0, 1]) : IO (UInt32 × String) := do
  let usage := "usage: n2s A chain|gap|dup|ooo newest|oldest|absent | n3s A a|b | t1err H DIR \
    [--plant-exit|--plant-once] [--status FILE]"
  match args with
  | ["n2s", aText, case, target] =>
    let some a := aText.toNat? | do IO.eprintln usage; return (2, "")
    let some k := (match target with
      | "newest" => some a | "oldest" => some 1 | "absent" => some (a + 1) | _ => none) | do
        IO.eprintln usage; return (2, "")
    let size ← IO.mkRef a
    let xs := Hist.ofList (attempts (← size.get) case)
    let r := row xs
    let latest ← IO.mkRef rdLatestAttempt
    let count ← IO.mkRef rdAttemptCount
    let evolve ← IO.mkRef rdAttemptEvolution
    let shape ← IO.mkRef rdRowShape
    let next := att (a + 1) 1 (a + 1)
    let mut seen : List Nat := []
    for _ in reps do
      seen := seen ++ [(← latest.get) xs k, (← count.get) xs k, (← evolve.get) xs next,
        (← shape.get) r k]
    return (0, s!"m4-rd: n2s A={a} case={case} target={target} results={seen}")
  | ["n3s", aText, mode] =>
    let some a := aText.toNat? | do IO.eprintln usage; return (2, "")
    unless mode = "a" ∨ mode = "b" do IO.eprintln usage; return (2, "")
    let size ← IO.mkRef a
    let s := heldState (← size.get) mode
    let c := heldUpdate (← size.get) mode
    let overflow ← IO.mkRef rdOverflow
    let mut seen : List Nat := []
    for _ in reps do
      seen := seen ++ [(← overflow.get) s c]
    return (0, s!"m4-rd: n3s A={a} mode={mode} results={seen}")
  | ["t1err", hText, dir] =>
    let some h := hText.toNat? | do IO.eprintln usage; return (2, "")
    let (current, map) ← loadStore dir
    let objects : ObjectObservations := fun key =>
      match map[key]? with | some b => .bytes b | none => .missing
    match (startup sha256 limits current objects).1 with
    | .error e => IO.eprintln s!"m4-rd: t1err startup failed: {repr e}"; return (1, "")
    | .ok r =>
      unless r.state.counters.operation = h do
        IO.eprintln s!"m4-rd: t1err store operation {r.state.counters.operation} ≠ H {h}"
        return (1, "")
      let err ← IO.mkRef rdSealErr
      let mut seen : List Nat := []
      for _ in reps do
        seen := seen ++ [(← err.get) r h]
      return (0, s!"m4-rd: t1err H={h} results={seen}")
  | _ => IO.eprintln usage; return (2, "")

/-- `runMode` + its line on stdout; `--status FILE` (last) also writes `<line> rc=<exit>` to
FILE as the final act (the runner's status check on the observed run: bpftrace's own exit code
never carries the probe's). Qualification plants: `--plant-exit` turns a clean exit into 3 after
the regions ran; `--plant-once` calls each region once. -/
def main (args : List String) : IO UInt32 := do
  let (args, status) := match args.reverse with
    | file :: "--status" :: rest => (rest.reverse, some file)
    | _ => (args, none)
  let (args, plant) := match args.reverse with
    | "--plant-exit" :: rest => (rest.reverse, "exit")
    | "--plant-once" :: rest => (rest.reverse, "once")
    | _ => (args, "")
  let (rc, line) ← runMode args (if plant = "once" then [0] else [0, 1])
  let rc : UInt32 := if plant = "exit" && rc == 0 then 3 else rc
  unless line.isEmpty do IO.println line
  if let some file := status then IO.FS.writeFile file s!"{line} rc={rc}\n"
  return rc
