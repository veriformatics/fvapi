import Fvapi.Store.Apply
import Fvapi.Store.OverflowNew
import FvapiRef.Store.Apply

/-! SW-A4 thin seam controls (`docs/contracts/U4A-storewalk.md` `| SW-A4 |`): the shipped
overflow twin `overflowingNew pre next command` on hand-built states (an overflow needs a value
past `maxNumber` = 2^53 − 1, beyond the driver's JSON integers). Each expected answer = the
contract's: the first overflowing field in the frozen order (operation, request, answer, change,
catalog, entry_revision, row_revision, miss_count, attempt_event, attempt_number,
attempt_version) or `none`. `attempt_event` past MAX needs MAX + 1 attempts (a `Hist`'s size is
its list's length) ⇒ theorem evidence alone (`FvapiProof.Store.A4Overflow.overflowingNew_eq`).
Raw parity: the frozen check (`overflowingOf`, startup replay's `replayTyped`) still names a
malformed OLD row; the twin's domain = a valid pre. Finalization: the twin answers a valid command
at generation MAX with `none` (the batch-level `.overflow "generation"` abort stays in
`finalizeOutcomes`). Exit 0 iff every case passes. -/

open Fvapi.Store Fvapi.Json

private def zeros (k : Nat) : String := String.ofList (List.replicate k '0')

private def blob0 : BlobRef := ⟨⟨zeros 64⟩, 0⟩

/-- A `claim` request context that passes `Context.Valid "claim"` + `Context.CallerBound`. -/
private def claimCtx : Context :=
  ⟨⟨"founder", "principal", "key", blob0, blob0⟩, 0,
    jsonObject [("caller_id", .str "founder"), ("route", .str "claim"), ("body_mode", .str "json"),
      ("captures", blobValue blob0), ("query", blobValue blob0), ("body", blobValue blob0)]⟩

private def rowId (k : Nat) : String := zeros 31 ++ toString k

private def origin (k : Nat) : Origin :=
  ⟨"founder", rowId k, .miss, ⟨some s!"spec-a4-{k}", none, none⟩, none, none, 0, 1⟩

private def att (number version event : Nat) : Attempt :=
  ⟨number, version, event, .active, 0, 100, none⟩

private def row (k revision count : Nat) (attempts : List Attempt) : Row :=
  ⟨"founder", rowId k, revision, origin k, .beingProved, count, none, Hist.ofList attempts, none,
    none, 1, 0⟩

private def bumped : Counters := { operation := 2, request := 2, change := 2 }

/-- pre: one OLD row R (revision 1, count 1, one attempt). -/
private def pre (generation : Nat := 1) : State :=
  { store := zeros 32, generation := generation,
    counters := { operation := 1, request := 1, change := 1 }, founder := "founder",
    origins := Hist.ofList [origin 1], revisions := Hist.ofList [row 1 1 1 [att 1 1 1]] }

/-- next = s + the NEW rows + the bumped counters. -/
private def grow (s : State) (rows : List Row) (counters : Counters := bumped) : State :=
  { s with counters := counters, revisions := s.revisions ++ rows }

private def upd (a : Option Attempt) : Command :=
  .update ⟨claimCtx, rowId 1, 1, "claim", .beingProved, none, none, none, a⟩

/-- R's NEW revision with the appended attempt `a` (the claim's effect). -/
private def claimed (a : Attempt) : Row := row 1 2 1 [att 1 1 1, a]

/-- R's NEW revision with no appended attempt, its revision and count given. -/
private def bare (revision count : Nat) : Row := row 1 revision count [att 1 1 1]

private def admission (expected : Nat) (attached : Bool) (attempt : Option Attempt := none) :
    Command :=
  .admit ⟨claimCtx, ⟨⟨"entry-a4", 1⟩, .null⟩, expected, .null,
    if attached then some (rowId 1, 1) else none, attempt⟩

private def setCounter (name : String) (n : Nat) (c : Counters) : Counters :=
  match name with
  | "operation" => { c with operation := n }
  | "request" => { c with request := n }
  | "answer" => { c with answer := n }
  | "change" => { c with change := n }
  | _ => { c with catalog := n }

/-- The twin on `pre` + `rows` pushed, under `counters`. -/
private def twin (rows : List Row) (c : Command) (counters : Counters := bumped)
    (s : State := pre) : Option String :=
  overflowingNew s (grow s rows counters) c

def main : IO UInt32 := do
  let bad ← IO.mkRef 0
  let check (name : String) (got want : Option String) : IO Unit := do
    if got == want then IO.println s!"a4-seam {name} PASS"
    else
      IO.println s!"a4-seam {name} FAIL got={got} want={want}"
      bad.modify (· + 1)
  let max := maxNumber
  let ok := att 2 1 2
  let big := att (max + 1) (max + 1) 2
  -- none: a valid NEW revision with its appended attempt
  check "none" (twin [claimed ok] (upd (some ok))) none
  -- the five counters at MAX (none) and past it (the field)
  for name in ["operation", "request", "answer", "change", "catalog"] do
    check s!"{name}-at-max" (twin [claimed ok] (upd (some ok)) (setCounter name max bumped)) none
    check s!"{name}-past-max"
      (twin [claimed ok] (upd (some ok)) (setCounter name (max + 1) bumped)) (some name)
  -- entry_revision: `.admit expected = MAX` (inclusive), detached (no NEW row)
  check "entry-revision-at-max" (twin [] (admission max false)) (some "entry_revision")
  check "entry-revision-below-max" (twin [] (admission (max - 1) false)) none
  -- row_revision + miss_count on the NEW revision
  check "row-revision-at-max" (twin [bare max 1] (upd none)) none
  check "row-revision-past-max" (twin [bare (max + 1) 1] (upd none)) (some "row_revision")
  check "miss-count-at-max" (twin [bare 2 max] (upd none)) none
  check "miss-count-past-max" (twin [bare 2 (max + 1)] (upd none)) (some "miss_count")
  -- the appended attempt's number + version
  for (label, a, want) in [("attempt-number-at-max", att max 1 2, none),
      ("attempt-number-past-max", att (max + 1) 1 2, some "attempt_number"),
      ("attempt-version-at-max", att 2 max 2, none),
      ("attempt-version-past-max", att 2 (max + 1) 2, some "attempt_version")] do
    check label (twin [claimed a] (upd (some a))) want
  -- an attached admit carrying an attempt (no blind case drives it: researcher-31 T3)
  check "admit-attached-attempt-ok" (twin [claimed ok] (admission 1 true (some ok))) none
  check "admit-attached-attempt-past-max"
    (twin [claimed (att (max + 1) 1 2)] (admission 1 true (some (att (max + 1) 1 2))))
    (some "attempt_number")
  -- simultaneous candidates: the first in the frozen order
  check "tie-counter-before-row"
    (twin [bare (max + 1) 1] (upd none) (setCounter "operation" (max + 1) bumped))
    (some "operation")
  check "tie-revision-before-count" (twin [bare (max + 1) (max + 1)] (upd none))
    (some "row_revision")
  check "tie-number-before-version" (twin [claimed big] (upd (some big))) (some "attempt_number")
  check "tie-entry-before-row" (twin [bare (max + 1) 1] (admission max true))
    (some "entry_revision")
  -- raw malformed OLD parity: a second OLD row Q past MAX
  let bad0 : State := { (pre) with
    origins := Hist.ofList [origin 1, origin 2]
    revisions := Hist.ofList [row 1 1 1 [att 1 1 1], row 2 (max + 1) 1 []] }
  check "malformed-old-twin-domain" (twin [claimed ok] (upd (some ok)) bumped bad0) none
  check "malformed-old-frozen-raw" (overflowingOf (grow bad0 [claimed ok]) (upd (some ok)))
    (some "row_revision")
  let facts : Facts := ⟨1, []⟩
  check "replay-valid-pre-accepted" ((replayTyped (pre) (upd (some ok)) facts).map fun _ => "ok")
    (some "ok")
  check "replay-malformed-old-refused" ((replayTyped bad0 (upd (some ok)) facts).map fun _ => "ok")
    none
  -- finalization stays distinct: the twin ignores the generation
  check "generation-max-twin-none" (twin [claimed ok] (upd (some ok)) bumped (pre max)) none
  let n ← bad.get
  IO.println s!"a4-seam bad={n}"
  return if n == 0 then 0 else 1
