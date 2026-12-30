import Fvapi.Store.A3Overlay
import FvapiRef.Store.Commands
import FvapiRef.Store.Model

/-! SW-A7 thin seam (`docs/contracts/U4A-storewalk.md` `| SW-A7 |`: "malformed shape/ordinal"):
the shipped twins `attemptAppendA7` (prestate attempt facts) + `updateShapeA7` / `admitShapeA7`
(the successor's appended attempt alone) on hand-built typed states, beside the frozen decisions
`AttemptAppend` + `Row.Shape` (the reviewed predicates, decided). A malformed attempt never reaches
the decision through the driver: the row-attempt codec refuses it first (researcher-32 T4) ⇒ this
in-process seam. Each case asserts twin = frozen = the expectation read off `AttemptEvolution` /
`Attempt.Shape` / `Row.Shape` (`Fvapi/Store/Model.lean`). OLD row R = attempts 1v1 (event 1), 2v1
(event 2), 1v2 (event 3): two numbers, number 1 with two versions, maximum 2. Exit 0 iff every case
passes. -/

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
  ⟨"founder", rowId k, .miss, ⟨some s!"spec-a7-{k}", none, none⟩, none, none, 0, 1⟩

/-- An active attempt (claimed 0, expires 100, not ended). -/
private def att (number version event : Nat) (claimed : Nat := 0) (expires : Nat := 100) :
    Attempt :=
  ⟨number, version, event, .active, claimed, expires, none⟩

private def row (revision : Nat) (attempts : List Attempt) : Row :=
  ⟨"founder", rowId 1, revision, origin 1, .beingProved, 1, none, Hist.ofList attempts, none,
    none, 1, 0⟩

/-- R's OLD revision. -/
private def old : Row := row 1 [att 1 1 1, att 2 1 2, att 1 2 3]

private def pre : State :=
  { store := zeros 32, generation := 1,
    counters := { operation := 1, request := 1, change := 1 }, founder := "founder",
    origins := Hist.ofList [origin 1], revisions := Hist.ofList [old] }

/-- The overlay the driver reads at `pre`: the point sidecars from startup's route; the twins read
`points.facts` alone. -/
private def ov : A3Overlay := ⟨{}, {}, {}, {}, PointSidecars.ofState pre, {}, {}, {}, {}⟩

private def upd (a : Option Attempt) (state : RowState := .beingProved)
    (reason : Option String := none) : Update :=
  ⟨claimCtx, rowId 1, 1, "claim", state, none, none, reason, a⟩

private def admission (a : Option Attempt) : Admission :=
  ⟨claimCtx, ⟨⟨"entry-a7", 1⟩, .null⟩, 1, .null, some (rowId 1, 1), a⟩

def main : IO UInt32 := do
  let bad ← IO.mkRef 0
  let check (name : String) (twin frozen want : Bool) : IO Unit := do
    if twin == want && frozen == want then IO.println s!"a7-seam {name} PASS"
    else
      IO.println s!"a7-seam {name} FAIL twin={twin} frozen={frozen} want={want}"
      bad.modify (· + 1)
  let max := maxNumber
  let append (name : String) (a : Attempt) (want : Bool) : IO Unit :=
    check s!"append-{name}" (attemptAppendA7 ov old a) (Decidable.decide (AttemptAppend old a)) want
  let shapeU (name : String) (u : Update) (want : Bool) : IO Unit :=
    check s!"update-{name}" (updateShapeA7 pre old u 0)
      (Decidable.decide (updateRow pre old u 0).Shape) want
  let shapeA (name : String) (a : Admission) (want : Bool) : IO Unit :=
    check s!"admit-{name}" (admitShapeA7 pre old a 0)
      (Decidable.decide (admitRow pre old a 0).Shape) want
  -- AttemptAppend: well-formed successors (a new number, the head number, a non-head number)
  append "new-number" (att 3 1 4) true
  append "head-number" (att 1 3 4) true
  append "nonhead-number" (att 2 2 4) true
  -- malformed shapes (`Attempt.Shape`): each conjunct alone, the evolution otherwise met
  append "number-zero" (att 0 1 4) false
  append "version-zero" (att 3 0 4) false
  append "event-zero" (att 3 1 0) false
  append "claimed-after-expires" (att 3 1 4 101 100) false
  append "expires-past-max" (att 3 1 4 0 (max + 1)) false
  append "ended-while-active" ⟨3, 1, 4, .active, 0, 100, some 50⟩ false
  append "released-not-ended" ⟨3, 1, 4, .released, 0, 100, none⟩ false
  append "ended-before-claimed" ⟨3, 1, 4, .released, 10, 100, some 5⟩ false
  append "ended-past-max" ⟨3, 1, 4, .released, 0, 100, some (max + 1)⟩ false
  append "released-ok" ⟨3, 1, 4, .released, 0, 100, some 50⟩ true
  -- malformed ordinals (`event = past.length + 1`)
  append "event-gap" (att 3 1 5) false
  append "event-repeat" (att 3 1 3) false
  append "event-first" (att 3 1 1) false
  -- evolution: a new number = maximum + 1 at version 1; an existing one = its newest event's
  -- version + 1 with the same claim window
  append "new-number-version-2" (att 3 2 4) false
  append "number-gap" (att 4 1 4) false
  append "head-version-skip" (att 1 4 4) false
  append "head-version-of-oldest" (att 1 2 4) false
  append "nonhead-from-head" (att 2 3 4) false
  append "head-claimed-moved" (att 1 3 4 1 100) false
  append "head-expires-moved" (att 1 3 4 0 101) false
  -- Row.Shape on the successor (update + attached admit): the appended attempt's shape + ordinal,
  -- every scalar conjunct kept
  shapeU "no-attempt" (upd none) true
  shapeU "appended-ok" (upd (some (att 3 1 4))) true
  shapeU "appended-shape-bad" (upd (some (att 3 1 4 101 100))) false
  shapeU "appended-ordinal-bad" (upd (some (att 3 1 5))) false
  shapeU "declined-without-reason" (upd none .declined) false
  shapeU "reason-without-declined" (upd none .beingProved (some "r")) false
  shapeU "declined-with-reason" (upd none .declined (some "r")) true
  let long := String.ofList (List.replicate 4097 'r')
  shapeU "reason-too-long" (upd none .declined (some long)) false
  shapeA "no-attempt" (admission none) true
  shapeA "appended-ok" (admission (some (att 3 1 4))) true
  shapeA "appended-shape-bad" (admission (some ⟨3, 1, 4, .active, 0, 100, some 50⟩)) false
  shapeA "appended-ordinal-bad" (admission (some (att 3 1 3))) false
  let n ← bad.get
  IO.println s!"a7-seam bad={n}"
  return if n == 0 then 0 else 1
