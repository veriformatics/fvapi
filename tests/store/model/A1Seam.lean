import Fvapi.Store.A3Overlay
import FvapiRef.Store.Commands
import FvapiRef.Store.GraphBy
import FvapiRef.Store.ProposalBy

/-! SW-A1 thin seam (`docs/contracts/U4A-storewalk.md` `| SW-A1 |`: "an invalid raw tuple outside
the fast domain"): the shipped twins `issueEntryRetainedA1` (C07 through the exact tuple parse
`entryKeyOf?`), `deliveryBindingA1` (P17 by key), `deliveryDuplicateA1` (the printed-receipt set),
`entryAtA1` and `latestEntryRevisionA1` over the sidecars startup's route builds
(`PointSidecars.ofState`; the `.entryHeads` chunks by K2's own edit rule), beside the frozen
`IssueEntryRetained` / `deliveryBinding` / the delivery `any` / `entryAt` / `latestEntryRevision`.
A malformed tuple never reaches C07 or P17 through the driver: the delivery-receipt codec refuses
it first (researcher-34 T8) ⇒ this in-process seam. Each case asserts twin = frozen = the
expectation read off C07's literal tuple (`Fvapi/Store/Commands.lean` `IssueEntryRetained`:
exactly `.obj [("id", .str id), ("revision", .int revision)]`). `dup` = an invalid state holding
two entries of one identity (unreachable natively: valid states hold unique identities): the map
answers the OLDEST = `entryAt`'s `Hist.find?`. `rank` = the admission guard at the maximum revision
(E-A35: after the prior CAS, the duplicate + derived-next checks do not apply at expected =
2^53 − 1; no native route holds such an entry): `conflictsBy` over the overlay's and over the frozen
reads. Exit 0 iff every case passes. -/

open Fvapi.Store Fvapi.Json

private def zeros (k : Nat) : String := String.ofList (List.replicate k '0')

private def blob (k : Nat) : BlobRef := ⟨⟨zeros 63 ++ toString k⟩, k⟩

private def entry (id : String) (revision : Nat) (terms : String) (archive : Nat := revision) :
    Entry :=
  ⟨⟨id, revision⟩, jsonObject [("terms", .str terms), ("archive", blobValue (blob archive))]⟩

/-- Entries e@1, e@2, f@1: unique identities (a valid shape). -/
private def pre : State :=
  { store := zeros 32, generation := 1, counters := {}, founder := "founder",
    entries := Hist.ofList [entry "e" 1 "t1", entry "e" 2 "t2", entry "f" 1 "t3"] }

private def tuple (id : String) (revision : Int) : Value :=
  .obj [("id", .str id), ("revision", .int revision)]

private def receipt (t : Value) (terms : String := "t1") (archive : Nat := 1) : Value :=
  .obj [("entry", t), ("terms", .str terms), ("offered", .arr [blobValue (blob archive)])]

/-- The invalid twin-identity state: e@1 twice, the older one first (payloads differ). -/
private def dup : State :=
  { pre with entries := Hist.ofList [entry "e" 1 "old", entry "e" 1 "new"] }

/-- One delivery event: the e@1 receipt. -/
private def delivered : State :=
  { pre with deliveries := Hist.ofList [(0, receipt (tuple "e" 1))] }

/-- Heads by K2's own edit rule (`A3Overlay.extend`'s fold); `top` holds a revision at MAX (no
native route reaches it). -/
private def heads (es : List Entry) : IndexChunks :=
  es.foldl (IndexChunks.applyEntry .entryHeads) {}

private def top : State :=
  { pre with entries := Hist.ofList [entry "e" 1 "t1", entry "e" maxNumber "tm"] }

/-- `top` one revision lower: both checks apply. -/
private def below : State :=
  { pre with entries := Hist.ofList [entry "e" 1 "t1", entry "e" (maxNumber - 1) "tb"] }

private def admission (revision expected : Nat) : Command :=
  .admit ⟨⟨⟨"c", "c", "k", blob 1, blob 2⟩, 0, .null⟩, entry "e" revision "tx" 1, expected, .null,
    none, none⟩

private def ovOf (s : State) : A3Overlay :=
  ⟨{}, {}, {}, {}, PointSidecars.ofState s, heads s.entries.newest.reverse, {}, {}, {}⟩

private def world : World := ⟨fun _ => none, fun _ => none⟩

/-! The isolated P17 sites (reviewer-44 N1): a site-2 negative natively needs a separately reached
receipt whose earlier conjunctions pass; no such route was found (Graph.lean commandValues,
Prepare.lean's NEW delivery record and the effect schema's receipt ref name the command's own
receipt; measured: deliveryBindingA1 = 2 per issue at 8 and 32 OLD receipts) ⇒ these cases = a
labelled seam, not driver reach. Site 1 = `crossRecordA1` on the decoded command value, site 2 =
`recordCrossValidA1` on its stored bytes, each beside the frozen site over `pre`; a schema-valid
receipt whose audit + answer conjunctions pass (`exact` = the control: another false = P17's). -/

private def recRef (k : Kind) : Value := refValue ⟨k, ⟨zeros 64⟩, 1⟩

private def bound : List (String × Value) :=
  [("caller_id", .str "founder"), ("principal", .str "founder"), ("credential_id", .str "key-1"),
    ("scope", blobValue (blob 7)), ("policy", blobValue (blob 8))]

private def fullReceipt (t : Value) (terms : String := "t1") (archive : Nat := 1) : Value :=
  jsonObject (bound ++ [("event", .str "reference_issued"), ("request", recRef .requestRecord),
    ("entry", t), ("offered", .arr [blobValue (blob archive)]), ("terms", .str terms),
    ("profile", recRef .verificationProfile), ("at_ms", .int 0)])

/-- Every record reference resolves to the request audit carrying the receipt's five bound
fields. -/
private def auditWorld : World := ⟨fun _ => none, fun _ => some (jsonObject bound)⟩

private def gen0 : GenOracle := fun _ _ => none

private def hash0 : Hash := fun _ => ⟨zeros 64⟩

private def stored (p : Value) : CacheEntry :=
  ⟨⟨.record, ⟨zeros 64⟩⟩, encodeRecord .deliveryReceipt p, .gray⟩

def main : IO UInt32 := do
  let bad ← IO.mkRef 0
  let check (name : String) (twin frozen want : Bool) : IO Unit := do
    if twin == want && frozen == want then IO.println s!"a1-seam {name} PASS"
    else
      IO.println s!"a1-seam {name} FAIL twin={twin} frozen={frozen} want={want}"
      bad.modify (· + 1)
  let ov := ovOf pre
  let ent := fun k => ov.points.entries.get? k
  let c07 (name : String) (t : Value) (want : Bool) : IO Unit :=
    check s!"c07-{name}" (issueEntryRetainedA1 ov (.obj [("entry", t)]))
      (Decidable.decide (IssueEntryRetained pre (.obj [("entry", t)]))) want
  let p17 (name : String) (payload : Value) (want : Bool) : IO Unit :=
    check s!"p17-{name}" (deliveryBindingA1 ent world payload) (deliveryBinding pre world payload)
      want
  c07 "exact" (tuple "e" 1) true
  c07 "exact-newer" (tuple "e" 2) true
  c07 "absent-revision" (tuple "e" 3) false
  c07 "absent-id" (tuple "g" 1) false
  c07 "reordered" (.obj [("revision", .int 1), ("id", .str "e")]) false
  c07 "extra-member" (.obj [("id", .str "e"), ("revision", .int 1), ("x", .null)]) false
  c07 "missing-revision" (.obj [("id", .str "e")]) false
  c07 "negative-revision" (tuple "e" (-1)) false
  c07 "string-revision" (.obj [("id", .str "e"), ("revision", .str "1")]) false
  c07 "int-id" (.obj [("id", .int 1), ("revision", .int 1)]) false
  c07 "duplicate-member" (.obj [("id", .str "e"), ("id", .str "e"), ("revision", .int 1)]) false
  c07 "null" .null false
  c07 "array" (.arr [.str "e", .int 1]) false
  p17 "exact" (receipt (tuple "e" 1)) true
  p17 "exact-newer" (receipt (tuple "e" 2) "t2" 2) true
  p17 "terms" (receipt (tuple "e" 1) "t2") false
  p17 "offer" (receipt (tuple "e" 1) "t1" 2) false
  p17 "absent" (receipt (tuple "e" 3)) false
  p17 "reordered" (receipt (.obj [("revision", .int 1), ("id", .str "e")])) false
  p17 "extra-member"
    (receipt (.obj [("id", .str "e"), ("revision", .int 1), ("x", .null)])) false
  p17 "negative-revision" (receipt (tuple "e" (-1))) false
  p17 "null" (receipt .null) false
  let site (name : String) (p : Value) (want : Bool) : IO Unit := do
    check s!"site1-{name}" (crossRecordA1 gen0 ent hash0 pre auditWorld .deliveryReceipt p)
      (crossRecordBy gen0 hash0 pre auditWorld .deliveryReceipt p) want
    check s!"site2-{name}" (recordCrossValidA1 gen0 ent hash0 pre auditWorld (stored p))
      (recordCrossValidBy gen0 hash0 pre auditWorld (stored p)) want
  site "exact" (fullReceipt (tuple "e" 1)) true
  site "terms" (fullReceipt (tuple "e" 1) "t2") false
  site "offer" (fullReceipt (tuple "e" 1) "t1" 2) false
  site "absent" (fullReceipt (tuple "e" 3)) false
  let rov := ovOf delivered
  let dupe (name : String) (r : Value) (want : Bool) : IO Unit :=
    check s!"dup-{name}" (deliveryDuplicateA1 rov r)
      (delivered.deliveries.any fun pair => Decidable.decide (pair.2 = r)) want
  dupe "same" (receipt (tuple "e" 1)) true
  dupe "other-terms" (receipt (tuple "e" 1) "t2") false
  dupe "other-entry" (receipt (tuple "e" 2)) false
  dupe "member-order" (.obj [("terms", .str "t1"), ("entry", tuple "e" 1),
    ("offered", .arr [blobValue (blob 1)])]) false
  let cas (name : String) (s : State) (id : String) (want : Nat) : IO Unit :=
    check s!"cas-{name}" (latestEntryRevisionA1 (ovOf s) id == want)
      (latestEntryRevision s id == want) true
  cas "latest" pre "e" 2
  cas "single" pre "f" 1
  cas "absent" pre "g" 0
  cas "max" top "e" maxNumber
  let rank (name : String) (s : State) (revision expected : Nat) (want : Option Error) : IO Unit :=
    let conflict := fun o => conflictsBy o (admission revision expected)
    check s!"rank-{name}" (Decidable.decide (conflict (a3Oracle s (ovOf s)) = want))
      (Decidable.decide (conflict (StateOracle.frozen s) = want)) true
  rank "max-held" top maxNumber maxNumber none
  rank "max-absent" top 2 maxNumber none
  rank "max-stale" pre 3 maxNumber (some .revisionConflict)
  rank "below-held" below (maxNumber - 1) (maxNumber - 1) (some .duplicate)
  rank "below-gap" below 2 (maxNumber - 1) (some .revisionConflict)
  rank "below-last" below maxNumber (maxNumber - 1) none
  let terms (o : Option Entry) : Option String := o.map (textAt ·.payload "terms")
  let dov := ovOf dup
  check "entryAt-oldest-dup" (terms (entryAtA1 dov ⟨"e", 1⟩) == some "old")
    (terms (entryAt dup ⟨"e", 1⟩) == some "old") true
  check "entryAt-hit" (terms (entryAtA1 ov ⟨"e", 2⟩) == some "t2")
    (terms (entryAt pre ⟨"e", 2⟩) == some "t2") true
  check "entryAt-absent" (entryAtA1 ov ⟨"e", 3⟩).isNone (entryAt pre ⟨"e", 3⟩).isNone true
  let n ← bad.get
  IO.println s!"a1-seam bad={n}"
  return if n == 0 then 0 else 1
