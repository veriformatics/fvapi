import Fvapi.Check.Order
import Fvapi.Lookup

/-! What a running store has for a check, what goes on record of it + what is told, all made
together (`docs/contracts/U10-check.md` E2–E4, F1). Pure: `Fvapi.Serve.Checking` hands it the
engine + the checker's program. -/
namespace Fvapi.Check

open Fvapi.Json Fvapi.Store
open Fvapi.Lookup (SealedRoot.revision?)

/-- A check as its route hands it on. -/
structure Ask where
  /-- What stands in the path, where that can be an entry's name. -/
  id : Option String
  spec : String
  revision : Nat
  input : Store.Bytes
  /-- A command's `context` (V04a): who asks, since when, for what; `sources` = what it names. -/
  context : Value
  sources : List Session.Source

/-! ## Before the program runs (E2) -/

inductive Found where
  | refused (why : Wire.Failure)
  | checker (entry : Entry) (declaration : String)

/-- The checker that the caller expects, or why there is none. -/
def look (root : SealedRoot) (ask : Ask) : Found :=
  match ask.id.filter fun id => (root.chunks.entryHeads.find? [.text id]).isSome with
  | none => .refused .missingEntry
  | some id => match SealedRoot.revision? root id (some ask.revision) with
    | none => .refused .checkerBindingMismatch
    | some entry => match member entry.payload "checker" with
      | none => .refused .noChecker
      | some checker =>
        if textAt checker "spec_id" = ask.spec then .checker entry (textAt checker "declaration")
        else .refused .checkerBindingMismatch

/-- A later root has this very entry for it: a revision never goes, but for another store. -/
def stands (ask : Ask) (entry : Entry) (root : SealedRoot) : Bool :=
  match look root ask with
  | .checker again _ => again = entry
  | .refused _ => false

/-! ## What came of it -/

/-- How the verdict is known (D4). -/
inductive Known where
  /-- By a certificate of this SHA-256 that has passed here. -/
  | certificate (sha256 : String)
  | compiled
  /-- A certificate was made + refused. -/
  | failed
  deriving DecidableEq, Repr

/-- The causes that say no to a certificate; every other one says that nobody knows. -/
def refusals : List String := ["kernel_rejected", "challenge_mismatch", "forbidden_axiom"]

/-- What was tried → how the verdict is known; `none` = nothing was. -/
def knownBy : Option Tried → Known
  | none => .compiled
  | some one =>
    if one.causes.any refusals.contains then .failed
    else match one.causes, one.sha256 with
      | [], some sha256 =>
        if Wire.ScalarAccepts .sha256 (.str sha256) then .certificate sha256 else .compiled
      | _, _ => .compiled

structure Made where
  verdict : FvapiKit.Verdict
  output : Value
  known : Known

/-- What the store has of a certificate: its name. The certificate lies beside the store (F1). -/
def certificateRecord (sha256 : String) : Store.Bytes :=
  Json.print (.object [("export_sha256", .str sha256), ("format", .str "fvapi.certificate.v1")])

def blobOf (hash : Hash) (bytes : Store.Bytes) : BlobRef := ⟨hash bytes, bytes.size⟩

/-! ## What goes on record -/

/-- Everything of a command but the root that it is applied to: only the owner's turn knows that. -/
structure Draft where
  sources : List Session.Source
  members : List (String × Value)

/-- A command made on the owner's turn names the root that it finds there. -/
def basisOf (state : State) : List (String × Value) := [
  ("store_id", .str state.store), ("generation", .int state.generation),
  ("operation", .int state.counters.operation), ("catalog_revision", .int state.counters.catalog)]

def Draft.over (draft : Draft) (state : State) : Value :=
  .object (draft.members ++ [("basis", .object (basisOf state)),
    ("expected_catalog_revision", .int state.counters.catalog)])

/-- C04. -/
def draft (hash : Hash) (root : SealedRoot) (ask : Ask) (entry : Entry) (made : Made) :
    Except RuntimeError Draft := do
  let output := Json.print made.output
  let blob (bytes : Store.Bytes) := blobValue (blobOf hash bytes)
  let certificate := match made.known with
    | .certificate sha256 => some (certificateRecord sha256)
    | _ => none
  let verification := match made.known, certificate with
    | .failed, _ => .object [("status", .str "failed")]
    | _, some record =>
      .object [("status", .str "kernel_certificate"), ("certificate", blob record)]
    | _, none => .object [("status", .str "compiled_evaluation")]
  let members := [("type", .str "check-answer"), ("context", ask.context),
    ("entry", entryValue entry.identity), ("spec_id", .str ask.spec),
    ("input", blob ask.input), ("output", .object [("format", .str "fvapi.check-output.v1"),
      ("version", .int 1), ("blob", blob output)]),
    ("verdict", .str (word made.verdict)),
    ("coverage", field (field entry.payload "checker") "coverage"),
    ("verification", verification)]
  let receipt ← Lookup.receipt hash root entry (.object members) (certificate.map blob).toList
  return {
    sources := ask.sources ++ .blob output :: (certificate.map .blob).toList ++
      [.record .deliveryReceipt receipt]
    members := members ++
      [("issuance", refValue ⟨.deliveryReceipt, hash receipt, receipt.size⟩)] }

/-- C08, over this very root. -/
def refusal (ask : Ask) (why : Wire.Failure) (state : State) : Value :=
  let error := (Wire.renderError .check why).getD ⟨500, "internal"⟩
  .object [("type", .str "semantic-failure"), ("context", ask.context), ("route", .str "check"),
    ("status", .int error.status), ("outcome", .str error.code),
    ("basis", .object (basisOf state ++
      [("decision_operation", .int state.counters.operation)]))]

/-! ## On the owner's turn: the same look at the root that is there -/

/-- An entry has come since the first look. -/
def stale : Value := .object [("tag", .str "stale_basis")]

def settling (ask : Ask) (entry : Entry) (draft : Draft) (root : SealedRoot) :
    Except Value (List Session.Source × Value) :=
  if stands ask entry root then .ok (draft.sources, draft.over root.state) else .error stale

def refusing (ask : Ask) (why : Wire.Failure) (root : SealedRoot) :
    Except Value (List Session.Source × Value) :=
  match look root ask with
  | .refused again =>
    if again = why then .ok (ask.sources, refusal ask why root.state) else .error stale
  | .checker .. => .error stale

/-- The state whose numbers are the longest: what a turn makes costs no more than over this one. -/
def widest (state : State) : State :=
  { state with
    generation := maxNumber
    counters := { state.counters with operation := maxNumber, catalog := maxNumber } }

/-! ## What is told (E4) -/

def verificationValue : Known → Value
  | .certificate sha256 => .object [("status", .str "kernel_certificate"),
      ("label", .str "kernel certificate"), ("certificate", .object [
        ("export_sha256", .str sha256), ("path", .str ("/v1/bundles/" ++ sha256))])]
  | .compiled => .object [("status", .str "compiled_evaluation"),
      ("label", .str "compiled evaluation (trusts the Lean compiler)")]
  | .failed => .object [("status", .str "failed"), ("label", .str "verification failed")]

def reply (hash : Hash) (ask : Ask) (entry : Entry) (made : Made) : Value :=
  .object [("verdict", .str (word made.verdict)), ("output", made.output),
    ("input_sha256", .str (hash ask.input).hex), ("verification", verificationValue made.known),
    ("coverage", field (field entry.payload "checker") "coverage"),
    ("entry", .str entry.identity.id), ("revision", .int entry.identity.revision),
    ("bundle", Lookup.bundle entry.payload)]

/-! ## The certificate's name among a caller's answers (F3) -/

/-- Has one of this caller's answers a certificate of this name? The newest first. -/
def owns (hash : Hash) (state : State) (caller sha256 : String) : Bool :=
  let record := blobOf hash (certificateRecord sha256)
  state.answers.newest.any fun answer => answer.caller == caller &&
    match answer.result with
    | .check _ _ _ _ _ _ (.certificate named) => named == record
    | _ => false

end Fvapi.Check
