import Fvapi.Bundle.Take
import Fvapi.Client.Curl

/-! Archives + pieces: from the cache where they are there whole, else from the service (contract
U9 C1, D5). Nothing counts before its size + SHA-256 are what its reference says. -/
namespace Fvapi.Client

open Fvapi.Bundle (Archive.limit Bytes Export Manifest.piece pieceCounts)

/-- The service is needed now: what is not set ends the run. -/
def Settings.needs (settings : Settings) : Flow Service :=
  match settings.service with
  | .ok service => .done service
  | .error why => .stop (.usage why)

/-- What the service gives for one object. -/
inductive Given where
  | whole (bytes : Bytes)
  /-- It said one thing + has another, or nothing. -/
  | lacking (why : String)
  | ended (told : Told)

/-- `promised`: the service itself has named this object, so to have none breaks its word; `short`:
to have a longer one than there can be breaks it too. -/
def Given.of (service : Service) (promised short : Bool) (fits : Bytes → Bool) : Heard → Given
  | .answer 200 (.bytes bytes) =>
    if fits bytes then .whole bytes else .lacking "the service sent other bytes than the name says"
  | heard@(.answer 404 _) =>
    if promised then .lacking "the service has no such object" else .ended (heard.told service)
  | heard@(.long most) =>
    if short then .lacking (Heard.tooLong most) else .ended (heard.told service)
  | heard => .ended (heard.told service)

/-- What the cache has under a name that says something else is deleted (C1). -/
def cleared (sha256 : String) (kept : Option Bytes) : Flow Unit :=
  if kept.isSome then Flow.put (.forget sha256) else return ()

/-- An archive by its name, or why the service's word does not hold. -/
def archive (settings : Settings) (promised : Bool) (sha256 : String) (fits : Bytes → Bool)
    (short : Bool := false) : Flow (Except String Bytes) := do
  let kept ← Flow.put (.kept sha256)
  match kept.filter fits with
  | some bytes => return .ok bytes
  | none =>
    cleared sha256 kept
    let service ← settings.needs
    let heard ← ask service
      { route := .bundle, path := "/v1/bundles/" ++ sha256, most := Archive.limit }
    match Given.of service promised short fits heard with
    | .whole bytes =>
      Flow.put (.keep sha256 bytes)
      return .ok bytes
    | .lacking why => return .error why
    | .ended told => .stop told

/-- Where an object lies in the cache (C1). -/
def objectPath (cache sha256 : String) : String :=
  cache ++ "/objects/" ++ String.ofList (sha256.toList.take 2) ++ "/" ++
    String.ofList (sha256.toList.drop 2)

/-- The places of the export whose pieces the cache lacks. -/
def absent (hash : Bytes → String) (each : Export) : List Nat → Flow (List Nat)
  | [] => return []
  | place :: places => do
    let kept ← Flow.put (.kept (each.pieces.getD place ""))
    if kept.any (pieceCounts hash each place) then absent hash each places
    else
      cleared (each.pieces.getD place "") kept
      return place :: (← absent hash each places)

/-- Lists of four, the last one shorter. -/
def fours {α : Type} : List α → List (List α)
  | a :: b :: c :: d :: rest => [a, b, c, d] :: fours rest
  | [] => []
  | rest => [rest]

/-- What came whole goes into the cache, whatever the others did (B6); the first other end. -/
def keepAll : List (String × Given) → Flow (Option Given)
  | [] => return none
  | (sha256, .whole bytes) :: rest => do
    Flow.put (.keep sha256 bytes)
    keepAll rest
  | (_, other) :: rest => do
    let _ ← keepAll rest
    return some other

/-- These places, four side by side; or why one of them cannot be had. -/
def fetchPieces (hash : Bytes → String) (service : Service) (sha256 : String) (each : Export) :
    List (List Nat) → Flow (Option String)
  | [] => return none
  | batch :: batches => do
    let name (place : Nat) := each.pieces.getD place ""
    let heard ← exchange service [1, 2] (batch.map fun place =>
      { route := .bundle, path := "/v1/bundles/" ++ sha256 ++ "/pieces/" ++ name place,
        most := Manifest.piece })
    let given := (batch.zip heard).map fun (place, heard) =>
      (name place, Given.of service true false (pieceCounts hash each place) heard)
    match ← keepAll given with
    | none => fetchPieces hash service sha256 each batches
    | some (.ended told) => .stop told
    | some (.lacking why) => return some why
    | some (.whole _) => return some "a piece was lost"

/-- The cache has all pieces of this export of the archive `sha256` now; or why not. -/
def gathered (hash : Bytes → String) (settings : Settings) (sha256 : String) (each : Export) :
    Flow (Option String) := do
  let missing ← absent hash each (List.range each.pieces.length)
  if missing.isEmpty then return none
  let service ← settings.needs
  fetchPieces hash service sha256 each (fours missing)

/-- X lies in one piece in the run's directory now: its sum; or why not. -/
def exported (hash : Bytes → String) (settings : Settings) (sha256 : String) (each : Export) :
    Flow (Except String Sum) := do
  match ← gathered hash settings sha256 each with
  | some why => return .error why
  | none => return .ok (← Flow.put (.join each.pieces))

end Fvapi.Client
