import Fvapi.Bundle.Read

/-! What a client looks at before it uses what came (contract `docs/contracts/U8-bundles.md` D1 +
D3). `hash` = SHA-256 in small hex digits. -/
namespace Fvapi.Bundle

open Fvapi.Json (Value)

/-- Is this the object of that size + SHA-256, none of them absurd? -/
def counts (hash : Bytes → String) (most bytes : Nat) (sha256 : String) (object : Bytes) : Bool :=
  object.size == bytes && 0 < bytes && bytes ≤ most && hash object == sha256

/-- Is this the archive of that size + SHA-256? -/
def archiveCounts (hash : Bytes → String) (bytes : Nat) (sha256 : String) (archive : Bytes) :
    Bool :=
  counts hash Archive.limit bytes sha256 archive

/-- Is this the piece at `place` of the export? -/
def pieceCounts (hash : Bytes → String) (each : Export) (place : Nat) (object : Bytes) : Bool :=
  match each.pieces[place]? with
  | none => false
  | some sha256 => counts hash Manifest.piece (Manifest.sizeAt each place) sha256 object

/-- Are these the pieces from `place` on, none missing, none too many? -/
def piecesCount (hash : Bytes → String) (each : Export) (place : Nat) : List Bytes → Bool
  | [] => place == each.pieces.length
  | object :: rest => pieceCounts hash each place object && piecesCount hash each (place + 1) rest

def join (objects : List Bytes) : Bytes := objects.foldl (· ++ ·) .empty

/-- Are these all pieces of the export, + do they make it? -/
def exportCounts (hash : Bytes → String) (each : Export) (objects : List Bytes) : Bool :=
  let whole := join objects
  piecesCount hash each 0 objects && whole.size == each.bytes && hash whole == each.sha256

/-- Does an answer's member `bundle` speak of this archive: its name, its size, the sizes of its
files? (Its path follows from the name by the wire's own rule.) -/
def refers (hash : Bytes → String) (archive : Bytes) (bundle : Bundle) (answer : Value) : Bool :=
  let said := (answer.get? "bundle").getD .null
  decide (said.get? "sha256" = some (.str (hash archive))) &&
    decide (said.get? "packed_bytes" = some (.int archive.size)) &&
    decide (said.get? "unpacked_bytes" = some (.int (unpacked bundle)))

/-- Is this bundle the one of the lookup's hit? -/
def hitAgrees (hash : Bytes → String) (archive : Bytes) (bundle : Bundle) (hit : Value) : Bool :=
  decide (hit.get? "entry" = bundle.manifest.entry.get? "id") &&
    decide (hit.get? "revision" = bundle.manifest.entry.get? "revision") &&
    refers hash archive bundle hit

/-- Is the entry revision that the service shows the one of the bundle, member by member? -/
def entryAgrees (hash : Bytes → String) (archive : Bytes) (bundle : Bundle) (revision : Value) :
    Bool :=
  Manifest.entryFields.all (fun (name, _, _) =>
    decide (revision.get? name = bundle.manifest.entry.get? name)) &&
    refers hash archive bundle revision

end Fvapi.Bundle
