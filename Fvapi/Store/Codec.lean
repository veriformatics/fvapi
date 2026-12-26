import Fvapi.Store.Envelope
import Fvapi.Json.Decode
import Fvapi.Json.Size
import Fvapi.Hash.Sha256

namespace Fvapi.Store

open Fvapi.Json

/-- Exact byte addresses; HACL* remains the configured digest observation. -/
def sha256 (bytes : Bytes) : Digest := ⟨Fvapi.Hash.hex (Fvapi.Hash.sha256 bytes)⟩

def encodeRecord (kind : Kind) (p : Value) : Bytes := Fvapi.Json.print (makeEnvelope kind p)

/-- `encodeRecord` in a buffer of its exact size: a stored object keeps its buffer, and one grown by
pushes holds up to twice its bytes. -/
def encodeRecordExact (kind : Kind) (p : Value) : Bytes :=
  let value := makeEnvelope kind p
  Fvapi.Json.printTo (.emptyWithCapacity (Fvapi.Json.printSize value)) value

@[csimp] theorem encodeRecord_eq_exact : @encodeRecord = @encodeRecordExact := rfl

def encodeCurrent (value : Value) : Bytes := Fvapi.Json.print value

/-- Called only after complete J decode; a canonicality failure dominates unsupported headers. -/
def GenericValue (bytes : Bytes) (v : Value) : Prop :=
  bytes = Fvapi.Json.print v ∧ Denotes (envelopeSchema .object) v ∧
  (stringList (arrayAt v "requires")).Pairwise (fun a b => a < b)

instance (bytes : Bytes) (v : Value) : Decidable (GenericValue bytes v) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def decodePayload (expected : Kind) (v : Value) : Except ReadError Value :=
  if textAt v "format" ≠ "fvapi.store.v1" then
    .error (.unsupported (.format (textAt v "format")))
  else match kindOfName (textAt v "kind") with
  | none => .error (.unsupported (.kind (textAt v "kind")))
  | some kind =>
    if numberAt v "version" ≠ 1 then .error (.unsupported (.version (numberAt v "version")))
    else match stringList (arrayAt v "requires") with
    | name :: _ => .error (.unsupported (.feature name))
    | [] =>
      if kind ≠ expected then .error (.corrupt .expectedKind)
      else if PayloadAdmissible expected (field v "payload") then .ok (field v "payload")
      else .error (.corrupt .payload)

def decodeRecord (expected : Kind) (bytes : Bytes) : Except ReadError Value :=
  match Fvapi.Json.decode bytes with
  | .error _ => .error (.corrupt .genericEnvelope)
  | .ok value =>
    if GenericValue bytes value then decodePayload expected value
    else .error (.corrupt .genericEnvelope)

def decodeCurrent (bytes : Bytes) : Except ReadError Value :=
  match Fvapi.Json.decode bytes with
  | .error _ => .error (.corrupt .current)
  | .ok value =>
    if bytes = Fvapi.Json.print value ∧ Denotes currentSchema value then
      .ok value
    else .error (.corrupt .current)

/-- Acquisition failures stay distinct; blobs bypass the JSON codec after exact byte checks. -/
def readObject (hash : Hash) (ref : ObjectRef) (source : SourceRead) :
    Except ReadError ObjectValue :=
  if ¬ ref.Valid then .error (.corrupt .reference)
  else match source with
  | .missing | .wrongNode => .error (.corrupt .node)
  | .io operation errno secondary => .error (.io operation errno secondary)
  | .bytes bytes =>
    if bytes.size ≠ ref.bytes then .error (.corrupt .length)
    else if hash bytes ≠ ref.digest then .error (.corrupt .digest)
    else match ref with
    | .blob _ => .ok (.blob bytes)
    | .record r => (decodeRecord r.kind bytes).map (ObjectValue.record r.kind)

end Fvapi.Store
