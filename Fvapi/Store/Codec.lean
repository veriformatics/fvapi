import Fvapi.Store.Envelope
import Fvapi.Json.Decode
import Fvapi.Hash.Sha256

namespace Fvapi.Store

open Fvapi.Json

/-- Exact byte addresses; HACL* remains the configured digest observation. -/
def sha256 (bytes : Bytes) : Digest := ⟨Fvapi.Hash.hex (Fvapi.Hash.sha256 bytes.toByteArray)⟩

def encodeRecord (kind : Kind) (p : Value) : Bytes :=
  (Fvapi.Json.print (makeEnvelope kind p)).data.toList

def encodeCurrent (value : Value) : Bytes := (Fvapi.Json.print value).data.toList

/-- Called only after complete J decode; a canonicality failure dominates unsupported headers. -/
def GenericValue (bytes : Bytes) (v : Value) : Prop :=
  bytes = (Fvapi.Json.print v).data.toList ∧ Denotes (envelopeSchema .object) v ∧
  (stringList (arrayAt v "requires")).Pairwise (fun a b => a < b)

/-- `bytes = b.data.toList.drop i`, decided in place: no `data`/`toList` copies (24 + 32 B per
printed byte) and no element closure; a mismatch or a size difference stops at its first byte. -/
def bytesMatch : Bytes → ByteArray → Nat → Bool
  | [], b, i => decide (b.size ≤ i)
  | x :: xs, b, i => if h : i < b.size then x == b[i] && bytesMatch xs b (i + 1) else false

theorem bytesMatch_iff (bytes : Bytes) (b : ByteArray) (i : Nat) :
    bytesMatch bytes b i = true ↔ bytes = b.data.toList.drop i := by
  obtain ⟨data⟩ := b
  induction bytes generalizing i with
  | nil =>
    simp only [bytesMatch, decide_eq_true_eq]
    constructor
    · intro h
      have h' : data.size ≤ i := h
      exact (List.drop_eq_nil_of_le (by simpa using h')).symm
    · intro h
      have := congrArg List.length h
      simp only [List.length_nil, List.length_drop, Array.length_toList] at this
      show data.size ≤ i
      omega
  | cons x xs ih =>
    simp only [bytesMatch]
    split
    · rename_i hi
      have hi' : i < data.size := hi
      have hl : i < data.toList.length := by simpa using hi'
      rw [List.drop_eq_getElem_cons hl, Bool.and_eq_true, ih, beq_iff_eq, List.cons.injEq]
      simp only [Array.getElem_toList]
      rfl
    · rename_i hi
      simp only [Bool.false_eq_true, false_iff]
      intro h
      have := congrArg List.length h
      simp only [List.length_cons, List.length_drop, Array.length_toList] at this
      exact hi (by show i < data.size; omega)

instance (bytes : Bytes) (v : Value) : Decidable (GenericValue bytes v) :=
  decidable_of_iff (bytesMatch bytes (Fvapi.Json.print v) 0 = true ∧
      Denotes (envelopeSchema .object) v ∧
      (stringList (arrayAt v "requires")).Pairwise (fun a b => a < b))
    (by rw [bytesMatch_iff, List.drop_zero]; rfl)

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
  match Fvapi.Json.decode bytes.toByteArray with
  | .error _ => .error (.corrupt .genericEnvelope)
  | .ok value =>
    if GenericValue bytes value then decodePayload expected value
    else .error (.corrupt .genericEnvelope)

def decodeCurrent (bytes : Bytes) : Except ReadError Value :=
  match Fvapi.Json.decode bytes.toByteArray with
  | .error _ => .error (.corrupt .current)
  | .ok value =>
    if bytes = (Fvapi.Json.print value).data.toList ∧ Denotes currentSchema value then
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
    if bytes.length ≠ ref.bytes then .error (.corrupt .length)
    else if hash bytes ≠ ref.digest then .error (.corrupt .digest)
    else match ref with
    | .blob _ => .ok (.blob bytes)
    | .record r => (decodeRecord r.kind bytes).map (ObjectValue.record r.kind)

end Fvapi.Store
