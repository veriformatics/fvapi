import Fvapi.Store.Codec

/-! What a walk knows of a record that it has read + found good (cost close C10): an opening checked
one object up to four times. The proof travels with the buffer, so a later reader compares two
pointers + trusts the text, whatever walk kept it. The payload is not held: a whole closure's
payloads, each with texts of its own, left a third more memory behind. -/
namespace Fvapi.Store

open Fvapi.Json

/-- A payload is read under the kind that its envelope names alone. -/
theorem decodePayload_kind {kind : Kind} {value payload : Value}
    (decoded : decodePayload kind value = .ok payload) :
    kindOfName (textAt value "kind") = some kind := by
  unfold decodePayload at decoded
  split at decoded
  · cases decoded
  cases found : kindOfName (textAt value "kind") with
  | none => simp [found] at decoded
  | some own =>
    simp only [found] at decoded
    split at decoded
    · cases decoded
    split at decoded
    · cases decoded
    split at decoded
    · cases decoded
    · rename_i same
      rw [Classical.not_not.mp same]

namespace Opening

/-- A stored record under the kind that its own envelope names; `none` = every kind refuses it. -/
def ownRecord (bytes : Bytes) : Option (Kind × Value) :=
  match Fvapi.Json.decode bytes with
  | .error _ => none
  | .ok envelope =>
    if GenericValue bytes envelope then
      match kindOfName (textAt envelope "kind") with
      | none => none
      | some kind =>
        match decodePayload kind envelope with
        | .error _ => none
        | .ok payload => some (kind, payload)
    else none

theorem ownRecord_of_decode {kind : Kind} {bytes : Bytes} {payload : Value}
    (decoded : decodeRecord kind bytes = .ok payload) : ownRecord bytes = some (kind, payload) := by
  unfold decodeRecord at decoded
  unfold ownRecord
  cases parsed : Fvapi.Json.decode bytes with
  | error error => simp [parsed] at decoded
  | ok envelope =>
    simp only [parsed] at decoded ⊢
    split at decoded
    · rename_i generic
      simp only [generic, ↓reduceIte, decodePayload_kind decoded, decoded]
    · cases decoded

end Opening

/-- A record that a walk has read + found good: its buffer + its kind. -/
structure Known where
  bytes : Bytes
  kind : Kind
  own : ∃ payload, Opening.ownRecord bytes = some (kind, payload)

theorem ownRecord_of_read {hash : Hash} {reference : ObjectRef} {bytes : Bytes} {kind : Kind}
    {payload : Value}
    (read : readObject hash reference (.bytes bytes) = .ok (.record kind payload)) :
    Opening.ownRecord bytes = some (kind, payload) := by
  unfold readObject at read
  split at read
  · cases read
  dsimp only at read
  split at read
  · cases read
  split at read
  · cases read
  cases reference with
  | blob blob => cases read
  | record record =>
    dsimp only at read
    cases decoded : decodeRecord record.kind bytes with
    | error error => simp [decoded, Except.map] at read
    | ok found =>
      simp only [decoded, Except.map, Except.ok.injEq, ObjectValue.record.injEq] at read
      rw [← read.1, ← read.2]
      exact Opening.ownRecord_of_decode decoded

/-- `readObject` + what the walk keeps of a record; a blob has nothing to decode. -/
def readKept (hash : Hash) (reference : ObjectRef) (source : SourceRead) :
    Except ReadError (ObjectValue × Option Known) :=
  match read : readObject hash reference source with
  | .error error => .error error
  | .ok (.blob bytes) => .ok (.blob bytes, none)
  | .ok (.record kind payload) =>
    match source, read with
    | .bytes bytes, read =>
      .ok (.record kind payload, some ⟨bytes, kind, payload, ownRecord_of_read read⟩)
    | _, _ => .ok (.record kind payload, none)

/-- `ownRecord`: a known text is parsed alone. -/
def Known.recordOf (known : Option Known) (bytes : Bytes) : Option (Kind × Value) :=
  match known with
  | some seen =>
    if seen.bytes = bytes then
      match Fvapi.Json.decode bytes with
      | .ok envelope => some (seen.kind, field envelope "payload")
      | .error _ => none
    else Opening.ownRecord bytes
  | none => Opening.ownRecord bytes

/-- A further name for a known record: the name's kind, length + digest, nothing decoded again;
`false` = `readObject` decides. -/
def Known.accepts (known : Option Known) (hash : Hash) (reference : ObjectRef)
    (bytes : Bytes) : Bool :=
  match known, reference with
  | some seen, .record record => decide (seen.bytes = bytes ∧ seen.kind = record.kind ∧
      (ObjectRef.record record).Valid ∧ bytes.size = record.bytes ∧ hash bytes = record.digest)
  | _, _ => false

end Fvapi.Store
