import Fvapi.Store.Codec

/-! Fuzz target `store-object` (`docs/contracts/U4B-native.md` B6): the compiled readers of stored
bytes — an object under the kind its reader expects, CURRENT — on any input. What they take is the
canonical print of what they give (`store-envelope`, `store-current`), a refusal is one of the
reader's own; a violation panics, an abort under `LEAN_ABORT_ON_PANIC=1` = the engine's crash. -/
namespace FvapiFuzz

open Fvapi.Store

private def ownRefusal : ReadError → Bool
  | .unsupported _ | .corrupt .genericEnvelope | .corrupt .expectedKind | .corrupt .payload => true
  | _ => false

/-- The first byte = the kind expected, one past them = CURRENT. -/
@[export fvapi_fuzz_store_object]
def storeObjectTarget (b : ByteArray) : UInt8 :=
  match b[0]? with
  | none => 0
  | some selector =>
    let bytes := b.extract 1 b.size
    match kinds[selector.toNat % (kinds.length + 1)]? with
    | none => match decodeCurrent bytes with
      | .ok value => if encodeCurrent value == bytes then 0
        else panic! "store-object: CURRENT taken in another print"
      | .error (.corrupt .current) => 0
      | .error _ => panic! "store-object: CURRENT refused as something else"
    | some kind =>
      let taken := decodeRecord kind bytes
      let reference := ObjectRef.record ⟨kind, sha256 bytes, bytes.size⟩
      -- The reader by reference: the same answer once length + digest hold.
      let same := match taken, readObject sha256 reference (.bytes bytes) with
        | .ok payload, .ok (.record found read) => found == kind && read == payload
        | .error _, .error (.corrupt .reference) => bytes.isEmpty -- no record has no byte
        | .error error, .error other => error == other
        | _, _ => false
      if !same then panic! "store-object: the reader by reference answers otherwise" else
      match taken with
      | .ok payload => if encodeRecord kind payload == bytes then 0
        else panic! "store-object: a record taken in another print"
      | .error error => if ownRefusal error then 0
        else panic! "store-object: a record refused as something else"

end FvapiFuzz
