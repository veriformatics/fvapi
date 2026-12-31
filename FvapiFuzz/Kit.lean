import Fvapi.Check.Text

/-! Fuzz target `kit` (contract `docs/contracts/U10-check.md` I): the kit's compiled reader gives
for any bytes what the codec's decoder gives (which puts an object's members in order: the kit
leaves them as they stand), or neither has a value; the chunks of a certificate are these bytes; a
checker's program has a line for just the values in order that are not too deep for it, taken back
as what it was written from. A violation panics, an abort under `LEAN_ABORT_ON_PANIC=1` = the
engine's crash. -/
namespace FvapiFuzz

open Fvapi Fvapi.Check

private partial def inOrder : Json.Value → Json.Value
  | .arr xs => .arr (xs.map inOrder)
  | .obj ms => .object (ms.map fun (name, value) => (name, inOrder value))
  | value => value

@[export fvapi_fuzz_kit]
def kitTarget (input : ByteArray) : UInt8 :=
  let bytes := input.extract 0 65536
  let numbers := bytes.data.toList.map UInt8.toNat
  let again := (chunks bytes.data.toList).flatMap fun one => FvapiKit.Chunk.list one.size one.bytes
  if again != numbers then panic! "kit: chunks of other bytes" else
  match Json.decode bytes, FvapiKit.read numbers with
  | .error _, none => 0
  | .error _, some _ => panic! "kit: a value of what is no document"
  | .ok _, none => panic! "kit: no value of a document"
  | .ok value, some mine => match plain mine with
    | none => panic! "kit: a text that is none"
    | some there =>
      if inOrder there != value then panic! "kit: another value"
      else
        let deep := Json.decode (Json.print (.arr [value])) matches .error _
        let wanted := if there == value && !deep then some (.accept, value) else none
        if (written (.accept, mine)).bind taken == wanted then 0 else panic! "kit: another line"

end FvapiFuzz
