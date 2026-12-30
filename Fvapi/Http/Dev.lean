import Fvapi.Http.Machine
import Fvapi.Hash.Sha256
import Fvapi.Json

/-! `fvapi dev http`: the machine of one connection over standard input + output, for tests that
bring its events themselves. A command = a line, a count at its end + so many raw bytes behind the
line: `received N`, `take`, `reply STATUS on|last N`. Told at the start + behind each command, as
one JSON line: what to say, what is wanted; bytes in hex. -/
namespace Fvapi.Http.Dev

open Fvapi.Json

private def hex (bytes : ByteArray) : Value := .str (Fvapi.Hash.hex bytes)

private def headValue (head : Head) : Value := .object [
  ("method", hex head.method.toByteArray), ("target", hex head.target.toByteArray),
  ("fields", .arr (head.fields.map fun field =>
    .arr [hex field.name.toByteArray, hex field.value.toByteArray]))]

private def wantValue : Want → Value
  | .receive .idle => .object [("receive", .str "idle")]
  | .receive .head => .object [("receive", .str "head")]
  | .receive (.body missing) => .object [("receive", .str "body"), ("missing", .int missing)]
  | .judge head length => .object [("judge", headValue head), ("length", .int length)]
  | .run head body => .object [("run", headValue head), ("body", hex body)]
  | .close => .object [("close", .bool true)]

private partial def exactly (source : IO.FS.Stream) (count : Nat) (got : ByteArray := .empty) :
    IO (Option ByteArray) := do
  if count ≤ got.size then return some got
  let piece ← source.read (min (count - got.size) 65536).toUSize
  if piece.isEmpty then return none
  exactly source count (got ++ piece)

/-- So many bytes are what is wanted now. -/
private def fits (turn : Turn) (count : Nat) : Bool :=
  match turn.want with
  | .receive phase => 0 < count ∧ count ≤ phase.most
  | _ => false

private def next (turn : Turn) (source : IO.FS.Stream) (command : List String) :
    IO (Option Turn) := do
  match command with
  | ["received", count] => do
    let some count := count.toNat? | return none
    return (← exactly source count).map fun piece =>
      if fits turn count then turn.received piece else { turn with say := ByteArray.empty }
  | ["take"] => return some (turn.answered .take)
  | ["reply", status, last, count] => do
    let (some status, some count) := (status.toNat?, count.toNat?) | return none
    return (← exactly source count).map fun body =>
      turn.answered (.reply { status, body, last := last == "last" })
  | _ => return none

partial def run : IO UInt32 := do
  let source ← IO.getStdin
  let sink ← IO.getStdout
  let rec go (turn : Turn) : IO UInt32 := do
    sink.write ((print (.object [("say", hex turn.say), ("want", wantValue turn.want)])).push 10)
    sink.flush
    let line ← source.getLine
    if line.isEmpty then return 0
    match ← next turn source (line.trimAscii.toString.splitOn " ") with
    | some turn => go turn
    | none => return 2
  go start

end Fvapi.Http.Dev
