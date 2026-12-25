import Fvapi.Json.Print

/-! Store walks SW-N26s: the canonical printer as a resumable cursor over borrowed values — a stack
of frames, no closure, no whole print. Each step emits at most one escaped character, one
punctuation pair or one integer, so a long string prints across steps from a slice cursor
(`FvapiProof.Json.Stream`: the steps' bytes, concatenated = `print v`, and every run ends). -/

namespace Fvapi.Json.Stream

/-- What remains to print. -/
inductive Frame where
  /-- The value, whole. -/
  | val (v : Value)
  /-- An array's remaining elements, each after a comma. -/
  | elems (vs : List Value)
  /-- An object's remaining members, each after a comma. -/
  | members (ms : List (String × Value))
  /-- The rest of a string scalar (its opening quote already out), then its closing quote. -/
  | str (s : String.Slice)
  /-- One punctuation byte. -/
  | byte (b : UInt8)

/-- One step: the bytes it emits + the frames left; `none` = nothing left. -/
def step : List Frame → Option (ByteArray × List Frame)
  | [] => none
  | .byte b :: fs => some (ByteArray.empty.push b, fs)
  | .str s :: fs =>
    match s.front? with
    | none => some (ByteArray.empty.push 0x22, fs)
    | some c => some (pushChar .empty c, .str (s.drop 1) :: fs)
  | .elems [] :: fs => some (.empty, fs)
  | .elems (v :: vs) :: fs => some (ByteArray.empty.push 0x2C, .val v :: .elems vs :: fs)
  | .members [] :: fs => some (.empty, fs)
  | .members ((k, v) :: ms) :: fs =>
    some ((ByteArray.empty.push 0x2C).push 0x22,
      .str k.toSlice :: .byte 0x3A :: .val v :: .members ms :: fs)
  | .val (.str s) :: fs => some (ByteArray.empty.push 0x22, .str s.toSlice :: fs)
  | .val (.arr []) :: fs => some ((ByteArray.empty.push 0x5B).push 0x5D, fs)
  | .val (.arr (x :: xs)) :: fs =>
    some (ByteArray.empty.push 0x5B, .val x :: .elems xs :: .byte 0x5D :: fs)
  | .val (.obj []) :: fs => some ((ByteArray.empty.push 0x7B).push 0x7D, fs)
  | .val (.obj ((k, x) :: ms)) :: fs =>
    some ((ByteArray.empty.push 0x7B).push 0x22,
      .str k.toSlice :: .byte 0x3A :: .val x :: .members ms :: .byte 0x7D :: fs)
  | .val v :: fs => some (printTo .empty v, fs)

end Fvapi.Json.Stream
