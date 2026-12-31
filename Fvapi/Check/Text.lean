import FvapiKit
import Fvapi.Json.Decode
import Fvapi.Json.Print
import Fvapi.Wire.Equality

/-! A checker's answer outside the kit (`docs/contracts/U10-check.md` B2, B4, C2): the input in
chunks, a value as the kit writes it + back, the one line that a checker's program writes. -/

namespace Fvapi.Check

open FvapiKit (Verdict)

/-! ## The input -/

/-- Bytes as one number, the first byte lowest. -/
def number : List UInt8 → Nat
  | [] => 0
  | b :: rest => b.toNat + 256 * number rest

/-- So many bytes a chunk: one lemma each (`docs/qualification/certificates.md`). -/
def chunkSize : Nat := 1024

def chunks : List UInt8 → List FvapiKit.Chunk
  | [] => []
  | b :: rest =>
    let now := b :: rest.take (chunkSize - 1)
    ⟨now.length, number now⟩ :: chunks (rest.drop (chunkSize - 1))
termination_by bytes => bytes.length
decreasing_by simp only [List.length_drop, List.length_cons]; omega

/-! ## Values -/

/-- A text as the numbers of its characters. -/
def codes (text : String) : List Nat := text.toList.map Char.toNat

mutual
/-- A JSON value as the kit writes it. -/
def kit : Json.Value → FvapiKit.Value
  | .null => .null
  | .bool b => .bool b
  | .int n => .int n
  | .str s => .str (codes s)
  | .arr xs => .arr (kitList xs)
  | .obj ms => .obj (kitMembers ms)
def kitList : List Json.Value → List FvapiKit.Value
  | [] => []
  | v :: vs => kit v :: kitList vs
def kitMembers : List (String × Json.Value) → List (List Nat × FvapiKit.Value)
  | [] => []
  | (k, v) :: ms => (codes k, kit v) :: kitMembers ms
end

/-- The text of these characters; none where a number is no character's. -/
def textOf (numbers : List Nat) : Option String :=
  if numbers.all fun n => n.isValidChar then some (String.ofList (numbers.map Char.ofNat)) else none

mutual
/-- The JSON value that the kit writes so, where there is one. -/
def plain : FvapiKit.Value → Option Json.Value
  | .null => some .null
  | .bool b => some (.bool b)
  | .int n => some (.int n)
  | .str s => (textOf s).map .str
  | .arr xs => (plainList xs).map .arr
  | .obj ms => (plainMembers ms).map .obj
def plainList : List FvapiKit.Value → Option (List Json.Value)
  | [] => some []
  | v :: vs => match plain v, plainList vs with
    | some v, some vs => some (v :: vs)
    | _, _ => none
def plainMembers : List (List Nat × FvapiKit.Value) → Option (List (String × Json.Value))
  | [] => some []
  | (k, v) :: ms => match textOf k, plain v, plainMembers ms with
    | some k, some v, some ms => some ((k, v) :: ms)
    | _, _, _ => none
end

/-! ## The program's line -/

def word : Verdict → String
  | .accept => "accept"
  | .reject => "reject"

def verdict? (text : String) : Option Verdict := [.accept, .reject].find? (word · = text)

/-- The most bytes of an output's text (B4). -/
def outputLimit : Nat := 65536

/-- What `{"output": …, "verdict": …}` says; nothing else says anything. -/
def meant : Json.Value → Option (Verdict × Json.Value)
  | .obj [("output", output), ("verdict", .str said)] =>
    if said = "accept" then some (.accept, output)
    else if said = "reject" then some (.reject, output)
    else none
  | _ => none

def reads (text : ByteArray) (value : Json.Value) : Bool :=
  match Json.decode text with
  | .ok again => again = value
  | .error _ => false

/-- The program's line for its checker's answer: its canonical text + LF; none where the output has
no such text (a key out of order or twice, a number past 2^53 - 1, too deep, too long). -/
def written (told : Verdict × FvapiKit.Value) : Option ByteArray := do
  let output ← plain told.2
  let value := Json.Value.obj [("output", output), ("verdict", .str (word told.1))]
  let text := Json.print value
  if reads text value then some (text.push 0x0A) else none

/-- The answer that a line gives; nothing but what `written` writes gives one. -/
def taken (line : ByteArray) : Option (Verdict × Json.Value) :=
  let text := line.extract 0 (line.size - 1)
  match Json.decode text with
  | .error _ => none
  | .ok value => if line = (Json.print value).push 0x0A then meant value else none

end Fvapi.Check
