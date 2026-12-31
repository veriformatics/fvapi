import Fvapi.Check.Text
import FvapiSpec.Json

/-! A checker's answer (`docs/contracts/U10-check.md`): what the kit's reader reads, what its bytes
in chunks stand for, what the program's line says. -/

namespace FvapiSpec.Check

open Fvapi.Json (Value)

/-- A text as the numbers of its characters. -/
def codes (text : String) : List Nat := text.toList.map Char.toNat

mutual
/-- A JSON value as the kit writes it: the same tree, its texts as numbers, its members in their
order. -/
def kit : Value → FvapiKit.Value
  | .null => .null
  | .bool b => .bool b
  | .int n => .int n
  | .str s => .str (codes s)
  | .arr xs => .arr (kitList xs)
  | .obj ms => .obj (kitMembers ms)
def kitList : List Value → List FvapiKit.Value
  | [] => []
  | v :: vs => kit v :: kitList vs
def kitMembers : List (String × Value) → List (List Nat × FvapiKit.Value)
  | [] => []
  | (k, v) :: ms => (codes k, kit v) :: kitMembers ms
end

/-- H1: the kit's reader gives a value exactly for a JSON text of the profile (UTF-8, whole numbers
up to 2^53 - 1, 32 levels at most, no key twice), + it is the one that the text denotes. -/
def Reads : Prop :=
  ∀ (bytes : Json.Bytes) (value : FvapiKit.Value),
    FvapiKit.read (bytes.map UInt8.toNat) = some value ↔
      ∃ v, value = kit v ∧ Json.Text bytes v ∧ Json.depth v ≤ Json.maxDepth ∧
        Json.hasDupKey v = false

/-- H2: the chunks that a statement names are the bytes that were cut. -/
def Cuts : Prop :=
  ∀ bytes : ByteArray, FvapiKit.input (Fvapi.Check.chunks bytes.data.toList) = bytes

/-- A checker's answer as a JSON value. -/
def said (output : Value) : FvapiKit.Verdict → Value
  | .accept => .obj [("output", output), ("verdict", .str "accept")]
  | .reject => .obj [("output", output), ("verdict", .str "reject")]

/-- The line of a checker's program: the canonical text of its answer, where it has one. -/
def Line (verdict : FvapiKit.Verdict) (output : Value) (line : ByteArray) : Prop :=
  Json.Valid (said output verdict) ∧
    line.data.toList = Json.canonical (said output verdict) ++ [0x0A]

/-- H3: the program writes a line exactly where its answer has a canonical text, that one; the
service takes exactly these lines, each for the answer that wrote it. -/
def Prints : Prop :=
  ∀ (verdict : FvapiKit.Verdict) (value : FvapiKit.Value) (line : ByteArray),
    (Fvapi.Check.written (verdict, value) = some line ↔
      ∃ output, value = kit output ∧ Line verdict output line) ∧
    ∀ output, Fvapi.Check.taken line = some (verdict, output) ↔ Line verdict output line

end FvapiSpec.Check
