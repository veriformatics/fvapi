import Fvapi.Http.Types

/-! Reads a head (contract `docs/contracts/U7-server.md` B1, B2, B4). -/
namespace Fvapi.Http

/-! ## Lines -/

/-- What stands between the line ends. -/
def lines : Bytes → List Bytes
  | [] => [[]]
  | 13 :: 10 :: rest => [] :: lines rest
  | b :: rest =>
    match lines rest with
    | line :: more => (b :: line) :: more
    | [] => [[b]]

def requestLine (line : Bytes) : Option (Bytes × Bytes) :=
  match line.takeWhile tokenByte, line.dropWhile tokenByte with
  | b :: method, 32 :: 47 :: rest =>
    if rest.dropWhile targetByte = ascii " HTTP/1.1" then
      some (b :: method, 47 :: rest.takeWhile targetByte)
    else none
  | _, _ => none

/-- The text without blanks at its ends. -/
def trim (text : Bytes) : Bytes :=
  ((text.dropWhile blank).reverse.dropWhile blank).reverse

def fieldLine (line : Bytes) : Option Field :=
  match line.takeWhile tokenByte, line.dropWhile tokenByte with
  | b :: name, 58 :: rest => if rest.all valueByte then some ⟨b :: name, trim rest⟩ else none
  | _, _ => none

/-- The lines behind the first one, up to the empty line + the nothing behind it. -/
def fieldLines : List Bytes → Option (List Field)
  | [[], []] => some []
  | [] => none
  | line :: rest => do return (← fieldLine line) :: (← fieldLines rest)

/-! ## What the origin reads -/

/-- One of the values has the word, a lowercase one, between its commas. -/
def named (values : List Bytes) (word : String) : Bool :=
  values.any fun value => (value.splitOn 44).any fun member => lower (trim member) = ascii word

def length? : List Bytes → Option Nat
  | [] => some 0
  | [digits] => if digits ≠ [] ∧ digits.all digit then some (number digits) else none
  | _ => none

def frame? (head : Head) : Option Frame :=
  match head.values "host", head.values "transfer-encoding",
    length? (head.values "content-length") with
  | [host], [], some length =>
    if host ≠ [] ∧ host.length ≤ 255 ∧ host.all hostByte then
      some ⟨length, named (head.values "connection") "close",
        named (head.values "expect") "100-continue"⟩
    else none
  | _, _, _ => none

/-- The head that this whole text is. -/
def headOf (text : Bytes) : Option Head :=
  match lines text with
  | first :: rest => do
    let (method, target) ← requestLine first
    return ⟨method, target, ← fieldLines rest⟩
  | [] => none

def readHead (text : ByteArray) : Option (Head × Frame) := do
  let head ← headOf text.data.toList
  return (head, ← frame? head)

/-! ## Where a head ends -/

/-- The place behind the first empty line that begins at `start` or later + ends at `stop` at
the latest. -/
def emptyLine (held : ByteArray) (start stop : Nat) : Option Nat :=
  if inside : start + 4 ≤ stop ∧ stop ≤ held.size then
    if held[start]'(by omega) = 13 ∧ held[start + 1]'(by omega) = 10 ∧
        held[start + 2]'(by omega) = 13 ∧ held[start + 3]'(by omega) = 10 then some (start + 4)
    else emptyLine held (start + 1) stop
  else none
termination_by stop - start

end Fvapi.Http
