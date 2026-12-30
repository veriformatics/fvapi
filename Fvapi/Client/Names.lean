/-! Names of declarations as the client reads + writes them (contract U9 D3, D4). -/
namespace Fvapi.Client

/-- A declaration's name as `fvapi digest` reads it (U5 D1): a name literal without its backtick,
never the anonymous one. -/
def readName (text : String) : Option Lean.Name :=
  match Lean.Syntax.decodeNameLit ("`" ++ text) with
  | none | some .anonymous => none
  | some name => some name

/-- The text that names it in the comparator's configuration: the comparator reads it with
`String.toName`, so only a text that gives this very name back will do. -/
def writtenName (name : Lean.Name) : Option String :=
  let text := name.toString
  if text.toName = name then some text else none

/-- The name's text without quotes: nanoda's way to read the axioms that it may let pass. -/
def bareName (text : String) : String :=
  ((readName text).map (·.toString (escape := false))).getD text

/-- One item of the caller's list of axioms, in its one spelling; `sorryAx` is no axiom that a
proof may rest on, however it is written. -/
def axiomItem (text : String) : Option String := do
  let name ← readName text
  guard (name ≠ `sorryAx)
  writtenName name

/-- `A,B,C`; the empty text = no axiom at all. -/
def axiomList (text : String) : Option (List String) :=
  if text.isEmpty then some [] else (text.splitOn ",").mapM axiomItem |>.map List.eraseDups

/-- The list of a caller who gives none: Lean's own three. -/
def standardAxioms : String := "propext,Classical.choice,Quot.sound"

/-- The axioms that nanoda is to let pass: it refuses an export that so much as declares another
one, + every export declares `propext`, on which the comparator's targets `Nat.land`, `Nat.lor`,
`Nat.xor` rest. Whether the proof itself rests on it is the comparator's finding. -/
def declared (permitted : List String) : List String :=
  (permitted.map bareName ++ ["propext"]).eraseDups

end Fvapi.Client
