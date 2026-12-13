/-! A JSON reader (glue, contract C8 + the acceptance vectors): RFC 8259 values, a number kept as
its lexeme (`Json.int?` reads an integer lexeme alone, so `1.0` is no exit code), every string
escape incl. surrogate pairs (a lone surrogate = an error: a Lean `String` cannot hold it). -/

namespace FvaRecheck

/-- A JSON value; an object keeps its members in order, repeats included. -/
inductive Json where
  | null
  | bool (b : Bool)
  | num (lexeme : String)
  | str (s : String)
  | arr (xs : List Json)
  | obj (kvs : List (String × Json))
deriving Repr, BEq, Inhabited

namespace Json

/-- The values of every member named `k`. -/
def getAll (k : String) : Json → List Json
  | .obj kvs => kvs.filterMap fun (k', v) => if k' == k then some v else none
  | _ => []

/-- The value of the member named `k`, when exactly one member has that name. -/
def get? (k : String) (j : Json) : Option Json :=
  match j.getAll k with
  | [v] => some v
  | _ => none

/-- An integer lexeme (`-?` digits, no fraction or exponent) as its value. -/
def int? : Json → Option Int
  | .num s =>
    let (neg, ds) := if s.startsWith "-" then (true, (s.drop 1).toString) else (false, s)
    ds.toNat?.map fun n => if neg then -(n : Int) else n
  | _ => none

def nat? (j : Json) : Option Nat := j.int?.bind fun i => if 0 ≤ i then some i.toNat else none

def str? : Json → Option String
  | .str s => some s
  | _ => none

def bool? : Json → Option Bool
  | .bool b => some b
  | _ => none

def arr? : Json → Option (List Json)
  | .arr xs => some xs
  | _ => none

private def isWs (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\r'

private def isDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

private def hexVal (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

private def hex4 (cs : Array Char) (i : Nat) : Option Nat :=
  [0, 1, 2, 3].foldlM (init := 0) fun v k => do return v * 16 + (← hexVal (← cs[i + k]?))

/-- The code point of a UTF-16 surrogate pair. -/
private def pairCode (hi lo : Nat) : Nat := 0x10000 + (hi - 0xD800) * 0x400 + (lo - 0xDC00)

private partial def skipWs (cs : Array Char) (i : Nat) : Nat :=
  match cs[i]? with
  | some c => if isWs c then skipWs cs (i + 1) else i
  | none => i

private partial def digitsEnd (cs : Array Char) (i : Nat) : Nat :=
  match cs[i]? with
  | some c => if isDigit c then digitsEnd cs (i + 1) else i
  | none => i

/-- A number's lexeme starting at `i` + the index after it. -/
private def number (cs : Array Char) (i : Nat) : Except String (Json × Nat) := do
  let j := if cs[i]? == some '-' then i + 1 else i
  let k ← match cs[j]? with
    | some '0' => pure (j + 1)
    | some c => if isDigit c then pure (digitsEnd cs j) else throw s!"number expected at {i}"
    | none => throw s!"number expected at {i}"
  let k ← if cs[k]? == some '.' then
      let e := digitsEnd cs (k + 1)
      if e == k + 1 then throw s!"fraction digits expected at {k + 1}" else pure e
    else pure k
  let k ← if cs[k]? == some 'e' || cs[k]? == some 'E' then
      let s := if cs[k + 1]? == some '+' || cs[k + 1]? == some '-' then k + 2 else k + 1
      let e := digitsEnd cs s
      if e == s then throw s!"exponent digits expected at {s}" else pure e
    else pure k
  return (.num (String.ofList (cs.extract i k).toList), k)

/-- A string's contents after its opening quote at `i`, + the index after its closing quote. -/
private partial def string (cs : Array Char) (i : Nat) (acc : String) :
    Except String (String × Nat) :=
  match cs[i]? with
  | none => throw "unterminated string"
  | some '"' => return (acc, i + 1)
  | some '\\' =>
    match cs[i + 1]? with
    | some '"' => string cs (i + 2) (acc.push '"')
    | some '\\' => string cs (i + 2) (acc.push '\\')
    | some '/' => string cs (i + 2) (acc.push '/')
    | some 'b' => string cs (i + 2) (acc.push (Char.ofNat 8))
    | some 'f' => string cs (i + 2) (acc.push (Char.ofNat 12))
    | some 'n' => string cs (i + 2) (acc.push '\n')
    | some 'r' => string cs (i + 2) (acc.push '\r')
    | some 't' => string cs (i + 2) (acc.push '\t')
    | some 'u' =>
      match hex4 cs (i + 2) with
      | none => throw s!"bad \\u escape at {i}"
      | some u =>
        if 0xD800 ≤ u && u < 0xDC00 then
          match cs[i + 6]?, cs[i + 7]?, hex4 cs (i + 8) with
          | some '\\', some 'u', some l =>
            if 0xDC00 ≤ l && l < 0xE000 then
              string cs (i + 12) (acc.push (Char.ofNat (pairCode u l)))
            else throw s!"lone surrogate at {i}"
          | _, _, _ => throw s!"lone surrogate at {i}"
        else if 0xDC00 ≤ u && u < 0xE000 then throw s!"lone surrogate at {i}"
        else string cs (i + 6) (acc.push (Char.ofNat u))
    | _ => throw s!"bad escape at {i}"
  | some c => if c.toNat < 0x20 then throw s!"control character in string at {i}"
    else string cs (i + 1) (acc.push c)

/-- `lit` at `i`. -/
private def keyword (cs : Array Char) (i : Nat) (lit : String) (v : Json) :
    Except String (Json × Nat) :=
  if (cs.extract i (i + lit.length)).toList == lit.toList then return (v, i + lit.length)
  else throw s!"unexpected token at {i}"

mutual
/-- A value starting at or after `i` (whitespace skipped) + the index after it. -/
private partial def value (cs : Array Char) (i : Nat) : Except String (Json × Nat) := do
  let i := skipWs cs i
  match cs[i]? with
  | some '{' => members cs (skipWs cs (i + 1)) [] true
  | some '[' => elements cs (skipWs cs (i + 1)) [] true
  | some '"' => let (s, j) ← string cs (i + 1) ""; return (.str s, j)
  | some 't' => keyword cs i "true" (.bool true)
  | some 'f' => keyword cs i "false" (.bool false)
  | some 'n' => keyword cs i "null" .null
  | some _ => number cs i
  | none => throw "value expected at the end"

private partial def elements (cs : Array Char) (i : Nat) (acc : List Json) (first : Bool) :
    Except String (Json × Nat) := do
  if cs[i]? == some ']' && first then return (.arr [], i + 1)
  let (v, j) ← value cs i
  let j := skipWs cs j
  match cs[j]? with
  | some ',' => elements cs (j + 1) (v :: acc) false
  | some ']' => return (.arr (v :: acc).reverse, j + 1)
  | _ => throw s!"',' or ']' expected at {j}"

private partial def members (cs : Array Char) (i : Nat) (acc : List (String × Json))
    (first : Bool) : Except String (Json × Nat) := do
  if cs[i]? == some '}' && first then return (.obj [], i + 1)
  let i := skipWs cs i
  unless cs[i]? == some '"' do throw s!"member name expected at {i}"
  let (k, j) ← string cs (i + 1) ""
  let j := skipWs cs j
  unless cs[j]? == some ':' do throw s!"':' expected at {j}"
  let (v, j) ← value cs (j + 1)
  let j := skipWs cs j
  match cs[j]? with
  | some ',' => members cs (j + 1) ((k, v) :: acc) false
  | some '}' => return (.obj ((k, v) :: acc).reverse, j + 1)
  | _ => throw s!"',' or '}' expected at {j}"
end

/-- The one value of `s` (whitespace around it alone). -/
def parse (s : String) : Except String Json := do
  let cs := s.toList.toArray
  let (v, i) ← value cs 0
  if skipWs cs i == cs.size then return v else throw s!"trailing text at {skipWs cs i}"

/-- The values of `s` in order, separated by whitespace alone (bwrap's status stream). -/
partial def parseAll (s : String) : Except String (List Json) :=
  let cs := s.toList.toArray
  let rec go (i : Nat) (acc : List Json) : Except String (List Json) := do
    let i := skipWs cs i
    if i == cs.size then return acc.reverse
    let (v, j) ← value cs i
    go j (v :: acc)
  go 0 []

end Json

end FvaRecheck
