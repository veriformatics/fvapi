import Fvapi.Code.Listing
import Fvapi.Hash.Sha256
import Fvapi.Json.Value

/-! What an entry says of the code that it proves something about, what `fvapi fingerprint` prints
(contract `docs/contracts/U5-lookup.md` G2): a module's numbers, functions by their fingerprint. -/
namespace Fvapi.Code

open Fvapi.Json (Value)

/-- The numbers of a module beside its things. -/
structure Numbers where
  /-- Imported functions. -/
  imports : Nat
  /-- The sizes of the data segments in order; none = no segment, or a longer text. -/
  segments : Option String
  /-- All their bytes together. -/
  data : Nat
  /-- The function that runs at start. -/
  start : Option Nat
  /-- Functions by the names that tools give them. -/
  callCtors : Option Nat
  applyDataRelocs : Option Nat
  initializer : Option Nat
  deriving DecidableEq, Repr

/-- A function by its code: what its listing numbers, in the order of the numbers. -/
structure Known where
  name : Option String
  fingerprint : String
  things : List Thing
  deriving DecidableEq, Repr

structure Code where
  numbers : Numbers
  functions : List Known
  deriving DecidableEq, Repr

/-! ## Of a module -/

/-- The function that is exported under this name. -/
def Module.exported (m : Module) (name : String) : Option Nat :=
  (m.exports.find? fun own => own.kind == 0 && own.name == name).map (·.index)

/-- The segments' sizes, one space between two, where that has 1,024 characters at most. -/
def sizesText (sizes : List Nat) : Option String :=
  let text := " ".intercalate (sizes.map Nat.repr)
  if sizes.isEmpty || 1024 < text.length then none else some text

def Source.imports (source : Source) : Nat := source.functions.size - source.module_.functions.size

def Source.numbers (source : Source) : Numbers where
  imports := source.imports
  segments := sizesText source.module_.segments.toList
  data := source.module_.segments.foldl (· + ·) 0
  start := source.module_.start
  callCtors := source.module_.exported "__wasm_call_ctors"
  applyDataRelocs := source.module_.exported "__wasm_apply_data_relocs"
  initializer := source.module_.exported "_initialize"

/-- The lower one of two names, of those that have 1 to 256 bytes. -/
def lower (best : Option String) (name : String) : Option String :=
  if name.utf8ByteSize == 0 || 256 < name.utf8ByteSize then best else
    match best with
    | none => some name
    | some other => if name < other then some name else some other

/-- Each function: none = not exported; else its lowest name, where it has one that fits. -/
def Source.names (source : Source) : Array (Option (Option String)) :=
  source.module_.exports.foldl (init := .replicate source.functions.size none) fun all own =>
    if own.kind == 0 then all.modify own.index fun best => some (lower best.join own.name) else all

/-- The exported functions that the file defines, ascending. -/
def Source.defined (source : Source) (names : Array (Option (Option String))) : List Nat :=
  (List.range source.functions.size).filter fun i => source.imports ≤ i && (names[i]?.join).isSome

/-- A function by its code + the bytes of its listing. The hash is given by the caller: the claims
hold for any, the program's is a binding to C that no statement should name. -/
def Source.known (source : Source) (names : Array (Option (Option String))) (function : Nat)
    (hash : ByteArray → ByteArray) : Except Cause (Known × Nat) :=
  match source.listing function with
  | .error cause => .error cause
  | .ok l => .ok (⟨(names[function]?.join).join, "cf1:" ++ Hash.hex (hash l.text), l.things.toList⟩,
    l.text.size)

/-! ## As JSON -/

def Space.letter : Space → String
  | .function => "f" | .type => "t" | .table => "b" | .memory => "m"
  | .global => "g" | .tag => "x" | .data => "d" | .element => "e"

def Thing.text (own : Thing) : String := own.space.letter ++ own.index.repr

def thingsText (things : List Thing) : String := " ".intercalate (things.map Thing.text)

def maybe {α : Type} (name : String) (of : α → Value) : Option α → List (String × Value)
  | none => []
  | some value => [(name, of value)]

def nat (n : Nat) : Value := .int n

def Numbers.members (own : Numbers) : List (String × Value) :=
  [("imports", nat own.imports)] ++ maybe "segments" .str own.segments ++
    [("data_bytes", nat own.data)] ++ maybe "start" nat own.start ++
    maybe "call_ctors" nat own.callCtors ++ maybe "apply_data_relocs" nat own.applyDataRelocs ++
    maybe "initialize" nat own.initializer

def Known.value (own : Known) : Value := .object (maybe "name" .str own.name ++
  [("fingerprint", .str own.fingerprint), ("things", .str (thingsText own.things))])

def Code.value (own : Code) : Value :=
  .object (own.numbers.members ++ [("functions", .arr (own.functions.map Known.value))])

def Space.ofLetter : Char → Option Space
  | 'f' => some .function | 't' => some .type | 'b' => some .table | 'm' => some .memory
  | 'g' => some .global | 'x' => some .tag | 'd' => some .data | 'e' => some .element
  | _ => none

/-- A number in decimal digits alone (`String.toNat?` also takes `1_000`). -/
def decimal? (digits : List Char) : Option Nat :=
  if digits.all Char.isDigit then (String.ofList digits).toNat? else none

def Thing.read (text : String) : Option Thing :=
  match text.toList with
  | [] => none
  | letter :: digits => do
    let space ← Space.ofLetter letter
    let index ← decimal? digits
    return ⟨space, index⟩

def readThings (text : String) : Option (List Thing) :=
  ((text.split ' ').toList.map (·.copy)).mapM Thing.read

def Value.nat? : Value → Option Nat
  | .int (.ofNat n) => some n
  | _ => none

def Value.text? : Value → Option String
  | .str text => some text
  | _ => none

/-- An optional member: absent, or of its own form. -/
def optional? {α : Type} (v : Value) (name : String) (read : Value → Option α) :
    Option (Option α) :=
  match v.get? name with
  | none => some none
  | some value => (read value).map some

def Known.read (v : Value) : Option Known := do
  let name ← optional? v "name" Value.text?
  let fingerprint ← (v.get? "fingerprint").bind Value.text?
  let things ← ((v.get? "things").bind Value.text?).bind readThings
  return ⟨name, fingerprint, things⟩

def Code.read (v : Value) : Option Code := do
  let imports ← (v.get? "imports").bind Value.nat?
  let segments ← optional? v "segments" Value.text?
  let data ← (v.get? "data_bytes").bind Value.nat?
  let start ← optional? v "start" Value.nat?
  let callCtors ← optional? v "call_ctors" Value.nat?
  let applyDataRelocs ← optional? v "apply_data_relocs" Value.nat?
  let initializer ← optional? v "initialize" Value.nat?
  let functions ← match v.get? "functions" with
    | some (.arr all) => all.mapM Known.read
    | _ => none
  return ⟨⟨imports, segments, data, start, callCtors, applyDataRelocs, initializer⟩, functions⟩

end Fvapi.Code
