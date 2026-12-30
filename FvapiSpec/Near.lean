import Fvapi.Code.Near
import FvapiSpec.Code
import FvapiSpec.Hash

/-! What an entry + `fvapi fingerprint` say of the functions of a WebAssembly file, what differs
between two modules that hold one function, which entry is the nearest to a file (contract
`docs/contracts/U5-lookup.md` G2, G4, G5). -/
namespace FvapiSpec.Near

open Fvapi.Json (Value)
open FvapiSpec.Code (Module)
open Fvapi.Code (Numbers Known Code Difference Candidate Own Match)

/-! ## The program's words -/

def space : Fvapi.Code.Space → FvapiSpec.Code.Space
  | .function => .function | .type => .type | .table => .table | .memory => .memory
  | .global => .global | .tag => .tag | .data => .data | .element => .element

def thing (own : Fvapi.Code.Thing) : FvapiSpec.Code.Thing := ⟨space own.space, own.index⟩

/-! ## Of a module -/

/-- How many functions the module imports. -/
def imports (m : Module) : Nat := (m.imports.filterMap (·.brings.function?)).length

/-- The function that is exported under this name. -/
def exported (m : Module) (name : String) : Option Nat :=
  (m.exports.find? fun own => own.kind == 0 && own.name == name).map (·.index)

/-- The sizes in order, one space between two; none for no size or more than 1,024 characters. -/
def sizes (all : List Nat) : Option String :=
  let text := " ".intercalate (all.map Nat.repr)
  if all = [] ∨ 1024 < text.length then none else some text

def numbers (m : Module) : Numbers where
  imports := imports m
  segments := sizes m.segments
  data := m.segments.sum
  start := m.start
  callCtors := exported m "__wasm_call_ctors"
  applyDataRelocs := exported m "__wasm_apply_data_relocs"
  initializer := exported m "_initialize"

/-- The names of 1 to 256 bytes under which a function is exported. -/
def namesOf (m : Module) (function : Nat) : List String :=
  (m.exports.filter fun own => own.kind == 0 && own.index == function &&
    1 ≤ own.name.utf8ByteSize && own.name.utf8ByteSize ≤ 256).map (·.name)

/-- The lowest one of these names; none where there is none. -/
def Lowest (names : List String) : Option String → Prop
  | none => names = []
  | some name => name ∈ names ∧ ∀ other ∈ names, ¬ other < name

/-- The functions that the module defines + exports, ascending. -/
def defined (m : Module) : List Nat :=
  (List.range (imports m + m.functions.length)).filter fun i =>
    imports m ≤ i && m.exports.any fun own => own.kind == 0 && own.index == i

/-- A function by its code: its listing's things, that listing's hash behind `cf1:`, its lowest
name; `bytes` = as long as the listing is. -/
def Says (hash : ByteArray → ByteArray) (m : Module) (function : Nat) (known : Known)
    (bytes : Nat) :
    Prop := ∃ things text, FvapiSpec.Code.listing m.describe function = some (things, text) ∧
  known.things.map thing = things ∧ bytes = text.length ∧ Lowest (namesOf m function) known.name ∧
  known.fingerprint.toList =
    "cf1:".toList ++ FvapiSpec.Hash.hexChars (hash ⟨text.toArray⟩).data.toList

/-! ## As JSON -/

def letter : Fvapi.Code.Space → String
  | .function => "f" | .type => "t" | .table => "b" | .memory => "m"
  | .global => "g" | .tag => "x" | .data => "d" | .element => "e"

/-- Each thing by its kind's letter + its index, one space between two. -/
def packed (things : List Fvapi.Code.Thing) : String :=
  " ".intercalate (things.map fun one => letter one.space ++ one.index.repr)

/-- An object of the members that are there. -/
def record (members : List (String × Option Value)) : Value :=
  .object (members.filterMap fun (name, value) => value.map fun own => (name, own))

def number (n : Nat) : Value := .int n

def functionRecord (own : Known) : Value := record [("name", own.name.map .str),
  ("fingerprint", some (.str own.fingerprint)), ("things", some (.str (packed own.things)))]

def codeRecord (own : Code) : Value := record [("imports", some (number own.numbers.imports)),
  ("segments", own.numbers.segments.map .str), ("data_bytes", some (number own.numbers.data)),
  ("start", own.numbers.start.map number), ("call_ctors", own.numbers.callCtors.map number),
  ("apply_data_relocs", own.numbers.applyDataRelocs.map number),
  ("initialize", own.numbers.initializer.map number),
  ("functions", some (.arr (own.functions.map functionRecord)))]

/-! ## What differs -/

def word : Fvapi.Code.Space → String
  | .function => "function" | .type => "type" | .table => "table" | .memory => "memory"
  | .global => "global" | .tag => "tag" | .data => "data segment" | .element => "element segment"

/-- Whether a thing is a function that the module defines itself. -/
def isDefined (numbers : Numbers) (own : Fvapi.Code.Thing) : Bool :=
  own.space = .function && numbers.imports ≤ own.index

/-- Place by place things of one kind; a function of the module's own beside one of its own. -/
def LinedUp (proven : Numbers) (theirs : List Fvapi.Code.Thing) (own : Numbers)
    (ours : List Fvapi.Code.Thing) : Prop :=
  theirs.map (fun one => (one.space, isDefined proven one)) =
    ours.map fun one => (one.space, isDefined own one)
  deriving Decidable

/-- One pair of numbers before another: by the first, then by the second. -/
def Earlier (a b : Nat × Nat) : Prop := a.1 < b.1 ∨ a.1 = b.1 ∧ a.2 < b.2

/-- The numbers of two modules, each at its place, by name: those of the things in the order of
their numbers in the listing, a defined function's behind the imports next to its index, then the
modules'. -/
inductive Number (proven : Numbers) (theirs : List Fvapi.Code.Thing) (own : Numbers)
    (ours : List Fvapi.Code.Thing) : Nat × Nat → String → Option String → Option String → Prop
  | thing {k : Nat} {a b : Fvapi.Code.Thing} : theirs[k]? = some a → ours[k]? = some b →
      Number proven theirs own ours (k, 0) s!"{word a.space} {k} index" (some a.index.repr)
        (some b.index.repr)
  | defined {k : Nat} {a b : Fvapi.Code.Thing} : theirs[k]? = some a → ours[k]? = some b →
      isDefined proven a → Number proven theirs own ours (k, 1) s!"function {k} defined index"
        (some (a.index - proven.imports).repr) (some (b.index - own.imports).repr)
  | imports : Number proven theirs own ours (theirs.length, 0) "imported functions"
      (some proven.imports.repr) (some own.imports.repr)
  | segments : Number proven theirs own ours (theirs.length, 1) "data segments" proven.segments
      own.segments
  | data : Number proven theirs own ours (theirs.length, 2) "data bytes" (some proven.data.repr)
      (some own.data.repr)
  | start : Number proven theirs own ours (theirs.length, 3) "start function"
      (proven.start.map Nat.repr) (own.start.map Nat.repr)
  | callCtors : Number proven theirs own ours (theirs.length, 4) "export __wasm_call_ctors"
      (proven.callCtors.map Nat.repr) (own.callCtors.map Nat.repr)
  | applyDataRelocs : Number proven theirs own ours (theirs.length, 5)
      "export __wasm_apply_data_relocs" (proven.applyDataRelocs.map Nat.repr)
      (own.applyDataRelocs.map Nat.repr)
  | initializer : Number proven theirs own ours (theirs.length, 6) "export _initialize"
      (proven.initializer.map Nat.repr) (own.initializer.map Nat.repr)

/-! ## The nearest entry -/

/-- Whether a function of the caller's holds the same code as this one of an entry. -/
def holds (theirs : Numbers) (proven : Known) (ours : Numbers) (own : Own) : Bool :=
  own.known.fingerprint == proven.fingerprint &&
    decide (LinedUp theirs proven.things ours own.known.things)

/-- The entry's functions that the caller's file holds, each with all the caller's that hold it. -/
def pairs (numbers : Numbers) (own : List Own) (code : Code) : List (Known × List Own) :=
  (code.functions.map fun proven => (proven, own.filter (holds code.numbers proven numbers))).filter
    fun (_, ours) => !ours.isEmpty

/-- The code in common: how long the listings are, each fingerprint counted once. -/
def common (found : List (Known × List Own)) : Nat :=
  ((found.map (·.1.fingerprint)).eraseDups.map fun text =>
    ((found.find? (·.1.fingerprint == text)).bind (·.2.head?)).elim 0 (·.bytes)).sum

/-- How many things of two functions have different indices. -/
def things (proven : Known) (own : Own) : Nat :=
  ((proven.things.zip own.known.things).filter fun (a, b) => a.index != b.index).length

/-- How many of the two modules' own numbers differ. -/
def modules (a b : Numbers) : Nat := [a.imports != b.imports, a.segments != b.segments,
  a.data != b.data, a.start != b.start, a.callCtors != b.callCtors,
  a.applyDataRelocs != b.applyDataRelocs, a.initializer != b.initializer].count true

/-- The numbers that a port has to change at least: the modules', for each function those of the
nearest one that holds it. -/
def apart (numbers : Numbers) (code : Code) (found : List (Known × List Own)) : Nat :=
  modules code.numbers numbers +
    (found.map fun (proven, ours) => ((ours.map (things proven)).min?).getD 0).sum

/-- An entry about code that the caller's file holds, with what the order asks for. -/
def matched (numbers : Numbers) (own : List Own) (entry : Candidate) : Option Match :=
  let found := pairs numbers own entry.code
  if found.isEmpty then none else some ⟨entry, found, common found, apart numbers entry.code found⟩

/-- Where a function stands in its module: its listing's first thing. -/
def position (known : Known) : Nat := (known.things.head?.map (·.index)).getD 0

/-- By their places in the module, each once. -/
def Ascending (all : List Known) : Prop := all.Pairwise fun a b => position a < position b

/-- Each pair by the two places. -/
def places (found : List (Known × List Own)) : List (Nat × Nat) :=
  found.flatMap fun (proven, ours) => ours.map fun own => (position proven, position own.known)

/-- More code in common first, then fewer numbers that differ, then the lower id. -/
def Before (a b : Match) : Prop := b.common < a.common ∨ a.common = b.common ∧
  (a.apart < b.apart ∨ a.apart = b.apart ∧ a.candidate.id ≤ b.candidate.id)

end FvapiSpec.Near
