import Fvapi.Code.Record
import Std.Data.HashMap

/-! The proven build nearest to a file's (contract `docs/contracts/U5-lookup.md` G4, G5): which
functions of an entry are functions of the file but for numbers, which numbers differ, which entry
is the nearest. A help to port a proof, no statement about the file. -/
namespace Fvapi.Code

/-! ## What differs -/

/-- A number by its name, in the module that an entry proves something about + in the caller's. -/
structure Difference where
  what : String
  proven : Option String
  own : Option String
  deriving DecidableEq, Repr

def Space.word : Space → String
  | .function => "function" | .type => "type" | .table => "table" | .memory => "memory"
  | .global => "global" | .tag => "tag" | .data => "data segment" | .element => "element segment"

/-- Each number of a thing by its name; a function of the module's own counted from there too. -/
def Thing.facts (imports k : Nat) (own : Thing) : List (String × Option String) :=
  (s!"{own.space.word} {k} index", some own.index.repr) ::
    if own.space = .function && imports ≤ own.index then
      [(s!"function {k} defined index", some (own.index - imports).repr)]
    else []

def Numbers.facts (own : Numbers) : List (String × Option String) := [
  ("imported functions", some own.imports.repr), ("data segments", own.segments),
  ("data bytes", some own.data.repr), ("start function", own.start.map Nat.repr),
  ("export __wasm_call_ctors", own.callCtors.map Nat.repr),
  ("export __wasm_apply_data_relocs", own.applyDataRelocs.map Nat.repr),
  ("export _initialize", own.initializer.map Nat.repr)]

def thingFacts (own : Numbers) (things : List Thing) : List (String × Option String) :=
  things.zipIdx.flatMap fun (thing, k) => thing.facts own.imports k

/-- The numbers that are not the same, of two lists with the same names. -/
def unlike (proven own : List (String × Option String)) : List Difference :=
  (proven.zip own).filterMap fun ((what, a), (_, b)) => if a = b then none else some ⟨what, a, b⟩

def differences (proven : Numbers) (theirs : List Thing) (own : Numbers) (ours : List Thing) :
    List Difference :=
  unlike (thingFacts proven theirs) (thingFacts own ours) ++ unlike proven.facts own.facts

/-- Kinds line up, imported functions with imported ones. -/
def linedUp (proven : Numbers) (theirs : List Thing) (own : Numbers) (ours : List Thing) : Bool :=
  theirs.map (fun thing =>
    (thing.space, thing.space = .function && proven.imports ≤ thing.index)) ==
    ours.map fun thing => (thing.space, thing.space = .function && own.imports ≤ thing.index)

/-! ## The nearest entry -/

/-- An entry's newest revision that says which code it proves something about. -/
structure Candidate where
  id : String
  revision : Nat
  code : Code

/-- A function of the caller's: its code, the bytes of its listing. -/
structure Own where
  known : Known
  bytes : Nat

/-- The caller's functions by their fingerprint, in their order. -/
def byFingerprint (all : List Own) : Std.HashMap String (List Own) :=
  all.foldr (fun own held => held.alter own.known.fingerprint fun others =>
    some (own :: others.getD [])) ∅

/-- Which functions of an entry are which ones of the caller's. -/
def pairs (numbers : Numbers) (held : Std.HashMap String (List Own)) (code : Code) :
    List (Known × List Own) :=
  (code.functions.map fun proven => (proven, (held.getD proven.fingerprint []).filter fun own =>
    linedUp code.numbers proven.things numbers own.known.things)).filter fun (_, own) =>
      !own.isEmpty

/-- The code in common: each listing once. -/
def common : (seen : List String) → List (Known × List Own) → Nat
  | _, [] => 0
  | seen, (proven, own) :: more =>
    if seen.contains proven.fingerprint then common seen more else
      (own.head?.map (·.bytes)).getD 0 + common (proven.fingerprint :: seen) more

/-- How many things of two functions have different indices. -/
def Known.unlike (proven : Known) (own : Own) : Nat :=
  ((proven.things.zip own.known.things).filter fun (a, b) => a.index != b.index).length

/-- How many of two modules' own numbers differ. -/
def Numbers.unlike (a b : Numbers) : Nat := [a.imports != b.imports, a.segments != b.segments,
  a.data != b.data, a.start != b.start, a.callCtors != b.callCtors,
  a.applyDataRelocs != b.applyDataRelocs, a.initializer != b.initializer].count true

/-- The numbers that differ: the modules', for each function those of its nearest one. -/
def apart (numbers : Numbers) (code : Code) (found : List (Known × List Own)) : Nat :=
  code.numbers.unlike numbers +
    (found.map fun (proven, own) => ((own.map proven.unlike).min?).getD 0).sum

/-- An entry with what it has in common with the caller's file. -/
structure Match where
  candidate : Candidate
  pairs : List (Known × List Own)
  common : Nat
  apart : Nat

/-- More code in common first, then fewer numbers that differ, then the lower id. -/
def Match.before (a b : Match) : Bool :=
  b.common < a.common || a.common == b.common &&
    (a.apart < b.apart || a.apart == b.apart && a.candidate.id ≤ b.candidate.id)

/-- The entries that prove something about code of the file, the nearest one first. -/
def nearest (numbers : Numbers) (own : List Own) (entries : List Candidate) : List Match :=
  let held := byFingerprint own
  ((entries.filterMap fun entry =>
    let found := pairs numbers held entry.code
    if found.isEmpty then none else
      some ⟨entry, found, common [] found, apart numbers entry.code found⟩).mergeSort Match.before)

end Fvapi.Code
