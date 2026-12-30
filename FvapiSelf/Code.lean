import FvapiSpec.Near

/-! Audited claims for domain Code (inventory `verify/claims.json`; contract
`docs/contracts/U5-lookup.md` G8): which fingerprint a function of a WebAssembly file has, when two
have the same one, what differs between two that have, which entry is named as the nearest. -/
namespace FvapiSelf.Code

open FvapiSpec.Code FvapiSpec.Near

/-- A file holds one module at most; the reader takes a file exactly where it holds one. -/
def Reads : Prop := ∀ file : ByteArray,
  (∀ m m', module m file.data.toList → module m' file.data.toList → m = m') ∧
  ((∃ source, Fvapi.Code.Source.read file = .ok source) ↔ ∃ m, module m file.data.toList)

/-- What the program says of the file's functions is what the module holds: its numbers, the
exported functions that it defines, for every function the fingerprint of its listing, the things of
that listing, its lowest name; it refuses a function exactly where that has no listing. -/
def Knows : Prop := ∀ (hash : ByteArray → ByteArray) (file : ByteArray) (m : Module)
    (source : Fvapi.Code.Source),
  module m file.data.toList → Fvapi.Code.Source.read file = .ok source →
    source.numbers = numbers m ∧ source.defined source.names = defined m ∧
    ∀ function, (∀ known bytes, source.known source.names function hash = .ok (known, bytes) →
        Says hash m function known bytes) ∧
      ((∃ cause, source.known source.names function hash = .error cause) ↔
        listing m.describe function = none)

/-- A function that has a listing + one of another file have the same listing exactly where they are
the same code but for the numbers of things. -/
def Same : Prop := ∀ (file file' : ByteArray) (m m' : Module) (source source' : Fvapi.Code.Source)
    (function function' : Nat) (own : Fvapi.Code.Listing),
  module m file.data.toList → Fvapi.Code.Source.read file = .ok source →
  module m' file'.data.toList → Fvapi.Code.Source.read file' = .ok source' →
  source.listing function = .ok own →
    ((∃ other, source'.listing function' = .ok other ∧ other.text = own.text) ↔
      SameCode m.describe m'.describe function function')

/-- What an entry says of its functions' code is this record of JSON. -/
def Writes : Prop := ∀ code : Fvapi.Code.Code, code.value = codeRecord code

/-- What an entry says of its functions' code is read back from its JSON as it was. -/
def Returns : Prop := ∀ code : Fvapi.Code.Code, (∀ own ∈ code.functions, own.things ≠ []) →
  Fvapi.Code.Code.read code.value = some code

/-- For two functions whose things line up, the list names exactly the numbers that are not the
same, both values with each, each once, in the order of their places. -/
def Differs : Prop := ∀ (proven own : Fvapi.Code.Numbers) (theirs ours : List Fvapi.Code.Thing),
  LinedUp proven theirs own ours → ∃ placed : List ((Nat × Nat) × Fvapi.Code.Difference),
    placed.map (·.2) = Fvapi.Code.differences proven theirs own ours ∧
    placed.Pairwise (fun a b => Earlier a.1 b.1) ∧
    ∀ place one, (place, one) ∈ placed ↔
      Number proven theirs own ours place one.what one.proven one.own ∧ one.proven ≠ one.own

/-- The entries that hold code of the caller's file, each once with all its pairs, the nearest one
first; the pairs by their places where the entry's functions + the caller's are. -/
def Nearest : Prop := ∀ (numbers : Fvapi.Code.Numbers) (own : List Fvapi.Code.Own)
    (entries : List Fvapi.Code.Candidate),
  (Fvapi.Code.nearest numbers own entries).Perm (entries.filterMap (matched numbers own)) ∧
    (Fvapi.Code.nearest numbers own entries).Pairwise Before ∧
    (Ascending (own.map (·.known)) → ∀ one ∈ Fvapi.Code.nearest numbers own entries,
      Ascending one.candidate.code.functions → (places one.pairs).Pairwise Earlier)

end FvapiSelf.Code
