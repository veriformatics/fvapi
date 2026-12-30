import Fvapi.Code.Instr

/-! A WebAssembly module as far as a listing needs it (contract `docs/contracts/U5-lookup.md` part
G): types, imports, what the module has of its own, the indices in each function's code. -/
namespace Fvapi.Code

/-- A function type of the plain form: parameters, results. -/
def signature : Read (Array UInt8 × Array UInt8) := do
  let _ ← one (· == 0x60) .unsupported
  let parameters ← list (one isValue .unsupported)
  let results ← list (one isValue .unsupported)
  return (parameters, results)

/-- With one of these flags (1 = a maximum follows, 2 = shared, 4 = 64-bit): 64-bit, shared. -/
def limits (flags : List UInt8) : Read (Bool × Bool) := do
  let own ← one flags.contains .unsupported
  pass (passNumber 10) (if own % 2 = 1 then 2 else 1)
  return (decide (4 ≤ own), decide (own % 4 = 3))

/-- A table's element type, whether its indices have 64 bits. -/
structure Table where
  element : UInt8
  wide : Bool

structure Memory where
  wide : Bool
  shared : Bool

structure Global where
  type : UInt8
  variable_ : Bool

def table : Read Table := do
  let element ← one isReference .unsupported
  let (wide, _) ← limits [0, 1, 4, 5]
  return ⟨element, wide⟩

def memory : Read Memory := do
  let (wide, shared) ← limits [0, 1, 3, 4, 5, 7]
  return ⟨wide, shared⟩

def global : Read Global := do
  let type ← one isValue .unsupported
  let variable_ ← one (· < 2) .unsupported
  return ⟨type, variable_ == 1⟩

/-- A tag's type; the one attribute there is. -/
def tag : Read Nat := do
  let _ ← one (· == 0) .unsupported
  index

/-- What an import brings. -/
inductive Brings
  | function (type : Nat)
  | table (own : Table)
  | memory (own : Memory)
  | global (own : Global)
  | tag (type : Nat)

structure Import where
  source : ByteArray
  name : ByteArray
  brings : Brings

def brings : (kind : Nat) → Read Brings
  | 0 => do
    let type ← index
    return .function type
  | 1 => do
    let own ← table
    return .table own
  | 2 => do
    let own ← memory
    return .memory own
  | 3 => do
    let own ← global
    return .global own
  | 4 => do
    let type ← tag
    return .tag type
  | _ => refuse .unsupported

def import_ : Read Import := do
  let source ← counted bytes
  let name ← counted bytes
  let kind ← byte
  let brings ← brings kind.toNat
  return ⟨source, name, brings⟩

/-- A table of the module's own, behind `40 00` with a first value. -/
def ownTable : Read Table := fun part place =>
  if inside : place < part.stop then
    if part.file[place]'(Nat.lt_of_lt_of_le inside part.within) == 0x40 then
      (do
        let _ ← byte
        let _ ← one (· == 0) .unsupported
        let own ← table
        expression
        return own : Read Table) part place
    else table part place
  else .error (.malformed place)

def ownGlobal : Read Global := do
  let own ← global
  expression
  return own

/-- What is exported under a name: 0 = a function, 1 = a table, 2 = a memory, 3 = a global, 4 = a
tag. -/
structure Export where
  name : String
  kind : UInt8
  index : Nat

def text : Take String := fun part place =>
  match String.fromUTF8? (part.file.extract place part.stop) with
  | some value => .ok value
  | none => .error (.malformed place)

def export_ : Read Export := do
  let name ← counted text
  let kind ← one (· < 5) .unsupported
  let index ← index
  return ⟨name, kind, index⟩

/-- A data segment: how many bytes it holds. -/
def segment : Read Nat := do
  let form ← index
  let _ ← (if form = 2 then index else if form < 2 then pure 0 else refuse .unsupported)
  let _ ← (if form = 1 then pure () else expression)
  counted fun part place => .ok (part.stop - place)

/-- The function that runs at start. -/
def starts : Read (Option Nat) := do
  let n ← index
  return some n

/-- A function's code: its place, the indices in it or why it cannot be read. -/
structure Body where
  first : Nat
  last : Nat
  mentions : Except Cause (Array Mention)

def body : Take Body := fun part place => .ok ⟨place, part.stop, mentions part place⟩

/-- Lists without the imported things. -/
structure Module where
  types : Array (Array UInt8 × Array UInt8)
  imports : Array Import
  functions : Array Nat
  tables : Array Table
  memories : Array Memory
  tags : Array Nat
  globals : Array Global
  exports : Array Export
  start : Option Nat
  code : Array Body
  segments : Array Nat

/-- A section: its number, the place of its contents. -/
structure Section where
  id : UInt8
  first : Nat
  last : Nat

def section_ : Read Section := do
  let id ← byte
  let (first, last) ← counted span
  return ⟨id, first, last⟩

def header : List UInt8 := [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00]

/-- The sections in the standard's order. -/
def order : List UInt8 := [1, 2, 3, 4, 5, 13, 6, 7, 8, 9, 12, 10, 11]

/-- Why a file that begins otherwise is none: another version, or no such file at all. -/
def Cause.header (file : ByteArray) : Cause :=
  if 8 ≤ file.size && (file.extract 0 4).data.toList == Code.header.take 4 then .unsupported 4
  else .malformed 0

/-- Why these are no module's sections: a number that is not known, or their order. -/
def Cause.sections (all : Array Section) : Cause :=
  match all.find? fun own => own.id != 0 && !order.contains own.id with
  | some own => .unsupported own.first
  | none => .malformed 8

/-- The sections of a file: custom ones (0) anywhere, the others once at most, in the order. -/
def sections (file : ByteArray) : Except Cause (Array Section) := do
  if (file.extract 0 8).data.toList ≠ header then throw (.header file)
  let all ← many section_ (file.size + 1) #[] ⟨file, file.size, Nat.le_refl _⟩ 8
  if ((all.toList.map (·.id)).filter (· != 0)).isSublist order then return all else
    throw (.sections all)

/-- What the section with this number holds; `empty` where the file has none. -/
@[specialize] def contents {α : Type} (file : ByteArray) (all : Array Section) (id : UInt8)
    (take : Take α) (empty : α) : Except Cause α :=
  match all.find? (·.id == id) with
  | none => .ok empty
  | some own =>
    if within : own.first ≤ own.last ∧
      own.last ≤ file.size then take ⟨file, own.last, within.2⟩ own.first
    else .error (.malformed own.first)

/-- The module that a file holds. -/
def Module.read (file : ByteArray) : Except Cause Module := do
  let all ← sections file
  let types ← contents file all 1 (list signature).whole #[]
  let imports ← contents file all 2 (list import_).whole #[]
  let functions ← contents file all 3 (list index).whole #[]
  let tables ← contents file all 4 (list ownTable).whole #[]
  let memories ← contents file all 5 (list memory).whole #[]
  let tags ← contents file all 13 (list tag).whole #[]
  let globals ← contents file all 6 (list ownGlobal).whole #[]
  let exports ← contents file all 7 (list export_).whole #[]
  let start ← contents file all 8 starts.whole none
  let code ← contents file all 10 (list (counted body)).whole #[]
  let segments ← contents file all 11 (list segment).whole #[]
  if functions.size = code.size then
    return ⟨types, imports, functions, tables, memories, tags, globals, exports, start, code,
      segments⟩
  else throw (.malformed file.size)

end Fvapi.Code
