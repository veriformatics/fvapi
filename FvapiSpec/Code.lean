/-! What the fingerprint `cf1` of a WebAssembly function is over (contract
`docs/contracts/U5-lookup.md` part G, reference `docs/code-cf1.md`): the binary format as far as a
listing needs it, what in a function's code names a thing of its module, the listing of a function,
when two functions are the same code. Section numbers = WebAssembly Core 3.0. -/
namespace FvapiSpec.Code

/-! ## Forms -/

/-- Which bytes spell which value. -/
def Form (α : Type) := α → List UInt8 → Prop

/-- `return x`: no bytes, for the value x alone. `let a ← first; rest`: bytes of `first` for some a,
then bytes of `rest`. -/
instance : Monad Form where
  pure known := fun value bytes => value = known ∧ bytes = []
  bind first rest := fun value bytes =>
    ∃ a front back, bytes = front ++ back ∧ first a front ∧ rest a value back

/-- No bytes spell anything. -/
def never {α : Type} : Form α := fun _ _ => False

def byte : Form UInt8 := fun value bytes => bytes = [value]

/-- One of these bytes. -/
def one (which : UInt8 → Bool) : Form UInt8 := fun value bytes => bytes = [value] ∧ which value

/-- All the bytes that there are. -/
def all : Form (List UInt8) := fun value bytes => value = bytes

/-- So many bytes, which spell the value. -/
def sized {α : Type} (n : Nat) (form : Form α) : Form α := fun value bytes =>
  bytes.length = n ∧ form value bytes

/-- An unsigned number, LEB128 of at most so many bytes (§ 5.2.2). That the value fits a width is
asked of an index alone. -/
def number : (most : Nat) → Form Nat
  | 0 => never
  | most + 1 => do
    let low ← byte
    if low < 128 then return low.toNat else do
      let high ← number most
      return low.toNat - 128 + 128 * high

/-- An index, a length, a count: below 2^32. -/
def index : Form Nat := do
  let n ← number 5
  if n < 4294967296 then return n else never

/-- A signed number that is not negative. -/
def positive : (most : Nat) → Form Nat
  | 0 => never
  | most + 1 => do
    let low ← byte
    if low < 64 then return low.toNat else if low < 128 then never else do
      let high ← positive most
      return low.toNat - 128 + 128 * high

/-- The index of a type where a type may stand by itself (`s33`, § 5.3.6). -/
def typeIndex : Form Nat := do
  let n ← positive 5
  if n < 4294967296 then return n else never

def times {α : Type} : Nat → Form α → Form (List α)
  | 0, _ => return []
  | n + 1, form => do
    let first ← form
    let more ← times n form
    return first :: more

/-- A count, then so many (§ 5.1.3). -/
def list {α : Type} (form : Form α) : Form (List α) := do
  let n ← index
  times n form

/-- One after another, up to the end. -/
def many {α : Type} (form : Form α) : Form (List α) := fun values bytes =>
  ∃ n, times n form values bytes

/-- A count of bytes, then the bytes, which spell the value. -/
def counted {α : Type} (form : Form α) : Form α := do
  let n ← index
  sized n form

/-- The value that the bytes spell, or none where they spell none. -/
def maybe {α : Type} (form : Form α) : Form (Option α) := fun value bytes =>
  match value with
  | some value => form value bytes
  | none => ∀ value, ¬ form value bytes

/-! ## Things + pieces -/

/-- What a module numbers (§ 2.5.1). -/
inductive Space
  | function | type | table | memory | global | tag | data | element
  deriving DecidableEq

structure Thing where
  space : Space
  index : Nat
  deriving DecidableEq

/-- What a description is made of: a byte, or a thing named by its index. -/
inductive Piece
  | byte (value : UInt8)
  | thing (named : Thing)
  deriving DecidableEq

/-- Bytes of `first` as they are, then what stands behind such a value. -/
def before {α : Type} (first : Form α) (rest : α → Form (List Piece)) : Form (List Piece) :=
  fun pieces bytes => ∃ value front back more, bytes = front ++ back ∧
    first value front ∧ rest value more back ∧ pieces = front.map .byte ++ more

/-- The bytes of this form, as they are. -/
def kept {α : Type} (form : Form α) : Form (List Piece) := before form fun _ => return []

/-- The thing, in place of the bytes that spell its index. -/
def names (space : Space) (index : Form Nat) : Form (List Piece) := do
  let n ← index
  return [.thing ⟨space, n⟩]

/-- One after the other. -/
def both (first second : Form (List Piece)) : Form (List Piece) := do
  let front ← first
  let back ← second
  return front ++ back

/-! ## Instructions (§ 5.4) -/

/-- A reference type of one byte (§ 5.3.4). -/
def isReference (code : UInt8) : Bool := 0x69 ≤ code && code ≤ 0x74

/-- A value type of one byte (§ 5.3.5). -/
def isValue (code : UInt8) : Bool := isReference code || 0x7B ≤ code && code ≤ 0x7F

/-- What stands behind an opcode. -/
inductive Behind
  /-- A number of at most so many bytes: a label, a local, a constant. -/
  | number (most : Nat)
  /-- So many bytes. -/
  | raw (n : Nat)
  /-- An index of this kind. -/
  | thing (space : Space)
  /-- A block's type. -/
  | block
  /-- What a null reference points to. -/
  | heap
  /-- Alignment, memory, offset. -/
  | memory
  /-- Labels, one more than their count. -/
  | labels
  /-- Value types. -/
  | types
  /-- The clauses of `try_table`. -/
  | catches
  deriving DecidableEq

/-- A type of one byte, or the index of a type. -/
def typed (short : UInt8 → Bool) : Form (List Piece) := fun pieces bytes =>
  kept (one short) pieces bytes ∨ names .type typeIndex pieces bytes

/-- A clause of `try_table`: with a tag (0, 1) or without one, a label. -/
def clause : Form (List Piece) := before (one (· < 4)) fun kind =>
  both (if kind < 2 then names .tag index else return []) (kept (number 5))

/-- § 5.4.6: the flags hold the alignment (0–4 in a valid module), 64 more where the memory's index
follows; 16 (an atomic's order) + 32 (an array in place of the memory) belong to forms that are left
out. The memory is named always, the alignment is a byte. -/
def memoryArgument : Form (List Piece) := do
  let flags ← number 5
  let memory ← (if flags < 16 then pure 0 else if 64 ≤ flags ∧ flags < 80 then index else never)
  let offset ← kept (number 10)
  return .byte (flags % 64).toUInt8 :: .thing ⟨.memory, memory⟩ :: offset

def Behind.form : Behind → Form (List Piece)
  | .number most => kept (Code.number most)
  | .raw n => kept (sized n all)
  | .thing space => names space index
  | .block => typed fun code => code == 0x40 || isValue code
  | .heap => typed isReference
  | .memory => memoryArgument
  | .labels => kept do
    let n ← index
    times (n + 1) (Code.number 5)
  | .types => kept (list (one isValue))
  | .catches => before index fun n => do
    let clauses ← times n clause
    return clauses.flatten

/-- Opcodes from .. to with what stands behind them: opcodes of one byte (group 0), or the numbers
behind a group's byte. Everything in Core 3.0 but the group `FB` (objects); the legacy form of
exceptions, threads. -/
def instructions : List (UInt8 × Nat × Nat × List Behind) := [
  (0, 0x00, 0x01, []),                          -- unreachable nop
  (0, 0x02, 0x04, [.block]),                    -- block loop if
  (0, 0x05, 0x05, []),                          -- else
  (0, 0x06, 0x06, [.block]),                    -- try (legacy)
  (0, 0x07, 0x08, [.thing .tag]),               -- catch (legacy) throw
  (0, 0x09, 0x09, [.number 5]),                 -- rethrow (legacy)
  (0, 0x0A, 0x0B, []),                          -- throw_ref end
  (0, 0x0C, 0x0D, [.number 5]),                 -- br br_if
  (0, 0x0E, 0x0E, [.labels]),                   -- br_table
  (0, 0x0F, 0x0F, []),                          -- return
  (0, 0x10, 0x10, [.thing .function]),          -- call
  (0, 0x11, 0x11, [.thing .type, .thing .table]), -- call_indirect
  (0, 0x12, 0x12, [.thing .function]),          -- return_call
  (0, 0x13, 0x13, [.thing .type, .thing .table]), -- return_call_indirect
  (0, 0x14, 0x15, [.thing .type]),              -- call_ref return_call_ref
  (0, 0x18, 0x18, [.number 5]),                 -- delegate (legacy)
  (0, 0x19, 0x1B, []),                          -- catch_all (legacy) drop select
  (0, 0x1C, 0x1C, [.types]),                    -- select t*
  (0, 0x1F, 0x1F, [.block, .catches]),          -- try_table
  (0, 0x20, 0x22, [.number 5]),                 -- local.get local.set local.tee
  (0, 0x23, 0x24, [.thing .global]),            -- global.get global.set
  (0, 0x25, 0x26, [.thing .table]),             -- table.get table.set
  (0, 0x28, 0x3E, [.memory]),                   -- i32.load .. i64.store32
  (0, 0x3F, 0x40, [.thing .memory]),            -- memory.size memory.grow
  (0, 0x41, 0x41, [.number 5]),                 -- i32.const
  (0, 0x42, 0x42, [.number 10]),                -- i64.const
  (0, 0x43, 0x43, [.raw 4]),                    -- f32.const
  (0, 0x44, 0x44, [.raw 8]),                    -- f64.const
  (0, 0x45, 0xC4, []),                          -- i32.eqz .. i64.extend32_s
  (0, 0xD0, 0xD0, [.heap]),                     -- ref.null
  (0, 0xD1, 0xD1, []),                          -- ref.is_null
  (0, 0xD2, 0xD2, [.thing .function]),          -- ref.func
  (0, 0xD3, 0xD4, []),                          -- ref.eq ref.as_non_null
  (0, 0xD5, 0xD6, [.number 5]),                 -- br_on_null br_on_non_null
  (0xFC, 0, 7, []),                             -- i32.trunc_sat_f32_s .. i64.trunc_sat_f64_u
  (0xFC, 8, 8, [.thing .data, .thing .memory]), -- memory.init
  (0xFC, 9, 9, [.thing .data]),                 -- data.drop
  (0xFC, 10, 10, [.thing .memory, .thing .memory]), -- memory.copy
  (0xFC, 11, 11, [.thing .memory]),             -- memory.fill
  (0xFC, 12, 12, [.thing .element, .thing .table]), -- table.init
  (0xFC, 13, 13, [.thing .element]),            -- elem.drop
  (0xFC, 14, 14, [.thing .table, .thing .table]), -- table.copy
  (0xFC, 15, 17, [.thing .table]),              -- table.grow table.size table.fill
  (0xFD, 0, 11, [.memory]),                     -- v128.load .. v128.store
  (0xFD, 12, 13, [.raw 16]),                    -- v128.const i8x16.shuffle
  (0xFD, 14, 20, []),                           -- i8x16.swizzle .. f64x2.splat
  (0xFD, 21, 34, [.raw 1]),                     -- i8x16.extract_lane_s .. f64x2.replace_lane
  (0xFD, 35, 83, []),                           -- i8x16.eq .. v128.any_true
  (0xFD, 84, 91, [.memory, .raw 1]),            -- v128.load8_lane .. v128.store64_lane
  (0xFD, 92, 93, [.memory]),                    -- v128.load32_zero v128.load64_zero
  (0xFD, 94, 153, []),                          -- f32x4.demote_f64x2_zero .. i16x8.max_u
  (0xFD, 155, 161, []),                         -- i16x8.avgr_u .. i32x4.neg
  (0xFD, 163, 164, []),                         -- i32x4.all_true i32x4.bitmask
  (0xFD, 167, 174, []),                         -- i32x4.extend_low_i16x8_s .. i32x4.add
  (0xFD, 177, 177, []),                         -- i32x4.sub
  (0xFD, 181, 186, []),                         -- i32x4.mul .. i32x4.dot_i16x8_s
  (0xFD, 188, 193, []),                         -- i32x4.extmul_low_i16x8_s .. i64x2.neg
  (0xFD, 195, 196, []),                         -- i64x2.all_true i64x2.bitmask
  (0xFD, 199, 206, []),                         -- i64x2.extend_low_i32x4_s .. i64x2.add
  (0xFD, 209, 209, []),                         -- i64x2.sub
  (0xFD, 213, 225, []),                         -- i64x2.mul .. f32x4.neg
  (0xFD, 227, 237, []),                         -- f32x4.sqrt .. f64x2.neg
  (0xFD, 239, 275, []),                         -- f64x2.sqrt .. i32x4.relaxed_dot_i8x16_i7x16_add_s
  (0xFE, 0, 2, [.memory]),                      -- memory.atomic.notify wait32 wait64
  (0xFE, 3, 3, [.raw 1]),                       -- atomic.fence
  (0xFE, 16, 78, [.memory])]                    -- i32.atomic.load .. i64.atomic.rmw32.cmpxchg_u

/-- What stands behind this opcode, none for one that is left out. -/
def follows (group : UInt8) (code : Nat) : Option (List Behind) :=
  (instructions.find? fun (own, first, last, _) =>
    own == group && first ≤ code && code ≤ last).map fun (_, _, _, behind) => behind

/-- What follows the opcode. -/
def operands (group : UInt8) (code : Nat) : Form (List Piece) :=
  match follows group code with
  | none => never
  | some behind => (behind.map Behind.form).foldr both (return [])

def instruction : Form (List Piece) := before byte fun first =>
  if first < 0xFC then operands 0 first.toNat else before index fun code => operands first code

/-- The instruction `end`. -/
def last : List Piece := [.byte 0x0B]

/-- A constant expression (§ 5.4.9): instructions up to the first `end`; it holds no block. -/
def expression : Form Unit := fun _ bytes => ∃ before front,
  bytes = front ++ [0x0B] ∧ many instruction before front ∧ last ∉ before

/-- A function's code (§ 5.5.14): runs of locals, then instructions, the last one `end`. -/
def code : Form (List Piece) :=
  before (list do
    let _ ← index
    one isValue)
  fun _ pieces bytes => ∃ all, many instruction all bytes ∧ all.getLast? = some last ∧ pieces =
    all.flatten

/-! ## Modules (§ 5.5) -/

/-- A function type of the plain form: parameters, results. -/
def signature : Form (List UInt8 × List UInt8) := do
  let _ ← one (· == 0x60)
  let parameters ← list (one isValue)
  let results ← list (one isValue)
  return (parameters, results)

/-- § 5.3.12 with one of these flags (1 = a maximum follows, 2 = shared, 4 = 64-bit): 64-bit,
shared. -/
def limits (flags : List UInt8) : Form (Bool × Bool) := do
  let own ← one flags.contains
  let _ ← times (if own % 2 = 1 then 2 else 1) (number 10)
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

def table : Form Table := do
  let element ← one isReference
  let (wide, _) ← limits [0, 1, 4, 5]
  return ⟨element, wide⟩

def memory : Form Memory := do
  let (wide, shared) ← limits [0, 1, 3, 4, 5, 7]
  return ⟨wide, shared⟩

def global : Form Global := do
  let type ← one isValue
  let variable_ ← one (· < 2)
  return ⟨type, variable_ == 1⟩

/-- A tag's type; the one attribute there is. -/
def tag : Form Nat := do
  let _ ← one (· == 0)
  index

/-- What an import brings. -/
inductive Brings
  | function (type : Nat)
  | table (own : Table)
  | memory (own : Memory)
  | global (own : Global)
  | tag (type : Nat)

structure Import where
  source : List UInt8
  name : List UInt8
  brings : Brings

def brings : (kind : Nat) → Form Brings
  | 0 => do return .function (← index)
  | 1 => do return .table (← table)
  | 2 => do return .memory (← memory)
  | 3 => do return .global (← global)
  | 4 => do return .tag (← tag)
  | _ => never

def import_ : Form Import := do
  let source ← counted all
  let name ← counted all
  let kind ← byte
  let brings ← brings kind.toNat
  return ⟨source, name, brings⟩

/-- A table of the module's own, behind `40 00` with a first value. -/
def ownTable : Form Table := fun own bytes => table own bytes ∨
  (do let _ ← one (· == 0x40)
      let _ ← one (· == 0)
      let own ← table
      let _ ← expression
      return own : Form Table) own bytes

def ownGlobal : Form Global := do
  let own ← global
  let _ ← expression
  return own

/-- What is exported under a name: 0 = a function, 1 = a table, 2 = a memory, 3 = a global, 4 = a
tag. -/
structure Export where
  name : String
  kind : UInt8
  index : Nat

def export_ : Form Export := do
  let name ← counted fun name bytes => name.toUTF8.data.toList = bytes
  let kind ← one (· < 5)
  let index ← index
  return ⟨name, kind, index⟩

/-- A data segment: how many bytes it holds. Form 0: memory 0, its place; 1: no place; 2: memory,
place. -/
def segment : Form Nat := do
  let form ← index
  let _ ← (if form = 2 then index else if form < 2 then pure 0 else never)
  let _ ← (if form = 1 then pure () else expression)
  let held ← counted all
  return held.length

/-- What a listing needs of a module. Lists without the imported things. -/
structure Module where
  types : List (List UInt8 × List UInt8)
  imports : List Import
  functions : List Nat
  tables : List Table
  memories : List Memory
  tags : List Nat
  globals : List Global
  exports : List Export
  start : Option Nat
  /-- The pieces of each function's code, none for bytes that are no code of the forms above. -/
  code : List (Option (List Piece))
  segments : List Nat

/-- A section (§ 5.5.2): its number, its contents. -/
abbrev Section := UInt8 × List UInt8

/-- The sections of a file: custom ones (0) anywhere, the others once at most, in this order. -/
def sections : Form (List Section) := fun all file => ∃ rest,
  file = [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00] ++ rest ∧
  many (do
    let id ← byte
    let contents ← counted Code.all
    return (id, contents)) all rest ∧
  ((all.map (·.1)).filter (· != 0)).Sublist [1, 2, 3, 4, 5, 13, 6, 7, 8, 9, 12, 10, 11]

/-- What the section with this number spells; `empty` where the file has none. -/
def contents {α : Type} (all : List Section) (id : UInt8) (form : Form α) (empty value : α) :
    Prop :=
  match all.find? (·.1 == id) with
  | none => value = empty
  | some (_, bytes) => form value bytes

/-- The module that a file holds. -/
def module : Form Module := fun m file => ∃ all, sections all file ∧
  contents all 1 (list signature) [] m.types ∧
  contents all 2 (list import_) [] m.imports ∧
  contents all 3 (list index) [] m.functions ∧
  contents all 4 (list ownTable) [] m.tables ∧
  contents all 5 (list memory) [] m.memories ∧
  contents all 13 (list tag) [] m.tags ∧
  contents all 6 (list ownGlobal) [] m.globals ∧
  contents all 7 (list export_) [] m.exports ∧
  contents all 8 (do return some (← index)) none m.start ∧
  contents all 10 (list (counted (maybe code))) [] m.code ∧
  contents all 11 (list segment) [] m.segments ∧
  m.functions.length = m.code.length

/-! ## Descriptions -/

/-- A number in shortest LEB128. -/
def short (n : Nat) : List UInt8 :=
  if n < 128 then [n.toUInt8] else (n % 128 + 128).toUInt8 :: short (n / 128)

/-- Bytes behind their count. -/
def text (bytes : List UInt8) : List UInt8 := short bytes.length ++ bytes

/-- The two names by which a thing is imported; none for the module's own. -/
abbrev Origin := Option (List UInt8 × List UInt8)

def origin : Origin → List UInt8
  | none => [0]
  | some (source, name) => 1 :: text source ++ text name

def Brings.function? : Brings → Option Nat | .function type => some type | _ => none
def Brings.table? : Brings → Option Table | .table own => some own | _ => none
def Brings.memory? : Brings → Option Memory | .memory own => some own | _ => none
def Brings.global? : Brings → Option Global | .global own => some own | _ => none
def Brings.tag? : Brings → Option Nat | .tag type => some type | _ => none

/-- The things of a kind: the imported ones, then the module's own (§ 2.5.1). -/
def Module.every {α : Type} (m : Module) (pick : Brings → Option α) (own : List α) :
    List (Origin × α) :=
  m.imports.filterMap (fun one => (pick one.brings).map (some (one.source, one.name), ·)) ++
    own.map (none, ·)

def flag (own : Bool) : UInt8 := if own then 1 else 0

/-- What a thing is, none where the module has no such thing (or no code that can be read). A data
or element segment = that it is one: whether the module has it is not asked. -/
def Module.describe (m : Module) (thing : Thing) : Option (List Piece) :=
  match thing.space with
  | .function => do
    let every := m.every Brings.function? m.functions
    let (from_, type) ← every[thing.index]?
    let head := (0x01 :: origin from_).map Piece.byte ++ [.thing ⟨.type, type⟩]
    if from_.isSome then return head else do
      let code ← m.code[thing.index - (every.length - m.functions.length)]?
      return head ++ (← code)
  | .type => do
    let (parameters, results) ← m.types[thing.index]?
    return (0x02 :: text parameters ++ text results).map .byte
  | .table => do
    let (from_, own) ← (m.every Brings.table? m.tables)[thing.index]?
    return (0x03 :: origin from_ ++ [own.element, flag own.wide]).map .byte
  | .memory => do
    let (from_, own) ← (m.every Brings.memory? m.memories)[thing.index]?
    return (0x04 :: origin from_ ++ [flag own.wide, flag own.shared]).map .byte
  | .global => do
    let (from_, own) ← (m.every Brings.global? m.globals)[thing.index]?
    return (0x05 :: origin from_ ++ [own.type, flag own.variable_]).map .byte
  | .tag => do
    let (from_, type) ← (m.every Brings.tag? m.tags)[thing.index]?
    return (0x06 :: origin from_).map Piece.byte ++ [.thing ⟨.type, type⟩]
  | .data => some [.byte 0x07]
  | .element => some [.byte 0x08]

/-! ## Listings -/

/-- The things that have a number, in the order of the numbers, behind these pieces: each thing
without one gets the next. -/
def meet : List Thing → List Piece → List Thing
  | things, [] => things
  | things, .byte _ :: more => meet things more
  | things, .thing named :: more =>
    meet (if named ∈ things then things else things ++ [named]) more

/-- Describes the things from number `k` on, those included that this brings: all that have a number
in the end, the descriptions; none where a thing has no description or the steps do not suffice. -/
def reach (describe : Thing → Option (List Piece)) :
    (steps k : Nat) → List Thing → Option (List Thing × List (List Piece))
  | 0, _, _ => none
  | steps + 1, k, things =>
    match things[k]? with
    | none => some (things, [])
    | some thing => do
      let pieces ← describe thing
      let (things, more) ← reach describe steps (k + 1) (meet things pieces)
      return (things, pieces :: more)

/-- A piece in a listing, a thing by its number. -/
def spell (things : List Thing) : Piece → List UInt8
  | .byte value => [0x00, value]
  | .thing named => 0x01 :: short (things.idxOf named)

def mostThings : Nat := 256
def mostBytes : Nat := 2097152

/-- The listing of a function: the things in the order of their numbers, the bytes. -/
def listing (describe : Thing → Option (List Piece)) (function : Nat) :
    Option (List Thing × List UInt8) := do
  let (things, descriptions) ← reach describe (mostThings + 1) 0 [⟨.function, function⟩]
  let bytes := [0x63, 0x66, 0x31, 0x00] ++
    descriptions.flatMap fun pieces => pieces.flatMap (spell things) ++ [0x02]
  if bytes.length ≤ mostBytes then return (things, bytes) else none

/-! ## The same code -/

/-- Two pieces that are alike where these things are held for the same. -/
inductive Alike (same : Thing → Thing → Prop) : Piece → Piece → Prop
  | byte (value : UInt8) : Alike same (.byte value) (.byte value)
  | thing {x y : Thing} : same x y → Alike same (.thing x) (.thing y)

/-- Pieces one by one alike. -/
inductive AllAlike (same : Thing → Thing → Prop) : List Piece → List Piece → Prop
  | nil : AllAlike same [] []
  | cons {p q : Piece} {ps qs : List Piece} :
    Alike same p q → AllAlike same ps qs → AllAlike same (p :: ps) (q :: qs)

/-- One function is another one's code but for the numbers of things: some one-to-one correspondence
of things holds the two for the same, and the things that it holds for the same are described alike.
-/
def SameCode (describe describe' : Thing → Option (List Piece)) (function function' : Nat) : Prop :=
  ∃ same : Thing → Thing → Prop, same ⟨.function, function⟩ ⟨.function, function'⟩ ∧
    (∀ x y y', same x y → same x y' → y = y') ∧ (∀ x x' y, same x y → same x' y → x = x') ∧
    ∀ x y, same x y → ∃ pieces pieces', describe x = some pieces ∧ describe' y = some pieces' ∧
      AllAlike same pieces pieces'

end FvapiSpec.Code
