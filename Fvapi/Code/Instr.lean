import Fvapi.Code.Read

/-! Where a WebAssembly module's code names things of the module by their index (contract
`docs/contracts/U5-lookup.md` part G, reference `docs/code-cf1.md`): what stands behind each opcode.
Everything else in the code is bytes that stay as they are. -/
namespace Fvapi.Code

/-- What a module numbers. -/
inductive Space
  | function | type | table | memory | global | tag | data | element
  deriving Repr, DecidableEq, Hashable

structure Thing where
  space : Space
  index : Nat
  deriving Repr, DecidableEq, Hashable

/-- An index in the code: the bytes that spell it, what it names. A memory instruction's mention
covers the flags too + holds the alignment that they say. -/
structure Mention where
  first : Nat
  last : Nat
  align : Option UInt8
  thing : Thing
  deriving Repr

/-- Goes over a piece of code, with the indices met so far. -/
abbrev Step := Array Mention → Read (Array Mention)

/-- Bytes that stay as they are. -/
@[inline] def kept (read : Read Unit) : Step := fun met => do
  read
  return met

@[inline] def names (space : Space) (index : Read Nat) : Step := fun met => do
  let first ← here
  let n ← index
  let last ← here
  return met.push ⟨first, last, none, ⟨space, n⟩⟩

/-! ## Instructions -/

def isReference (code : UInt8) : Bool := 0x69 ≤ code && code ≤ 0x74

def isValue (code : UInt8) : Bool := isReference code || 0x7B ≤ code && code ≤ 0x7F

/-- What stands behind an opcode. -/
inductive Behind
  | number (most : Nat)
  | raw (n : Nat)
  | thing (space : Space)
  | block | heap | memory | labels | types | catches
  deriving Repr, DecidableEq

/-- A type of one byte, or the index of a type. -/
@[inline] def typed (short : UInt8 → Bool) : Step := fun met part place =>
  if inside : place < part.stop then
    let code := part.file[place]'(Nat.lt_of_lt_of_le inside part.within)
    if short code then .ok (met, place + 1)
    else if 0x40 ≤ code && code < 0x80 then .error (.unsupported place)
    else names .type typeIndex met part place
  else .error (.malformed place)

/-- So many times. -/
@[specialize] def again (step : Step) : Nat → Step
  | 0 => fun met => return met
  | n + 1 => fun met => do
    let met ← step met
    again step n met

/-- A clause of `try_table`: with a tag (0, 1) or without one, a label. -/
def clause : Step := fun met => do
  let kind ← one (· < 4) .unsupported
  let met ← (if kind < 2 then names .tag index met else pure met)
  passNumber 5
  return met

/-- The flags hold the alignment, 64 more where the memory's index follows; 16 + 32 announce forms
that are left out. -/
def memoryArgument : Step := fun met => do
  let first ← here
  let flags ← number 5
  let memory ← (if flags < 16 then pure 0 else if 64 ≤ flags ∧ flags < 80 then index else
    refuse .unsupported)
  let last ← here
  passNumber 10
  return met.push ⟨first, last, some (flags % 64).toUInt8, ⟨.memory, memory⟩⟩

def value : Read Unit := do
  let _ ← one isValue .unsupported
  return ()

def Behind.step : Behind → Step
  | .number most => kept (passNumber most)
  | .raw n => kept (sized n fun _ _ => .ok ())
  | .thing space => names space index
  | .block => typed fun code => code == 0x40 || isValue code
  | .heap => typed isReference
  | .memory => memoryArgument
  | .labels => kept do
    let n ← index
    pass (passNumber 5) (n + 1)
  | .types => kept do
    let n ← index
    pass value n
  | .catches => fun met => do
    let n ← index
    again clause n met

/-- Opcodes from .. to with what stands behind them: opcodes of one byte (group 0), or the numbers
behind a group's byte. -/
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

/-- The same for the opcodes of one byte, each looked up once. -/
def single : Array (Option (List Behind)) := Array.ofFn fun code : Fin 256 => follows 0 code

def each : List Behind → Step
  | [] => fun met => return met
  | first :: more => fun met => do
    let met ← first.step met
    each more met

/-- What stands behind an opcode, where it is known. -/
def known (behind : Option (List Behind)) : Step := fun met =>
  match behind with
  | none => refuse .unsupported
  | some behind => each behind met

/-- What stands behind an instruction's first byte. -/
def operands (first : UInt8) : Step := fun met =>
  if first < 0xFC then known (single[first.toNat]?).join met else do
    let code ← index
    known (follows first code) met

/-- Whether it is `end`; the indices with those of this instruction. -/
def instruction (met : Array Mention) : Read (Bool × Array Mention) := do
  let first ← byte
  let met ← operands first met
  return (first == 0x0B, met)

/-- A constant expression: instructions up to the first `end`; the fuel = the bytes there are. -/
def expressionFrom : (fuel : Nat) → Read Unit
  | 0 => refuse .malformed
  | fuel + 1 => do
    let (last, _) ← instruction #[]
    if last then return () else expressionFrom fuel

def expression : Read Unit := fun part place => expressionFrom (part.stop + 1) part place

/-- Instructions to the end, the last one `end`. -/
def toEnd : (fuel : Nat) → Array Mention → Take (Array Mention)
  | 0, _ => fun _ place => .error (.malformed place)
  | fuel + 1, met => fun part place =>
    match instruction met part place with
    | .error cause => .error cause
    | .ok ((last, met), next) =>
      if next = part.stop then if last then .ok met else .error (.malformed place)
      else toEnd fuel met part next

/-- The indices in a function's code: runs of locals, then instructions. -/
def mentions : Take (Array Mention) := fun part place =>
  match (do
    let n ← index
    pass (do let _ ← index; value) n : Read Unit) part place with
  | .error cause => .error cause
  | .ok ((), next) => toEnd (part.stop + 1) #[] part next

end Fvapi.Code
