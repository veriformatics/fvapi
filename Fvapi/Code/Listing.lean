import Fvapi.Code.Module
import Std.Data.HashMap

/-! A function's listing (contract `docs/contracts/U5-lookup.md` part G, reference
`docs/code-cf1.md`): the function + everything that it names, down to imports, each described once,
a thing by the number of its first mention in place of its index. Two functions have one listing
where they are the same code but for the numbers of things. -/
namespace Fvapi.Code

/-- What a listing holds at most. -/
def mostThings : Nat := 256
def mostBytes : Nat := 2097152

/-- A number in shortest LEB128. -/
def short (n : Nat) : List UInt8 :=
  if n < 128 then [n.toUInt8] else (n % 128 + 128).toUInt8 :: short (n / 128)

/-- Bytes behind their count. -/
def blob (bytes : List UInt8) : List UInt8 := short bytes.length ++ bytes

/-- The two names by which a thing is imported; none for the module's own. -/
abbrev Origin := Option (ByteArray × ByteArray)

def origin : Origin → List UInt8
  | none => [0]
  | some (source, name) => 1 :: blob source.data.toList ++ blob name.data.toList

def Brings.function? : Brings → Option Nat | .function type => some type | _ => none
def Brings.table? : Brings → Option Table | .table own => some own | _ => none
def Brings.memory? : Brings → Option Memory | .memory own => some own | _ => none
def Brings.global? : Brings → Option Global | .global own => some own | _ => none
def Brings.tag? : Brings → Option Nat | .tag type => some type | _ => none

/-- The things of a kind: the imported ones, then the module's own. -/
def Module.every {α : Type} (m : Module) (pick : Brings → Option α) (own : Array α) :
    Array (Origin × α) :=
  m.imports.filterMap (fun one => (pick one.brings).map (some (one.source, one.name), ·)) ++
    own.map (none, ·)

/-- A file that was read, each kind of thing that can be imported in the order of its indices. -/
structure Source where
  file : ByteArray
  module_ : Module
  functions : Array (Origin × Nat)
  tables : Array (Origin × Table)
  memories : Array (Origin × Memory)
  globals : Array (Origin × Global)
  tags : Array (Origin × Nat)

def Source.of (file : ByteArray) (m : Module) : Source where
  file := file
  module_ := m
  functions := m.every Brings.function? m.functions
  tables := m.every Brings.table? m.tables
  memories := m.every Brings.memory? m.memories
  globals := m.every Brings.global? m.globals
  tags := m.every Brings.tag? m.tags

def Source.read (file : ByteArray) : Except Cause Source := do
  let m ← Module.read file
  return .of file m

/-- The things with their numbers, the bytes. -/
structure Listing where
  things : Array Thing
  numbers : Std.HashMap Thing Nat
  text : ByteArray

namespace Listing

def byte (l : Listing) (value : UInt8) : Listing := { l with text := (l.text.push 0x00).push value }

def bytes (l : Listing) (all : List UInt8) : Listing := all.foldl byte l

/-- A thing by its number: the one that it has, else the next one. -/
def name (l : Listing) (thing : Thing) : Listing :=
  match l.numbers[thing]? with
  | some n => { l with text := (short n).foldl (·.push ·) (l.text.push 0x01) }
  | none => ⟨l.things.push thing, l.numbers.insert thing l.things.size,
    (short l.things.size).foldl (·.push ·) (l.text.push 0x01)⟩

/-- The file's bytes from a place on, so many. -/
def raw (l : Listing) (file : ByteArray) (place : Nat) : (n : Nat) → Listing
  | 0 => l
  | n + 1 =>
    if inside : place < file.size then (l.byte (file[place]'inside)).raw file (place + 1) n else l

/-- Code from `place` to `stop` with these indices in it. -/
def code (file : ByteArray) (stop : Nat) : Listing → (place : Nat) → List Mention → Listing
  | l, place, [] => l.raw file place (stop - place)
  | l, place, mention :: more =>
    let l := l.raw file place (mention.first - place)
    let l := match mention.align with
      | some align => l.byte align
      | none => l
    code file stop (l.name mention.thing) mention.last more

/-- Each in its own bytes, the end behind them. -/
def close (l : Listing) : Listing := { l with text := l.text.push 0x02 }

end Listing

def flag (own : Bool) : UInt8 := if own then 1 else 0

/-- Describes a thing. -/
def Source.describe (source : Source) (l : Listing) (thing : Thing) : Except Cause Listing :=
  match thing.space with
  | .function =>
    match source.functions[thing.index]? with
    | none => .error (.malformed 0)
    | some (from_, type) =>
      let l := (l.bytes (0x01 :: origin from_)).name ⟨.type, type⟩
      if from_.isSome then .ok l else
        match source.module_.code[thing.index -
          (source.functions.size - source.module_.functions.size)]? with
        | none => .error (.malformed 0)
        | some body =>
          match body.mentions with
          | .error cause => .error cause
          | .ok mentions => .ok (l.code source.file body.last body.first mentions.toList)
  | .type =>
    match source.module_.types[thing.index]? with
    | none => .error (.malformed 0)
    | some (parameters, results) =>
      .ok (l.bytes (0x02 :: blob parameters.toList ++ blob results.toList))
  | .table =>
    match source.tables[thing.index]? with
    | none => .error (.malformed 0)
    | some (from_, own) => .ok (l.bytes (0x03 :: origin from_ ++ [own.element, flag own.wide]))
  | .memory =>
    match source.memories[thing.index]? with
    | none => .error (.malformed 0)
    | some (from_, own) => .ok (l.bytes (0x04 :: origin from_ ++ [flag own.wide, flag own.shared]))
  | .global =>
    match source.globals[thing.index]? with
    | none => .error (.malformed 0)
    | some (from_, own) => .ok (l.bytes (0x05 :: origin from_ ++ [own.type, flag own.variable_]))
  | .tag =>
    match source.tags[thing.index]? with
    | none => .error (.malformed 0)
    | some (from_, type) => .ok ((l.bytes (0x06 :: origin from_)).name ⟨.type, type⟩)
  | .data => .ok (l.byte 0x07)
  | .element => .ok (l.byte 0x08)

/-- Describes the things from number `k` on, those included that this brings. -/
def Source.reach (source : Source) : (steps k : Nat) → Listing → Except Cause Listing
  | 0, _, _ => .error .tooLarge
  | steps + 1, k, l =>
    match l.things[k]? with
    | none => .ok l
    | some thing =>
      match source.describe l thing with
      | .error cause => .error cause
      | .ok l =>
        let l := l.close
        if mostBytes < l.text.size then .error .tooLarge else source.reach steps (k + 1) l

/-- The listing of the function with this index. -/
def Source.listing (source : Source) (function : Nat) : Except Cause Listing :=
  source.reach (mostThings + 1) 0 {
    things := #[⟨.function, function⟩]
    numbers := (∅ : Std.HashMap Thing Nat).insert ⟨.function, function⟩ 0
    text := ⟨#[0x63, 0x66, 0x31, 0x00]⟩ }

end Fvapi.Code
