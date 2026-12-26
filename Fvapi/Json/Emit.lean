import Fvapi.Json.Print
import Init.Data.Iterators

/-! JSON text produced on demand: a writer pulls it from borrowed sources through one block, so a
text of any length needs no printed copy of itself. `FvapiProof.Json.Emit`: a producer's bytes = the
canonical text of the value it prints, and the stream writes are those bytes in order. -/

namespace Fvapi.Json

/-- Bytes still to write. Each `rest` runs when the writer reaches it. -/
inductive Blocks where
  | done
  | byte (b : UInt8) (rest : Unit → Blocks)
  | bytes (b : ByteArray) (rest : Unit → Blocks)
  /-- A value's canonical text. It enters the block whole: for values of bounded size. -/
  | value (v : Value) (rest : Unit → Blocks)
  /-- The first `n` bytes of a borrowed buffer from `i` on. -/
  | slice (b : ByteArray) (i n : Nat) (rest : Unit → Blocks)

namespace Blocks

/-- `total` + how many bytes they are. -/
def size (total : Nat) : Blocks → Nat
  | .done => total
  | .byte _ rest => size (total + 1) (rest ())
  | .bytes b rest => size (total + b.size) (rest ())
  | .value v rest => size (total + (print v).size) (rest ())
  | .slice b i n rest => size (total + min n (b.size - i)) (rest ())

/-- The pending bytes, handed to the stream once they reach `limit`. -/
@[inline] def flushed (output : IO.FS.Stream) (limit : Nat) (out : ByteArray) : IO ByteArray := do
  if limit ≤ out.size then
    output.write out
    return ByteArray.emptyWithCapacity limit
  return out

def writeSlice (output : IO.FS.Stream) (limit : Nat) (b : ByteArray) :
    Nat → Nat → ByteArray → IO ByteArray
  | _, 0, out => return out
  | i, n + 1, out =>
    if h : i < b.size then do
      writeSlice output limit b (i + 1) n (← flushed output limit (out.push b[i]))
    else return out

/-- Writes the pending bytes `out`, then the blocks, about `limit` bytes at a time. -/
def write (output : IO.FS.Stream) (limit : Nat) : Blocks → ByteArray → IO Unit
  | .done, out => output.write out
  | .byte b rest, out => do write output limit (rest ()) (← flushed output limit (out.push b))
  | .bytes b rest, out => do write output limit (rest ()) (← flushed output limit (out ++ b))
  | .value v rest, out => do write output limit (rest ()) (← flushed output limit (printTo out v))
  | .slice b i n rest, out => do
    write output limit (rest ()) (← writeSlice output limit b i n out)

end Blocks

/-- A producer: its own bytes, then the rest. -/
abbrev Emit := (Unit → Blocks) → Blocks

/-- An array's elements: told whether one is already out (its comma depends on it), they tell the
rest the same. -/
abbrev Items := Bool → (Bool → Blocks) → Blocks

namespace Items

def one (e : Emit) : Items := fun out rest =>
  if out then .byte 0x2C fun _ => e fun _ => rest true else e fun _ => rest true

def list {α : Type} (f : α → Items) : List α → Items
  | [] => fun out rest => rest out
  | x :: xs => fun out rest => f x out fun out => list f xs out rest

/-- An iterator's elements, each begun from the writer's loop (the empty bytes): a long run of
elements that print nothing takes no stack. -/
def iter {α β : Type} [Std.Iterator α Id β] [Std.Iterators.Finite α Id] (f : β → Items)
    (it : Std.Iter (α := α) β) : Items := fun out rest =>
  .bytes .empty fun _ =>
    match it.step with
    | .yield it' x _ => f x out fun out => iter f it' out rest
    | .skip it' _ => iter f it' out rest
    | .done _ => rest out
termination_by it.finitelyManySteps

end Items

namespace Emit

def val (v : Value) : Emit := .value v

def array (items : Items) : Emit := fun rest =>
  .byte 0x5B fun _ => items false fun _ => .byte 0x5D rest

def member (key : String) (e : Emit) : Emit := fun rest =>
  .value (.str key) fun _ => .byte 0x3A fun _ => e rest

/-- An object: its members in `Value.object`'s order. -/
def object (ms : List (String × Emit)) : Emit := fun rest =>
  .byte 0x7B fun _ =>
    Items.list (fun m => .one (member m.1 m.2)) (ms.mergeSort fun a b => decide (a.1 ≤ b.1)) false
      fun _ => .byte 0x7D rest

end Emit

end Fvapi.Json
