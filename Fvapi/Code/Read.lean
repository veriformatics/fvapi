/-! Reads the binary format of WebAssembly (contract `docs/contracts/U5-lookup.md` part G, reference
`docs/code-cf1.md`): places in a file, numbers, lists. The reviewed forms = `FvapiSpec/Code.lean`,
name by name. -/
namespace Fvapi.Code

/-- Why a file or a function has no fingerprint; the place = a byte of the file. -/
inductive Cause
  /-- No module of the binary format. -/
  | malformed (place : Nat)
  /-- A form that the reference leaves out. -/
  | unsupported (place : Nat)
  /-- More than a listing holds. -/
  | tooLarge
  deriving Repr, DecidableEq

/-- A file, read up to `stop`. -/
structure Part where
  file : ByteArray
  stop : Nat
  within : stop ≤ file.size

/-- Reads from a place on; what it read, the place behind it. -/
def Read (α : Type) := Part → Nat → Except Cause (α × Nat)

/-- Reads from a place on all that there is. -/
def Take (α : Type) := Part → Nat → Except Cause α

@[always_inline] instance : Monad Read where
  pure value := fun _ place => .ok (value, place)
  bind first rest := fun part place =>
    match first part place with
    | .error cause => .error cause
    | .ok (value, next) => rest value part next

@[inline] def refuse {α : Type} (cause : Nat → Cause) : Read α := fun _ place =>
    .error (cause place)

/-- The place itself. -/
@[inline] def here : Read Nat := fun _ place => .ok (place, place)

/-- One of these bytes. -/
@[inline] def one (which : UInt8 → Bool) (cause : Nat → Cause := .malformed) : Read UInt8 :=
  fun part place =>
    if inside : place < part.stop then
      let value := part.file[place]'(Nat.lt_of_lt_of_le inside part.within)
      if which value then .ok (value, place + 1) else .error (cause place)
    else .error (.malformed place)

@[inline] def byte : Read UInt8 := one fun _ => true

/-- An unsigned number, LEB128 of at most so many bytes. -/
def number : (most : Nat) → Read Nat
  | 0 => refuse .malformed
  | most + 1 => do
    let low ← byte
    if low < 128 then return low.toNat else do
      let high ← number most
      return low.toNat - 128 + 128 * high

/-- Passes over one. -/
def passNumber : (most : Nat) → Read Unit
  | 0 => refuse .malformed
  | most + 1 => do
    let low ← byte
    if low < 128 then return () else passNumber most

/-- An index, a length, a count: below 2^32 (a literal of 2^32 would be parsed at every use). -/
def index : Read Nat := do
  let n ← number 5
  if n ≤ 4294967295 then return n else refuse .malformed

/-- A signed number that is not negative. -/
def positive : (most : Nat) → Read Nat
  | 0 => refuse .malformed
  | most + 1 => do
    let low ← byte
    if low < 64 then return low.toNat else if low < 128 then refuse .malformed else do
      let high ← positive most
      return low.toNat - 128 + 128 * high

/-- The index of a type where a type may stand by itself. -/
def typeIndex : Read Nat := do
  let n ← positive 5
  if n ≤ 4294967295 then return n else refuse .malformed

/-- So many more items. -/
@[specialize] def times {α : Type} (read : Read α) : Nat → Array α → Read (Array α)
  | 0, all => return all
  | n + 1, all => do
    let item ← read
    times read n (all.push item)

/-- A count, then so many. -/
@[inline] def list {α : Type} (read : Read α) : Read (Array α) := do
  let n ← index
  times read n #[]

/-- Passes over so many. -/
@[specialize] def pass (read : Read Unit) : Nat → Read Unit
  | 0 => return ()
  | n + 1 => do
    read
    pass read n

/-- One after another, up to the end; the fuel = the bytes there are. -/
@[specialize] def many {α : Type} (read : Read α) : (fuel : Nat) → Array α → Take (Array α)
  | 0, all => fun part place => if place = part.stop then .ok all else .error (.malformed place)
  | fuel + 1, all => fun part place =>
    if place = part.stop then .ok all else
      match read part place with
      | .error cause => .error cause
      | .ok (item, next) => many read fuel (all.push item) part next

/-- What is read is all that there is. -/
@[inline] def Read.whole {α : Type} (read : Read α) : Take α := fun part place =>
  match read part place with
  | .error cause => .error cause
  | .ok (value, next) => if next = part.stop then .ok value else .error (.malformed next)

/-- So many bytes, read whole. -/
@[inline] def sized {α : Type} (n : Nat) (take : Take α) : Read α := fun part place =>
  if inside : place + n ≤ part.stop then
    match take ⟨part.file, place + n, Nat.le_trans inside part.within⟩ place with
    | .error cause => .error cause
    | .ok value => .ok (value, place + n)
  else .error (.malformed place)

/-- A count of bytes, then the bytes, read whole. -/
@[inline] def counted {α : Type} (take : Take α) : Read α := do
  let n ← index
  sized n take

/-- The first place, the place behind the last. -/
@[inline] def span : Take (Nat × Nat) := fun part place => .ok (place, part.stop)

@[inline] def bytes : Take ByteArray := fun part place => .ok (part.file.extract place part.stop)

end Fvapi.Code
