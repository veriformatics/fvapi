import Std

/-! A stored object's bytes = one packed buffer (1 B a byte), written once + shared by pointer from
then on. Walks over it index the buffer in place; a run that starts inside a buffer is borrowed as a
`Tail`, its bytes copied only where they leave (a block, a part). -/
namespace Fvapi.Store

abbrev Bytes := ByteArray

instance : Repr Bytes := ⟨fun bytes _ => repr bytes.data⟩

/-- The byte at `index`; `none` past the end. -/
@[inline] def byteAt? (bytes : Bytes) (index : Nat) : Option UInt8 :=
  if h : index < bytes.size then some bytes[index] else none

/-- The `count` bytes of `first` from `i` = those of `second` from `j`, both runs in range; nothing
is copied. -/
def sameRun (first : Bytes) (i : Nat) (second : Bytes) (j : Nat) : Nat → Bool
  | 0 => true
  | count + 1 =>
    if h : i < first.size ∧ j < second.size then
      if first[i]'h.1 == second[j]'h.2 then sameRun first (i + 1) second (j + 1) count else false
    else false

/-- `first ++ second`, the second buffer shared when the first is empty. -/
def joined (first second : Bytes) : Bytes := if first.size = 0 then second else first ++ second

/-- `bytes.extract start stop`, the whole buffer shared. -/
def run (bytes : Bytes) (start stop : Nat) : Bytes :=
  if start = 0 ∧ bytes.size ≤ stop then bytes else bytes.extract start stop

theorem joined_eq (first second : Bytes) : joined first second = first ++ second := by
  unfold joined
  split
  · rename_i empty
    rw [ByteArray.size_eq_zero_iff.mp empty, ByteArray.empty_append]
  · rfl

theorem run_eq (bytes : Bytes) (start stop : Nat) :
    run bytes start stop = bytes.extract start stop := by
  unfold run
  split
  · rename_i whole
    obtain ⟨rfl, le⟩ := whole
    rw [show stop = max stop bytes.size by omega, ByteArray.extract_zero_max_size]
  · rfl

/-- A borrowed run of a stored buffer: from `start` to its end. -/
structure Tail where
  source : Bytes
  start : Nat := 0
  deriving Inhabited

namespace Tail

def drop (tail : Tail) (count : Nat) : Tail := { tail with start := tail.start + count }

/-- The first `count` bytes, copied into a buffer of their size. -/
def take (tail : Tail) (count : Nat) : Bytes :=
  tail.source.extract tail.start (tail.start + count)

end Tail

end Fvapi.Store
