/-! Positive controls for `alloc-observe.sh` (E-A40 observation): one window per known
allocation shape; each label names the observer columns it must show (verified on vflab, Lean
4.35). Small objects = `lean_alloc_small_object_core` (count = heartbeats, size arg = 24 B per
cons/Prod); every other allocation = one `mi_malloc` of header + capacity (sarray/array 24 B,
string 32 B); `mi_realloc` never fires (growth copies). Growth: ByteArray + Array push
cap' = 2(cap + 1) from 0; String push cap 12, then cap' = 2cap + 1; append cap = 2 × size. -/

/-- Heartbeats spent by `f x`; `x` comes from a ref read after the first counter read. -/
private def window {α β : Type} (x : α) (f : α → β) (consume : β → Nat) : IO Nat := do
  let cell ← IO.mkRef x
  let before ← IO.getNumHeartbeats
  let input ← cell.get
  if consume (f input) == 7777777 then IO.println "alloc-controls: unreachable"
  let after ← IO.getNumHeartbeats
  return after - before

private def pushLoop (n : Nat) : Array Nat := Id.run do
  let mut out : Array Nat := #[]
  for i in [0:n] do
    out := out.push i
  return out

private def row (label : String) (observed : Nat) : IO Unit :=
  IO.println s!"alloc-controls: {label} heartbeats={observed}"

def main : IO UInt32 := do
  let bytes := List.replicate 65536 (7 : UInt8)
  let small := List.replicate 1024 (7 : UInt8)
  let smallArray := small.toByteArray
  let half := "".pushn 'a' 32768
  row "prod.100 small=200/4800 (map reuses the exclusive cells)" (← window 100
    (fun k => (List.replicate k (0 : Nat)).map fun x => (x, x)) List.length)
  row "bytes.toByteArray.65536 mi=16/262492" (← window bytes List.toByteArray ByteArray.size)
  row "bytes.emptyWithCapacity.65536 mi=1/65560" (← window 65536
    ByteArray.emptyWithCapacity ByteArray.size)
  row "bytes.data.toList.1024 small=1024/24576 mi=1/8216" (← window smallArray
    (fun b => b.data.toList) List.length)
  row "string.pushn.65536 mi=14/213413" (← window 65536 (fun n => "".pushn 'a' n)
    String.utf8ByteSize)
  row "string.append.32768 mi=1/131106" (← window half (fun s => s ++ s) String.utf8ByteSize)
  row "array.push.100 small=1/32 mi=6/2064" (← window 100 pushLoop Array.size)
  row "array.replicate.65536 mi=1/524312" (← window 65536
    (fun n => Array.replicate n (0 : Nat)) Array.size)
  row "closure object=1 mi=1/32" (← window 5 (fun n => fun m : Nat => m + n) (fun f => f 1))
  IO.println s!"alloc-controls: shared={bytes.length + small.length + half.length}"
  return 0
