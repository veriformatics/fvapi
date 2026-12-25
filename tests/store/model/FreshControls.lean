/-! E-A40 C6 controls for `fresh-observe.py` (Lean routes): each `fresh_ctl_*` export is one
region; inputs come from refs read at run time (no closed terms but the C8b closed-term
controls'), results are kept in refs. Calls go through closures read from refs: a direct call lets
the C compiler inline the export into `main` and drop its symbol (a `Bool` result routes the
closure through `_boxed`, which drops it too). Small objects = `lean_alloc_small_object_core` (a
cons cell = 24 B), byte arrays = one `mi_malloc` of 24 B + capacity. -/

/-- A fresh byte array of capacity `n`, kept by the caller ⇒ one 24 + n B allocation. -/
@[noinline, export fresh_ctl_bytes]
def ctlBytes (n : Nat) : ByteArray := ByteArray.emptyWithCapacity n

/-- `List.map` on an exclusive list reuses its cells ⇒ no allocation. -/
@[noinline, export fresh_ctl_map_excl]
def ctlMapExcl (xs : List Nat) : List Nat := xs.map (· + 1)

/-- `List.map` on a shared list copies its spine ⇒ one cell per element, kept. -/
@[noinline, export fresh_ctl_map_shared]
def ctlMapShared (xs : List Nat) : List Nat := xs.map (· + 1)

/-- A list built + dropped inside the region ⇒ its cells allocated, then freed (`mi_free`). -/
@[noinline, export fresh_ctl_drop]
def ctlDrop (n : Nat) : Nat := (List.replicate n (7 : Nat)).length

/-- C8b window control: one closed term (`List.replicate 1000 7`, extracted by the compiler, read
through `lean_obj_once`) ⇒ the first call initializes it (1,000 cells = 24,000 B, persistent); a
later call allocates nothing. `contains k` keeps the result input-dependent (a closed `length`
would be a second lazily initialized term). -/
@[noinline, export fresh_ctl_closed]
def ctlClosed (k : Nat) : Nat := if (List.replicate 1000 (7 : Nat)).contains k then 1 else 0

/-- C8b window control: a closed `length` of a closed list = two `lean_obj_once` terms, the list's
initialized inside the length's `lean_obj_once_cold`. -/
@[noinline, export fresh_ctl_nested]
def ctlNested (k : Nat) : Nat := (List.replicate 1000 (9 : Nat)).length + k

/-- C8b GMP control: `n ^ 3` past 2^63 (a runtime input) ⇒ big-Nat storage, the result kept. -/
@[noinline, export fresh_ctl_big]
def ctlBig (n : Nat) : Nat := n * n * n

/-- C8b GMP control: the same products, dropped before return (a scalar result). -/
@[noinline, export fresh_ctl_big_drop]
def ctlBigDrop (n : Nat) : Nat := if n * n * n > n then 1 else 0

/-- C8b SUB control: `a + b` crosses 2^63 (scalar sum ⇒ `lean_big_usize_to_nat`), `+ b` = big +
small (`lean_nat_big_add`); the result kept, the first sum dropped. -/
@[noinline, export fresh_ctl_gmp_add]
def ctlGmpAdd (a b : Nat) : Nat := a + b + b

/-- C8b SUB control: one `lean_nat_big_sub` of a big fuel, the result kept (one fuel object's live
bytes). -/
@[noinline, export fresh_ctl_gmp_sub]
def ctlGmpSub (fuel _k : Nat) : Nat := fuel - 1

/-- C8b SUB control: `k` decrements of a big fuel (each `lean_nat_big_sub` makes the next value,
the old one dies), the last fuel dropped, scalar result. -/
@[noinline, export fresh_ctl_gmp_fuel]
def ctlGmpFuel (fuel k : Nat) : Nat :=
  match fuel, k with
  | 0, _ => 0
  | _, 0 => 1
  | f + 1, k + 1 => ctlGmpFuel f k

/-- C8b SUB windows' PARENT: applies `f` (a ref'd closure ⇒ the inner export stays a real call). -/
@[noinline, export fresh_ctl_gmp_w]
def ctlGmpW (f : Nat → Nat → Nat) (a b : Nat) : Nat := f a b

def main : IO UInt32 := do
  let size ← IO.mkRef (65536 : Nat)
  let count ← IO.mkRef (1024 : Nat)
  let n ← size.get
  let k ← count.get
  -- Warm-up outside every region: the same allocation routes once.
  let warm := (ByteArray.emptyWithCapacity (n / 2)).size +
    (List.replicate (k / 2) (1 : Nat)).length
  let keepBytes ← IO.mkRef ByteArray.empty
  let keepList ← IO.mkRef ([] : List Nat)
  let bytes ← IO.mkRef ctlBytes
  let excl ← IO.mkRef ctlMapExcl
  let sharedMap ← IO.mkRef ctlMapShared
  let drop ← IO.mkRef ctlDrop
  keepBytes.set ((← bytes.get) n)
  keepList.set ((← excl.get) (List.replicate k 1))
  let shared := List.replicate k 2
  let copied := (← sharedMap.get) shared
  keepList.modify fun old => old ++ copied
  let dropped := (← drop.get) k
  let closed ← IO.mkRef ctlClosed
  let first := (← closed.get) k
  let again := (← closed.get) n
  let nested ← IO.mkRef ctlNested
  let n1 := (← nested.get) k
  let n2 := (← nested.get) n
  let wide := n * n + 1
  let bigs ← IO.mkRef ctlBig
  let bigDrop ← IO.mkRef ctlBigDrop
  let kept := (← bigs.get) wide
  let gone := (← bigDrop.get) wide
  let gw ← IO.mkRef ctlGmpW
  let gadd ← IO.mkRef ctlGmpAdd
  let gsub ← IO.mkRef ctlGmpSub
  let gfuel ← IO.mkRef ctlGmpFuel
  let quad := n * n
  let sum := (← gw.get) (← gadd.get) (quad * 1610612736) (quad * 1073741824)
  let fuel := quad ^ 16 * 2 + 1
  let less := (← gw.get) (← gsub.get) fuel k
  let ran := (← gw.get) (← gfuel.get) fuel 8
  IO.println s!"fresh-controls: warm={warm} kept={(← keepBytes.get).size} \
    list={(← keepList.get).length} shared={shared.length} dropped={dropped} \
    closed={first + again} nested={n1 + n2} big={kept % 1000} bigdrop={gone} \
    gmp={sum % 1000} sub={less % 1000} fuel={ran}"
  return 0
