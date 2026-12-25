import Fvapi.Store.Model

/-! E-A40 logical charge (W3 slice 1): allocation events + bytes under a fixed 64-bit object
model, independent of every configured limit. Each cost function follows the compiled allocation
sites of its definition (`.lake/build/ir/Fvapi/Store/<Module>.c`); a site table maps every
compiled site to its term. Two observers check the counts independently: runtime heartbeats
(`IO.getNumHeartbeats`, incremented on the constructor path `lean_alloc_small_object` alone) and
uprobes on `lean_alloc_small_object_core` + `lean_alloc_object` (closures, arrays, strings:
invisible to heartbeats). -/
namespace Fvapi.Store.Cost

open Fvapi.Json

/-- Allocation events: constructor-path `objects`, `lean_alloc_object` `others` (closures, arrays,
strings), and their bytes. -/
structure Charge where
  objects : Nat := 0
  others : Nat := 0
  bytes : Nat := 0
  deriving Repr, DecidableEq

instance : Add Charge :=
  ⟨fun a b => ⟨a.objects + b.objects, a.others + b.others, a.bytes + b.bytes⟩⟩

/-- `n` copies of a charge. -/
def times (n : Nat) (charge : Charge) : Charge :=
  ⟨n * charge.objects, n * charge.others, n * charge.bytes⟩

def sum (charges : List Charge) : Charge := charges.foldl (· + ·) {}

/-- One constructor object with `fields` boxed fields: an 8-byte header + 8 bytes per field. -/
def ctor (fields : Nat) : Charge := ⟨1, 0, 8 + 8 * fields⟩

/-- One `List.cons` cell. -/
def cell : Charge := ctor 2

/-- Compiled `List.appendTR xs ys` = `reverseAux xs.reverse ys` over a shared `xs`: |xs| cells
for the reversal; `reverseAux` then rebuilds in those exclusive cells in place (reset/reuse), so
the copy costs |xs| whatever `ys` is (heartbeats: probe slice 1a). A exclusive `xs` costs 0. -/
def append (n : Nat) : Charge := times n cell

/-- Compiled `List.mapTR.loop`: one accumulator cell + the mapped element per input; the final
reversal of the exclusive accumulator reuses its cells in place. -/
def mapTR (n : Nat) (element : Charge) : Charge := times n cell + times n element

/-- `appendTR` copies of a left-nested join `((l₀ ++ l₁) ++ l₂) ++ …`: each copies the
accumulated prefix. -/
def joinPrefixes : List Nat → Nat → Charge
  | [], _ => {}
  | [_], _ => {}
  | n :: rest, acc => append (acc + n) + joinPrefixes rest (acc + n)

/-- One libc `malloc` (libc++ `operator new`, GMP limbs) of `bytes`: an `others` allocation. -/
def libc (bytes : Nat) : Charge := ⟨0, 1, bytes⟩

/-- A small object of `objs` pointer fields + `scalars` scalar bytes, 8-byte aligned. -/
def ctorS (objs scalars : Nat) : Charge := ⟨1, 0, (8 + 8 * objs + scalars + 7) / 8 * 8⟩

/-- libc++ (statically linked, `std::__1`) `std::string(ptr, n)` (Lean's `string_to_std`): inline
below 23 bytes, else one `operator new` of the recommended capacity + 1 = `n + 1` rounded up
to 16. -/
def stdStringCopy (n : Nat) : Charge := if n < 23 then {} else libc ((n + 1 + 15) / 16 * 16)

/-- libc++ `std::vector<unsigned>` grown by `push_back` from empty to `c` elements: capacities
1, 2, 4, …, 2^k ≥ c, one `operator new` of 4 × capacity each. -/
def vectorGrowth (c : Nat) : Charge :=
  if c = 0 then {} else
    let k := Nat.log2 (2 * c - 1)
    ⟨0, k + 1, 4 * (2 ^ (k + 1) - 1)⟩

/-- Σ of the nine state-family lengths `extend` copies. -/
def stateSize (s : State) : Nat :=
  s.entries.length + s.origins.length + s.revisions.length + s.audits.length +
    s.answers.length + s.admissions.length + s.deliveries.length + s.descriptors.length +
    s.authority.length

/-- Compiled `extend` (`lp_fvapi_Fvapi_Store_extend`): the root list = 8 `mapTR` loops (each
`LogicalRef` ≤ 3 fields) joined by 7 `appendTR` calls (charged as copies, though each joined
prefix is exclusive); 9 state-list copies (`appendTR` even of `[]`; the state is shared on every
batch path); deliveries tagged by a second `mapTR` (`Prod`); one authority `Event` (5 fields) +
its singleton cell; counters (5) + State (13) charged as fresh (reused only when exclusive). -/
def extendCost (s : State) (audits : List Audit) (origins : List Origin) (rows : List Row)
    (entries : List Entry) (answers : List Answer) (admissions : List (EntryId × Value))
    (deliveries : List Value) (descriptors : List AnyRecordRef) : Charge :=
  let families := [audits.length, origins.length, rows.length, entries.length, answers.length,
    admissions.length, deliveries.length, descriptors.length]
  let roots := sum (families.map fun n => mapTR n (ctor 3)) + joinPrefixes families 0
  let copies := sum ([s.entries.length, s.origins.length, s.revisions.length, s.audits.length,
    s.answers.length, s.admissions.length, s.deliveries.length, s.descriptors.length,
    s.authority.length].map append)
  roots + copies + mapTR deliveries.length (ctor 2) + ctor 5 + cell + ctor 5 + ctor 13

end Fvapi.Store.Cost
