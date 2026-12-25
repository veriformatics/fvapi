import Std.Data.TreeMap

/-! Store walks SW-N26b: a lazy window over a keyed table's rows (key order, then each key's list
order): the rows before `p` fold into a summary, the next `k` rows are kept, and the read stops
after the window is full (`FvapiProof.Store.N26Window.window_eq`: = the summary of the first `p`
rows + rows `[p, p + k)`). Work = every key visited (each key up to the one whose bucket fills
the window, empty buckets included; every key when it never fills) + every row of the visited
buckets (p + k + the rest of the last bucket) + whatever the visited entries' size and part
functions walk (a history, a file's bytes), never a copy of the table. -/

namespace Fvapi.Store.ObserveWindow

/-- A window read's state: rows seen, the skipped rows' summary, the kept rows (newest first). -/
structure St (σ β : Type) where
  seen : Nat
  summary : σ
  kept : List (Nat × β)

/-- One row: before `p` = folded into the summary; in `[p, p + k)` = kept; after = ignored. -/
@[inline] def rowStep {σ β : Type} (skip : σ → β → σ) (p k key : Nat) (v : β) (st : St σ β) :
    St σ β :=
  if st.seen < p then ⟨st.seen + 1, skip st.summary v, st.kept⟩
  else if st.seen < p + k then ⟨st.seen + 1, st.summary, (key, v) :: st.kept⟩
  else st

/-- The window over a keyed table: the summary of the rows before `p` + rows `[p, p + k)` in
order. -/
def window {σ β : Type} (m : Std.TreeMap Nat (List (β × Nat)) compare) (skip : σ → β → σ)
    (summary : σ) (p k : Nat) : σ × List (Nat × β) := Id.run do
  let mut st : St σ β := ⟨0, summary, []⟩
  for (key, bucket) in m do
    st := bucket.foldl (fun st e => rowStep skip p k key e.1 st) st
    if p + k ≤ st.seen then break
  return (st.summary, st.kept.reverse)

/-- One entry of a flat read: wholly before item `p` = skipped by count; its span past `p` and
starting before `p + k` = its items in `[p, p + k)` appended (none when `k = 0`; `part key x seen
a b` = its items `[a, b)`, `seen` = the index of its first item in the whole read); once `p + k`
items are seen = unchanged. -/
@[inline] def flatStep {κ X γ : Type} (size : κ → X → Nat)
    (part : κ → X → Nat → Nat → Nat → List γ) (p k : Nat) (st : Nat × Array γ) (key : κ)
    (x : X) : Nat × Array γ :=
  if p + k ≤ st.1 then st
  else if st.1 + size key x ≤ p then (st.1 + size key x, st.2)
  else (st.1 + size key x, st.2 ++ part key x st.1 (p - st.1) (min (size key x) (p + k - st.1)))

/-- A flat window over a keyed table whose entry at `key` expands to `size key x` items: the
items `[p, p + k)` in key order; entries before the window are skipped by count (their items never
built) and the read stops once the window is full (`FvapiProof.Store.N26Window.flat_eq`). -/
def flat {κ X γ : Type} {cmp : κ → κ → Ordering} (m : Std.TreeMap κ X cmp)
    (size : κ → X → Nat) (part : κ → X → Nat → Nat → Nat → List γ) (p k : Nat) : List γ :=
    Id.run do
  let mut st : Nat × Array γ := (0, #[])
  for (key, x) in m do
    st := flatStep size part p k st key x
    if p + k ≤ st.1 then break
  return st.2.toList

/-- The flat window over a materialized list of keyed entries (a counted source, e.g. a history's
chronological versions): the same read, no early stop. -/
def flatL {κ X γ : Type} (l : List (κ × X)) (size : κ → X → Nat)
    (part : κ → X → Nat → Nat → Nat → List γ) (p k : Nat) : List γ :=
  (l.foldl (fun st kx => flatStep size part p k st kx.1 kx.2) (0, #[])).2.toList

/-- `f j e` over a list, indices from `j`. -/
def idxValues {α γ : Type} (f : Nat → α → γ) : Nat → List α → List γ
  | _, [] => []
  | j, e :: l => f j e :: idxValues f (j + 1) l

/-- A list bucket's entry count. -/
def entryCount {κ α : Type} (_ : κ) (l : List α) : Nat := l.length

/-- A list bucket's items (one per entry: `g key e j`, `j` = its index in the read) at `[a, b)`;
`s` = the bucket's first index. -/
def entryPart {κ α γ : Type} (g : κ → α → Nat → γ) (key : κ) (l : List α) (s a b : Nat) :
    List γ :=
  idxValues (fun j e => g key e j) (s + a) ((l.drop a).take (b - a))

/-- One entry of a counted flat read: as `flatStep`, plus a running count (`count key x` per
entry, skipped entries included) handed to `part` (e.g. the files before an entry, for its file
ordinal). -/
@[inline] def flatCStep {κ X γ : Type} (size count : κ → X → Nat)
    (part : κ → X → Nat → Nat → Nat → Nat → List γ) (p k : Nat) (st : Nat × Nat × Array γ)
    (key : κ) (x : X) : Nat × Nat × Array γ :=
  if p + k ≤ st.1 then st
  else if st.1 + size key x ≤ p then (st.1 + size key x, st.2.1 + count key x, st.2.2)
  else (st.1 + size key x, st.2.1 + count key x,
    st.2.2 ++ part key x st.1 st.2.1 (p - st.1) (min (size key x) (p + k - st.1)))

/-- The counted flat window over a keyed table (`FvapiProof.Store.N26Window.flatC_eq`). -/
def flatC {κ X γ : Type} {cmp : κ → κ → Ordering} (m : Std.TreeMap κ X cmp)
    (size count : κ → X → Nat) (part : κ → X → Nat → Nat → Nat → Nat → List γ) (p k : Nat) :
    List γ := Id.run do
  let mut st : Nat × Nat × Array γ := (0, 0, #[])
  for (key, x) in m do
    st := flatCStep size count part p k st key x
    if p + k ≤ st.1 then break
  return st.2.2.toList

/-- The counted flat window over a materialized list. -/
def flatCL {κ X γ : Type} (l : List (κ × X)) (size count : κ → X → Nat)
    (part : κ → X → Nat → Nat → Nat → Nat → List γ) (p k : Nat) : List γ :=
  (l.foldl (fun st kx => flatCStep size count part p k st kx.1 kx.2) (0, 0, #[])).2.2.toList

/-- A keyed table's item count under `size` (one fold, no item built). -/
def tableTotal {κ X : Type} {cmp : κ → κ → Ordering} (m : Std.TreeMap κ X cmp)
    (size : κ → X → Nat) : Nat :=
  m.foldl (fun c k x => c + size k x) 0

/-- SW-N26s c2b: the entries of a newest-first spine that a flat read's window `[a, e)` reaches
(`flatL`'s append arm over the chronological entries; empty entries left out: they add no item),
oldest first, each with its chronological index + first item. A walk from the newest end with
remaining counts (`n` entries left, `total` = their items): entries after the window are skipped
by count and the walk stops at the first entry that ends at or before `a`; only the reached
entries are kept (at most `e − a + 1`: `FvapiProof.Store.N26Window.spineMeet_length`; at `a = e` an
entry straddling `a` is kept, its part reading the empty slice). -/
def spineMeet {α : Type} (size : α → Nat) (a e : Nat) :
    List α → Nat → Nat → List (Nat × Nat × α) → List (Nat × Nat × α)
  | [], _, _, acc => acc
  | x :: xs, n, total, acc =>
    if total ≤ a then acc
    else
      let w := size x
      let s := total - w
      spineMeet size a e xs (n - 1) s (if s < e ∧ 0 < w then (n - 1, s, x) :: acc else acc)

end Fvapi.Store.ObserveWindow
