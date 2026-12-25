import Fvapi.Store.ObserveWindow
import Fvapi.Store.ModelTables

/-! Store walks SW-N26b: the lazy window (`ObserveWindow.window`) = the summary of the first `p`
rows of the table's entries + its rows `[p, p + k)` (`window_eq`). -/

namespace FvapiProof.Store.N26Window

open Fvapi.Store Fvapi.Store.ObserveWindow

/-- The table's rows: each key's bucket in list order, keys ascending. -/
def rows {β : Type} (m : Std.TreeMap Nat (List (β × Nat)) compare) : List (Nat × β) :=
  m.toList.flatMap fun kv => kv.2.map fun e => (kv.1, e.1)

/-- A fold from an absorbing state stays there. -/
theorem foldl_absorb {α β : Type} (g : β → α → β) (stop : β → Prop)
    (absorb : ∀ b x, stop b → g b x = b) : ∀ (l : List α) (b : β), stop b → l.foldl g b = b
  | [], _, _ => rfl
  | x :: l, b, hb => by
    rw [List.foldl_cons, absorb b x hb]
    exact foldl_absorb g stop absorb l b hb

/-- A `forIn` in `Id` that stops once its state is absorbing = the full fold. -/
theorem forIn_stop {α β : Type} (g : β → α → β) (stop : β → Prop) [DecidablePred stop]
    (absorb : ∀ b x, stop b → g b x = b) (f : α → β → Id (ForInStep β))
    (hf : ∀ x b, f x b = if stop (g b x) then pure (.done (g b x)) else pure (.yield (g b x))) :
    ∀ (l : List α) (init : β), forIn l init f = pure (l.foldl g init)
  | [], _ => rfl
  | x :: l, init => by
    rw [List.forIn_cons, hf, List.foldl_cons]
    by_cases h : stop (g init x)
    · simp only [h, ↓reduceIte, pure_bind]
      rw [foldl_absorb g stop absorb l _ h]
    · simp only [h, ↓reduceIte, pure_bind]
      exact forIn_stop g stop absorb f hf l (g init x)

theorem rowStep_absorb {σ β : Type} (skip : σ → β → σ) (p k key : Nat) (v : β) (st : St σ β)
    (full : p + k ≤ st.seen) : rowStep skip p k key v st = st := by
  unfold rowStep
  have h1 : ¬ st.seen < p := by omega
  have h2 : ¬ st.seen < p + k := by omega
  simp only [h1, h2, ↓reduceIte]

/-- The row fold from any state: `i` rows skipped into the summary, then `j` rows kept. -/
theorem fold_rows {σ β : Type} (skip : σ → β → σ) (p k : Nat) :
    ∀ (rs : List (Nat × β)) (st : St σ β),
    rs.foldl (fun st r => rowStep skip p k r.1 r.2 st) st =
      let i := min rs.length (p - st.seen)
      let j := min (rs.length - i) (p + k - max st.seen p)
      ⟨st.seen + i + j, (rs.take i).foldl (fun a r => skip a r.2) st.summary,
        ((rs.drop i).take j).reverse ++ st.kept⟩
  | [], st => by simp
  | r :: rs, st => by
    rw [List.foldl_cons]
    by_cases h1 : st.seen < p
    · have e : rowStep skip p k r.1 r.2 st = ⟨st.seen + 1, skip st.summary r.2, st.kept⟩ := by
        simp [rowStep, h1]
      rw [e, fold_rows skip p k rs]
      have hi : min (rs.length + 1) (p - st.seen) = min rs.length (p - (st.seen + 1)) + 1 := by
        omega
      simp only [List.length_cons, hi, List.take_succ_cons, List.foldl_cons, List.drop_succ_cons]
      have hj : max (st.seen + 1) p = max st.seen p := by omega
      have hl : rs.length + 1 - (min rs.length (p - (st.seen + 1)) + 1) =
          rs.length - min rs.length (p - (st.seen + 1)) := by omega
      simp only [hj, hl]
      congr 1
      omega
    · by_cases h2 : st.seen < p + k
      · have e : rowStep skip p k r.1 r.2 st = ⟨st.seen + 1, st.summary, r :: st.kept⟩ := by
          simp [rowStep, h1, h2]
        rw [e, fold_rows skip p k rs]
        have hi : min (rs.length + 1) (p - st.seen) = 0 := by omega
        have hi' : min rs.length (p - (st.seen + 1)) = 0 := by omega
        simp only [List.length_cons, hi, hi', List.take_zero, List.foldl_nil, List.drop_zero,
          Nat.sub_zero, Nat.add_zero]
        have hj : min (rs.length + 1) (p + k - max st.seen p) =
            min rs.length (p + k - max (st.seen + 1) p) + 1 := by omega
        rw [hj, List.take_succ_cons, List.reverse_cons, List.append_assoc]
        simp only [List.singleton_append]
        congr 1
        omega
      · rw [rowStep_absorb skip p k r.1 r.2 st (by omega), fold_rows skip p k rs]
        have hi : min (rs.length + 1) (p - st.seen) = 0 := by omega
        have hi' : min rs.length (p - st.seen) = 0 := by omega
        have hj : min (rs.length + 1 - 0) (p + k - max st.seen p) = 0 := by omega
        have hj' : min (rs.length - 0) (p + k - max st.seen p) = 0 := by omega
        simp only [List.length_cons, hi, hi', hj, hj', List.take_zero, List.foldl_nil,
          List.drop_zero,
          List.reverse_nil, List.nil_append, Nat.add_zero]

theorem take_min {α : Type} (l : List α) (n : Nat) : l.take (min l.length n) = l.take n := by
  by_cases h : n ≤ l.length
  · rw [Nat.min_eq_right h]
  · rw [Nat.min_eq_left (by omega), List.take_length, List.take_of_length_le (by omega)]

theorem drop_min {α : Type} (l : List α) (n : Nat) : l.drop (min l.length n) = l.drop n := by
  by_cases h : n ≤ l.length
  · rw [Nat.min_eq_right h]
  · rw [Nat.min_eq_left (by omega), List.drop_length, List.drop_of_length_le (by omega)]

/-- The lazy window = the summary of the first `p` rows + rows `[p, p + k)`. -/
theorem window_eq {σ β : Type} (m : Std.TreeMap Nat (List (β × Nat)) compare) (skip : σ → β → σ)
    (s : σ) (p k : Nat) :
    window m skip s p k =
      (((rows m).take p).foldl (fun a r => skip a r.2) s, ((rows m).drop p).take k) := by
  unfold window
  simp only [Id.run, Std.TreeMap.forIn_eq_forIn_toList]
  have key := forIn_stop (fun b x => x.snd.foldl (fun st e => rowStep skip p k x.fst e.fst st) b)
    (fun st => p + k ≤ st.seen)
    (fun b x hb => foldl_absorb _ (fun st => p + k ≤ st.seen)
      (fun b' e hb' => rowStep_absorb skip p k x.fst e.fst b' hb') x.snd b hb)
    (fun x b => if p + k ≤ (List.foldl (fun st e => rowStep skip p k x.fst e.fst st) b x.snd).seen
      then pure (ForInStep.done (List.foldl (fun st e => rowStep skip p k x.fst e.fst st) b x.snd))
      else
        pure (ForInStep.yield (List.foldl (fun st e => rowStep skip p k x.fst e.fst st) b x.snd)))
    (fun _ _ => rfl) m.toList ⟨0, s, []⟩
  rw [key]
  simp only [pure_bind]
  have flat : ∀ (l : List (Nat × List (β × Nat))) (st : St σ β),
      l.foldl (fun b x => x.snd.foldl (fun st e => rowStep skip p k x.fst e.fst st) b) st =
        (l.flatMap fun kv => kv.2.map fun e => (kv.1, e.1)).foldl
          (fun st r => rowStep skip p k r.1 r.2 st) st := by
    intro l
    induction l with
    | nil => intro st; rfl
    | cons x l ih =>
      intro st
      rw [List.foldl_cons, List.flatMap_cons, List.foldl_append, ih, List.foldl_map]
  rw [flat, ← rows, fold_rows skip p k (rows m) ⟨0, s, []⟩]
  have e1 : max 0 p = p := Nat.max_eq_right (Nat.zero_le p)
  have e2 : (rows m).length - min (rows m).length p = ((rows m).drop p).length := by
    rw [List.length_drop]
    omega
  simp only [Nat.sub_zero, List.append_nil, List.reverse_reverse, e1, Nat.add_sub_cancel_left, e2,
    take_min, drop_min]
  rfl

/-- A flat read's items: each entry's items (`part key x s 0 (size key x)`), `s` = the index of
its first item. -/
def flatAll {κ X γ : Type} (size : κ → X → Nat) (part : κ → X → Nat → Nat → Nat → List γ) :
    Nat → List (κ × X) → List γ
  | _, [] => []
  | s, kx :: l => part kx.1 kx.2 s 0 (size kx.1 kx.2) ++ flatAll size part (s + size kx.1 kx.2) l

/-- `part` slices its entry's items: `size` items in all, `[a, b)` = that slice of them. -/
structure Slices {κ X γ : Type} (size : κ → X → Nat)
    (part : κ → X → Nat → Nat → Nat → List γ) : Prop where
  length : ∀ key x s, (part key x s 0 (size key x)).length = size key x
  slice : ∀ key x s a b, a ≤ b → b ≤ size key x →
    part key x s a b = ((part key x s 0 (size key x)).drop a).take (b - a)

theorem flatStep_absorb {κ X γ : Type} (size : κ → X → Nat)
    (part : κ → X → Nat → Nat → Nat → List γ) (p k : Nat) (st : Nat × Array γ) (key : κ)
    (x : X) (full : p + k ≤ st.1) : flatStep size part p k st key x = st := by
  unfold flatStep
  simp only [full, ↓reduceIte]

theorem take_congr {α : Type} (l : List α) {a b : Nat} (h : min l.length a = min l.length b) :
    l.take a = l.take b := by
  rw [← take_min l a, ← take_min l b, h]

/-- The flat fold from any state: the state's items, then the read's items in `[p, p + k)` past
its count. -/
theorem fold_flat {κ X γ : Type} {size : κ → X → Nat}
    {part : κ → X → Nat → Nat → Nat → List γ} (law : Slices size part) (p k : Nat) :
    ∀ (l : List (κ × X)) (s : Nat) (out : Array γ),
    (l.foldl (fun st kx => flatStep size part p k st kx.1 kx.2) (s, out)).2.toList =
      out.toList ++ ((flatAll size part s l).drop (p - s)).take (p + k - max s p)
  | [], s, out => by simp [flatAll]
  | kx :: l, s, out => by
    rw [List.foldl_cons]
    by_cases h0 : p + k ≤ s
    · rw [flatStep_absorb size part p k (s, out) kx.1 kx.2 h0, fold_flat law p k l s out]
      have e1 : p + k - max s p = 0 := by omega
      simp only [e1, List.take_zero]
    · by_cases h1 : s + size kx.1 kx.2 ≤ p
      · have e : flatStep size part p k (s, out) kx.1 kx.2 = (s + size kx.1 kx.2, out) := by
          simp [flatStep, h0, h1]
        rw [e, fold_flat law p k l]
        simp only [flatAll]
        rw [List.drop_append, List.drop_eq_nil_of_le (as := part kx.1 kx.2 s 0 (size kx.1 kx.2))
          (by rw [law.length]; omega), List.nil_append, law.length]
        have e1 : max (s + size kx.1 kx.2) p = max s p := by omega
        have e2 : p - s - size kx.1 kx.2 = p - (s + size kx.1 kx.2) := by omega
        rw [e1, e2]
      · have e : flatStep size part p k (s, out) kx.1 kx.2 = (s + size kx.1 kx.2,
            out ++ part kx.1 kx.2 s (p - s) (min (size kx.1 kx.2) (p + k - s))) := by
          simp [flatStep, h0, h1]
        rw [e, fold_flat law p k l, law.slice kx.1 kx.2 s (p - s)
          (min (size kx.1 kx.2) (p + k - s)) (by omega) (by omega)]
        simp only [flatAll, Array.toList_appendList, List.append_assoc]
        congr 1
        rw [List.drop_append_of_le_length (by rw [law.length]; omega), List.take_append,
          List.length_drop, law.length]
        have e1 : p - (s + size kx.1 kx.2) = 0 := by omega
        have e2 : max (s + size kx.1 kx.2) p = s + size kx.1 kx.2 := by omega
        rw [e1, e2, List.drop_zero]
        congr 1
        · apply take_congr
          rw [List.length_drop, law.length]
          omega
        · congr 1
          omega

/-- The flat window = the read's items `[p, p + k)`. -/
theorem flat_eq {κ X γ : Type} {size : κ → X → Nat}
    {part : κ → X → Nat → Nat → Nat → List γ} (law : Slices size part)
    {cmp : κ → κ → Ordering} (m : Std.TreeMap κ X cmp) (p k : Nat) :
    flat m size part p k = ((flatAll size part 0 m.toList).drop p).take k := by
  unfold flat
  simp only [Id.run, Std.TreeMap.forIn_eq_forIn_toList]
  have key := forIn_stop (fun b (x : κ × X) => flatStep size part p k b x.fst x.snd)
    (fun st => p + k ≤ st.1)
    (fun b x hb => flatStep_absorb size part p k b x.fst x.snd hb)
    (fun x b => if p + k ≤ (flatStep size part p k b x.fst x.snd).1
      then pure (ForInStep.done (flatStep size part p k b x.fst x.snd))
      else pure (ForInStep.yield (flatStep size part p k b x.fst x.snd)))
    (fun _ _ => rfl) m.toList (0, #[])
  rw [key]
  simp only [pure_bind]
  rw [fold_flat law p k m.toList 0 #[]]
  simp
  rfl

/-- The list window = the read's items `[p, p + k)`. -/
theorem flatL_eq {κ X γ : Type} {size : κ → X → Nat}
    {part : κ → X → Nat → Nat → Nat → List γ} (law : Slices size part) (l : List (κ × X))
    (p k : Nat) : flatL l size part p k = ((flatAll size part 0 l).drop p).take k := by
  unfold flatL
  rw [fold_flat law p k l 0 #[]]
  simp

theorem idxValues_length {α γ : Type} (f : Nat → α → γ) : ∀ (j : Nat) (l : List α),
    (idxValues f j l).length = l.length
  | _, [] => rfl
  | j, _ :: l => by simp only [idxValues, List.length_cons, idxValues_length f (j + 1) l]

theorem idxValues_drop {α γ : Type} (f : Nat → α → γ) : ∀ (j d : Nat) (l : List α),
    (idxValues f j l).drop d = idxValues f (j + d) (l.drop d)
  | j, 0, l => by simp
  | j, d + 1, [] => by simp [idxValues]
  | j, d + 1, e :: l => by
    simp only [idxValues, List.drop_succ_cons]
    rw [idxValues_drop f (j + 1) d l]
    simp only [Nat.add_right_comm, Nat.add_assoc]

theorem idxValues_take {α γ : Type} (f : Nat → α → γ) : ∀ (j m : Nat) (l : List α),
    (idxValues f j l).take m = idxValues f j (l.take m)
  | j, 0, l => by simp [idxValues]
  | j, m + 1, [] => by simp [idxValues]
  | j, m + 1, e :: l => by
    simp only [idxValues, List.take_succ_cons]
    rw [idxValues_take f (j + 1) m l]

theorem idxValues_append {α γ : Type} (f : Nat → α → γ) : ∀ (j : Nat) (l₁ l₂ : List α),
    idxValues f j (l₁ ++ l₂) = idxValues f j l₁ ++ idxValues f (j + l₁.length) l₂
  | j, [], l₂ => by simp [idxValues]
  | j, e :: l₁, l₂ => by
    simp only [List.cons_append, idxValues, List.length_cons, idxValues_append f (j + 1) l₁ l₂]
    simp [Nat.add_assoc, Nat.add_comm 1]

theorem idxValues_const {α γ : Type} (f : Nat → α → γ) (g : α → γ) (h : ∀ j e, f j e = g e) :
    ∀ (j : Nat) (l : List α), idxValues f j l = l.map g
  | _, [] => rfl
  | j, e :: l => by simp only [idxValues, List.map_cons, h, idxValues_const f g h (j + 1) l]

/-- One item per list-bucket entry: `entryPart` slices. -/
theorem entrySlices {κ α γ : Type} (g : κ → α → Nat → γ) :
    Slices (entryCount (κ := κ) (α := α)) (entryPart g) where
  length key l s := by
    simp only [entryCount, entryPart, idxValues_length, List.drop_zero, Nat.sub_zero,
      List.length_take, Nat.min_self]
  slice key l s a b hab hb := by
    simp only [entryCount, entryPart, List.drop_zero, Nat.sub_zero, List.take_length, Nat.add_zero,
      idxValues_drop, idxValues_take]

/-- A read of list buckets, one item per entry = the items over the flattened entries. -/
theorem entry_flatAll {κ α γ : Type} (g : κ → α → Nat → γ) : ∀ (s : Nat) (l : List (κ × List α)),
    flatAll entryCount (entryPart g) s l =
      idxValues (fun j ke => g ke.1 ke.2 j) s (l.flatMap fun kv => kv.2.map fun e => (kv.1, e))
  | _, [] => rfl
  | s, kv :: l => by
    simp only [flatAll, entryCount, entryPart, List.flatMap_cons, idxValues_append, List.length_map,
      List.drop_zero, Nat.sub_zero, List.take_length, Nat.add_zero, entry_flatAll g _ l]
    congr 1
    induction kv.2 generalizing s with
    | nil => rfl
    | cons e es ih => simp only [idxValues, List.map_cons, ih (s + 1)]

theorem idxValues_zipIdx {α γ : Type} (f : Nat → α → γ) : ∀ (j : Nat) (l : List α),
    idxValues f j l = (l.zipIdx j).map fun e => f e.2 e.1
  | _, [] => rfl
  | j, e :: l => by
    simp only [idxValues, List.zipIdx_cons, List.map_cons, idxValues_zipIdx f (j + 1) l]

/-- A part that reads a sub-table of its entry: it slices when each entry's size = its sub-read's
item count. -/
theorem nested_slices {κ X κ' Y γ : Type} {cmp' : κ' → κ' → Ordering}
    (sub : X → Std.TreeMap κ' Y cmp') {isize : κ' → Y → Nat}
    {ipart : κ → κ' → Y → Nat → Nat → Nat → List γ} (ilaw : ∀ key, Slices isize (ipart key))
    {size : κ → X → Nat}
    (hsize : ∀ key x, size key x = (flatAll isize (ipart key) 0 (sub x).toList).length) :
    Slices size (fun key x (_ : Nat) a b => flat (sub x) isize (ipart key) a (b - a)) where
  length key x s := by
    simp only [flat_eq (ilaw key), List.drop_zero, Nat.sub_zero, List.length_take, hsize,
      Nat.min_self]
  slice key x s a b hab hb := by
    simp only [flat_eq (ilaw key), List.drop_zero, Nat.sub_zero]
    rw [hsize, List.take_length]

/-- The same over a materialized sub-list. -/
theorem nestedL_slices {κ X κ' Y γ : Type} (sub : X → List (κ' × Y)) {isize : κ' → Y → Nat}
    {ipart : κ → κ' → Y → Nat → Nat → Nat → List γ} (ilaw : ∀ key, Slices isize (ipart key))
    {size : κ → X → Nat}
    (hsize : ∀ key x, size key x = (flatAll isize (ipart key) 0 (sub x)).length) :
    Slices size (fun key x (_ : Nat) a b => flatL (sub x) isize (ipart key) a (b - a)) where
  length key x s := by
    simp only [flatL_eq (ilaw key), List.drop_zero, Nat.sub_zero, List.length_take, hsize,
      Nat.min_self]
  slice key x s a b hab hb := by
    simp only [flatL_eq (ilaw key), List.drop_zero, Nat.sub_zero]
    rw [hsize, List.take_length]

/-- A nested part's whole entry = its sub-read's items. -/
theorem nested_full {κ' Y γ : Type} {cmp' : κ' → κ' → Ordering} (m : Std.TreeMap κ' Y cmp')
    {isize : κ' → Y → Nat} {ipart : κ' → Y → Nat → Nat → Nat → List γ}
    (ilaw : Slices isize ipart) (n : Nat) (hn : n = (flatAll isize ipart 0 m.toList).length) :
    flat m isize ipart 0 (n - 0) = flatAll isize ipart 0 m.toList := by
  rw [flat_eq ilaw, List.drop_zero, Nat.sub_zero, hn, List.take_length]

theorem nestedL_full {κ' Y γ : Type} (l : List (κ' × Y)) {isize : κ' → Y → Nat}
    {ipart : κ' → Y → Nat → Nat → Nat → List γ} (ilaw : Slices isize ipart) (n : Nat)
    (hn : n = (flatAll isize ipart 0 l).length) :
    flatL l isize ipart 0 (n - 0) = flatAll isize ipart 0 l := by
  rw [flatL_eq ilaw, List.drop_zero, Nat.sub_zero, hn, List.take_length]

/-- A read's item count = the sum of its entries' sizes. -/
theorem flatAll_length {κ X γ : Type} {size : κ → X → Nat}
    {part : κ → X → Nat → Nat → Nat → List γ} (law : Slices size part) :
    ∀ (s : Nat) (l : List (κ × X)),
    (flatAll size part s l).length = (l.map fun kx => size kx.1 kx.2).sum
  | _, [] => rfl
  | s, kx :: l => by
    simp only [flatAll, List.length_append, law.length, flatAll_length law _ l, List.map_cons,
      List.sum_cons]

/-- A read over a table whose present buckets hold at most one entry, each entry's whole part
independent of its start = the entries' parts in order. -/
theorem head_flatAll {S γ : Type} (P : Nat → S × Nat → Prop) (size : Nat → List (S × Nat) → Nat)
    (part : Nat → List (S × Nat) → Nat → Nat → Nat → List γ) (g : (Nat × S) × Nat → List γ)
    (hnil : ∀ d s, part d [] s 0 (size d []) = [])
    (hone : ∀ d e s, P d e → part d [e] s 0 (size d [e]) = g ((d, e.1), e.2)) :
    ∀ (l : List (Nat × List (S × Nat))) (s : Nat), (∀ kv ∈ l, kv.2.length ≤ 1) →
    (∀ kv ∈ l, ∀ e ∈ kv.2, P kv.1 e) →
    flatAll size part s l = (l.flatMap fun kv => kv.2.map fun e => ((kv.1, e.1), e.2)).flatMap g
  | [], _, _, _ => rfl
  | kv :: l, s, single, each => by
    have rest := head_flatAll P size part g hnil hone l
    match kv, single kv List.mem_cons_self, each kv List.mem_cons_self with
    | (d, []), _, _ =>
      simp only [flatAll, hnil, List.nil_append, List.flatMap_cons, List.map_nil]
      exact rest _ (fun kv' h => single kv' (List.mem_cons_of_mem _ h))
        (fun kv' h => each kv' (List.mem_cons_of_mem _ h))
    | (d, [e]), _, pe =>
      simp only [flatAll, List.flatMap_cons, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.flatMap_cons]
      rw [hone d e s (pe e List.mem_cons_self)]
      congr 1
      exact rest _ (fun kv' h => single kv' (List.mem_cons_of_mem _ h))
        (fun kv' h => each kv' (List.mem_cons_of_mem _ h))
    | (d, _ :: _ :: _), h, _ => simp at h

/-- A read whose entries' whole parts ignore their start = the parts, concatenated. -/
theorem flatAll_indep {κ X γ : Type} (size : κ → X → Nat)
    (part : κ → X → Nat → Nat → Nat → List γ)
    (indep : ∀ key x s, part key x s 0 (size key x) = part key x 0 0 (size key x)) :
    ∀ (s : Nat) (l : List (κ × X)),
    flatAll size part s l = l.flatMap fun kx => part kx.1 kx.2 0 0 (size kx.1 kx.2)
  | _, [] => rfl
  | s, kx :: l => by
    simp only [flatAll, List.flatMap_cons, indep, flatAll_indep size part indep _ l]

/-- An entry expanding to the list `f key x` (one item per element): its part slices. -/
theorem listSlices {κ X α γ : Type} (f : κ → X → List α) (g : Nat → α → γ) :
    Slices (fun key x => (f key x).length)
      (fun key x s a b => idxValues g (s + a) (((f key x).drop a).take (b - a))) where
  length key x s := by
    simp only [idxValues_length, List.drop_zero, Nat.sub_zero, List.length_take, Nat.min_self]
  slice key x s a b hab hb := by
    simp only [List.drop_zero, Nat.sub_zero, List.take_length, Nat.add_zero, idxValues_drop,
      idxValues_take]

theorem list_flatAll {κ X α γ : Type} (f : κ → X → List α) (g : Nat → α → γ) :
    ∀ (s : Nat) (l : List (κ × X)),
    flatAll (fun key x => (f key x).length)
      (fun key x s a b => idxValues g (s + a) (((f key x).drop a).take (b - a))) s l =
      idxValues g s (l.flatMap fun kx => f kx.1 kx.2)
  | _, [] => rfl
  | s, kx :: l => by
    simp only [flatAll, List.flatMap_cons, idxValues_append, List.drop_zero, Nat.sub_zero,
      List.take_length, Nat.add_zero, list_flatAll f g _ l]

theorem idxValues_shift {α β γ : Type} (g : Nat → β → γ) (h : α → β) (c : Nat) :
    ∀ (j : Nat) (l : List α),
    idxValues (fun i x => g (c + i) (h x)) j l = idxValues g (c + j) (l.map h)
  | _, [] => rfl
  | j, x :: l => by
    simp only [idxValues, List.map_cons, idxValues_shift g h c (j + 1) l, Nat.add_assoc]

/-- A window over a concatenation = the first part's window, then the second's from where the
first ends. -/
theorem window_append {α : Type} (A B : List α) (p k : Nat) :
    ((A ++ B).drop p).take k =
      (A.drop p).take k ++ (B.drop (p - A.length)).take (k - ((A.drop p).take k).length) := by
  rw [List.drop_append, List.take_append, List.length_take]
  congr 2
  omega

theorem idxValues_offset {α γ : Type} (g : Nat → α → γ) (c : Nat) : ∀ (j : Nat) (l : List α),
    idxValues (fun i x => g (c + i) x) j l = idxValues g (c + j) l
  | _, [] => rfl
  | j, x :: l => by simp only [idxValues, idxValues_offset g c (j + 1) l, Nat.add_assoc]

/-- A counted read's items: each entry's items, `s` = the items before it, `c` = the count. -/
def flatAllC {κ X γ : Type} (size count : κ → X → Nat)
    (part : κ → X → Nat → Nat → Nat → Nat → List γ) : Nat → Nat → List (κ × X) → List γ
  | _, _, [] => []
  | s, c, kx :: l => part kx.1 kx.2 s c 0 (size kx.1 kx.2) ++
      flatAllC size count part (s + size kx.1 kx.2) (c + count kx.1 kx.2) l

/-- `part` slices its entry's items (any start + count). -/
structure SlicesC {κ X γ : Type} (size : κ → X → Nat)
    (part : κ → X → Nat → Nat → Nat → Nat → List γ) : Prop where
  length : ∀ key x s c, (part key x s c 0 (size key x)).length = size key x
  slice : ∀ key x s c a b, a ≤ b → b ≤ size key x →
    part key x s c a b = ((part key x s c 0 (size key x)).drop a).take (b - a)

theorem flatCStep_absorb {κ X γ : Type} (size count : κ → X → Nat)
    (part : κ → X → Nat → Nat → Nat → Nat → List γ) (p k : Nat) (st : Nat × Nat × Array γ)
    (key : κ) (x : X) (full : p + k ≤ st.1) : flatCStep size count part p k st key x = st := by
  unfold flatCStep
  simp only [full, ↓reduceIte]

theorem fold_flatC {κ X γ : Type} {size count : κ → X → Nat}
    {part : κ → X → Nat → Nat → Nat → Nat → List γ} (law : SlicesC size part) (p k : Nat) :
    ∀ (l : List (κ × X)) (s c : Nat) (out : Array γ),
    (l.foldl (fun st kx => flatCStep size count part p k st kx.1 kx.2) (s, c, out)).2.2.toList =
      out.toList ++ ((flatAllC size count part s c l).drop (p - s)).take (p + k - max s p)
  | [], s, c, out => by simp [flatAllC]
  | kx :: l, s, c, out => by
    rw [List.foldl_cons]
    by_cases h0 : p + k ≤ s
    · rw [flatCStep_absorb size count part p k (s, c, out) kx.1 kx.2 h0,
        fold_flatC law p k l s c out]
      have e1 : p + k - max s p = 0 := by omega
      simp only [e1, List.take_zero]
    · by_cases h1 : s + size kx.1 kx.2 ≤ p
      · have e : flatCStep size count part p k (s, c, out) kx.1 kx.2 =
            (s + size kx.1 kx.2, c + count kx.1 kx.2, out) := by
          simp [flatCStep, h0, h1]
        rw [e, fold_flatC law p k l]
        simp only [flatAllC]
        rw [List.drop_append, List.drop_eq_nil_of_le (as := part kx.1 kx.2 s c 0 (size kx.1 kx.2))
          (by rw [law.length]; omega), List.nil_append, law.length]
        have e1 : max (s + size kx.1 kx.2) p = max s p := by omega
        have e2 : p - s - size kx.1 kx.2 = p - (s + size kx.1 kx.2) := by omega
        rw [e1, e2]
      · have e : flatCStep size count part p k (s, c, out) kx.1 kx.2 =
            (s + size kx.1 kx.2, c + count kx.1 kx.2,
              out ++ part kx.1 kx.2 s c (p - s) (min (size kx.1 kx.2) (p + k - s))) := by
          simp [flatCStep, h0, h1]
        rw [e, fold_flatC law p k l, law.slice kx.1 kx.2 s c (p - s)
          (min (size kx.1 kx.2) (p + k - s)) (by omega) (by omega)]
        simp only [flatAllC, Array.toList_appendList, List.append_assoc]
        congr 1
        rw [List.drop_append_of_le_length (by rw [law.length]; omega), List.take_append,
          List.length_drop, law.length]
        have e1 : p - (s + size kx.1 kx.2) = 0 := by omega
        have e2 : max (s + size kx.1 kx.2) p = s + size kx.1 kx.2 := by omega
        rw [e1, e2, List.drop_zero]
        congr 1
        · apply take_congr
          rw [List.length_drop, law.length]
          omega
        · congr 1
          omega

/-- The counted flat window = the read's items `[p, p + k)`. -/
theorem flatC_eq {κ X γ : Type} {size count : κ → X → Nat}
    {part : κ → X → Nat → Nat → Nat → Nat → List γ} (law : SlicesC size part)
    {cmp : κ → κ → Ordering} (m : Std.TreeMap κ X cmp) (p k : Nat) :
    flatC m size count part p k = ((flatAllC size count part 0 0 m.toList).drop p).take k := by
  unfold flatC
  simp only [Id.run, Std.TreeMap.forIn_eq_forIn_toList]
  have key := forIn_stop (fun b (x : κ × X) => flatCStep size count part p k b x.fst x.snd)
    (fun st => p + k ≤ st.1)
    (fun b x hb => flatCStep_absorb size count part p k b x.fst x.snd hb)
    (fun x b => if p + k ≤ (flatCStep size count part p k b x.fst x.snd).1
      then pure (ForInStep.done (flatCStep size count part p k b x.fst x.snd))
      else pure (ForInStep.yield (flatCStep size count part p k b x.fst x.snd)))
    (fun _ _ => rfl) m.toList (0, 0, #[])
  rw [key]
  simp only [pure_bind]
  rw [fold_flatC law p k m.toList 0 0 #[]]
  simp
  rfl

theorem flatCL_eq {κ X γ : Type} {size count : κ → X → Nat}
    {part : κ → X → Nat → Nat → Nat → Nat → List γ} (law : SlicesC size part)
    (l : List (κ × X)) (p k : Nat) :
    flatCL l size count part p k = ((flatAllC size count part 0 0 l).drop p).take k := by
  unfold flatCL
  rw [fold_flatC law p k l 0 0 #[]]
  simp

theorem flatAllC_length {κ X γ : Type} {size count : κ → X → Nat}
    {part : κ → X → Nat → Nat → Nat → Nat → List γ} (law : SlicesC size part) :
    ∀ (s c : Nat) (l : List (κ × X)),
    (flatAllC size count part s c l).length = (l.map fun kx => size kx.1 kx.2).sum
  | _, _, [] => rfl
  | s, c, kx :: l => by
    simp only [flatAllC, List.length_append, law.length, flatAllC_length law _ _ l, List.map_cons,
      List.sum_cons]

/-- A counted part that reads a sub-list of its entry (the sub-read's parts may depend on the
entry + its start + count): it slices when the entry's size = its sub-read's item count. -/
theorem nestedC_slices {κ X κ' Y γ : Type} (sub : κ → X → List (κ' × Y))
    {isize icount : κ' → Y → Nat}
    {ipart : κ → X → Nat → Nat → κ' → Y → Nat → Nat → Nat → Nat → List γ}
    (ilaw : ∀ key x s c, SlicesC isize (ipart key x s c)) {size : κ → X → Nat}
    (hsize : ∀ key x, size key x = ((sub key x).map fun kx => isize kx.1 kx.2).sum) :
    SlicesC size
      (fun key x s c a b => flatCL (sub key x) isize icount (ipart key x s c) a (b - a)) where
  length key x s c := by
    simp only [flatCL_eq (ilaw key x s c), List.drop_zero, Nat.sub_zero, List.length_take,
      flatAllC_length (ilaw key x s c), hsize, Nat.min_self]
  slice key x s c a b hab hb := by
    simp only [flatCL_eq (ilaw key x s c), List.drop_zero, Nat.sub_zero]
    rw [hsize, ← flatAllC_length (ilaw key x s c) 0 0 (sub key x), List.take_length]

theorem nestedC_full {κ' Y γ : Type} (l : List (κ' × Y)) {isize icount : κ' → Y → Nat}
    {ipart : κ' → Y → Nat → Nat → Nat → Nat → List γ} (ilaw : SlicesC isize ipart) (n : Nat)
    (hn : n = (l.map fun kx => isize kx.1 kx.2).sum) :
    flatCL l isize icount ipart 0 (n - 0) = flatAllC isize icount ipart 0 0 l := by
  rw [flatCL_eq ilaw, List.drop_zero, Nat.sub_zero, hn, ← flatAllC_length ilaw 0 0 l,
    List.take_length]

theorem foldl_size_sum {κ X : Type} (size : κ → X → Nat) : ∀ (l : List (κ × X)) (c : Nat),
    l.foldl (fun c kx => c + size kx.1 kx.2) c = c + (l.map fun kx => size kx.1 kx.2).sum
  | [], c => by simp
  | kx :: l, c => by
    rw [List.foldl_cons, foldl_size_sum size l, List.map_cons, List.sum_cons]
    omega

theorem tableTotal_eq {κ X : Type} {cmp : κ → κ → Ordering} (m : Std.TreeMap κ X cmp)
    (size : κ → X → Nat) :
    tableTotal m size = (m.toList.map fun kx => size kx.1 kx.2).sum := by
  unfold tableTotal
  rw [Std.TreeMap.foldl_eq_foldl_toList]
  exact (foldl_size_sum size m.toList 0).trans (Nat.zero_add _)

/-- A flat window's length: at most `k`, at most the items past `p`. -/
theorem flat_length {κ X γ : Type} {size : κ → X → Nat}
    {part : κ → X → Nat → Nat → Nat → List γ} (law : Slices size part)
    {cmp : κ → κ → Ordering} (m : Std.TreeMap κ X cmp) (p k : Nat) :
    (flat m size part p k).length = min k (tableTotal m size - p) := by
  rw [flat_eq law, List.length_take, List.length_drop, flatAll_length law, tableTotal_eq]

theorem flatC_length {κ X γ : Type} {size count : κ → X → Nat}
    {part : κ → X → Nat → Nat → Nat → Nat → List γ} (law : SlicesC size part)
    {cmp : κ → κ → Ordering} (m : Std.TreeMap κ X cmp) (p k : Nat) :
    (flatC m size count part p k).length = min k (tableTotal m size - p) := by
  rw [flatC_eq law, List.length_take, List.length_drop, flatAllC_length law, tableTotal_eq]

/-- A window that slices a list and whose length runs to a count: the count = the list's length. -/
theorem total_of_window {γ : Type} (window : Nat → Nat → List γ) (frozen : List γ) (total : Nat)
    (hw : ∀ p k, window p k = (frozen.drop p).take k)
    (hl : ∀ k, (window 0 k).length = min k total) : total = frozen.length := by
  have h1 := hl (total + frozen.length + 1)
  rw [hw, List.drop_zero, List.length_take] at h1
  omega

/-! ## SW-N26s c2b: a flat read's arms + the spine walk (`ObserveWindow.spineMeet`) -/

/-- A flat read's append arm for one entry at first item `s` (`[]` before or past the window). -/
def arm {κ X γ : Type} (size : κ → X → Nat) (part : κ → X → Nat → Nat → Nat → List γ)
    (p k s : Nat) (key : κ) (x : X) : List γ :=
  if p + k ≤ s then [] else if s + size key x ≤ p then [] else
    part key x s (p - s) (min (size key x) (p + k - s))

/-- Every entry's arm, first items = running sums from `s`. -/
def arms {κ X γ : Type} (size : κ → X → Nat) (part : κ → X → Nat → Nat → Nat → List γ)
    (p k : Nat) : Nat → List (κ × X) → List γ
  | _, [] => []
  | s, kx :: l => arm size part p k s kx.1 kx.2 ++ arms size part p k (s + size kx.1 kx.2) l

theorem arms_past {κ X γ : Type} (size : κ → X → Nat) (part : κ → X → Nat → Nat → Nat → List γ)
    (p k : Nat) : ∀ (l : List (κ × X)) (s : Nat), p + k ≤ s → arms size part p k s l = []
  | [], _, _ => rfl
  | kx :: l, s, h => by
    simp only [arms, arm, h, ↓reduceIte, List.nil_append]
    exact arms_past size part p k l _ (by omega)

/-- The flat fold from any state = the state's items + every entry's arm (no slice law). -/
theorem fold_arms {κ X γ : Type} (size : κ → X → Nat)
    (part : κ → X → Nat → Nat → Nat → List γ) (p k : Nat) :
    ∀ (l : List (κ × X)) (s : Nat) (out : Array γ),
    (l.foldl (fun st kx => flatStep size part p k st kx.1 kx.2) (s, out)).2.toList =
      out.toList ++ arms size part p k s l
  | [], s, out => by simp [arms]
  | kx :: l, s, out => by
    rw [List.foldl_cons]
    by_cases h0 : p + k ≤ s
    · rw [flatStep_absorb size part p k (s, out) kx.1 kx.2 h0, fold_arms size part p k l s out,
        arms_past size part p k l s h0, arms_past size part p k (kx :: l) s h0]
    · by_cases h1 : s + size kx.1 kx.2 ≤ p
      · have e : flatStep size part p k (s, out) kx.1 kx.2 = (s + size kx.1 kx.2, out) := by
          simp [flatStep, h0, h1]
        rw [e, fold_arms size part p k l]
        simp only [arms, arm, h0, h1, ↓reduceIte, List.nil_append]
      · have e : flatStep size part p k (s, out) kx.1 kx.2 = (s + size kx.1 kx.2,
            out ++ part kx.1 kx.2 s (p - s) (min (size kx.1 kx.2) (p + k - s))) := by
          simp [flatStep, h0, h1]
        rw [e, fold_arms size part p k l]
        simp only [arms, arm, h0, h1, ↓reduceIte, Array.toList_appendList, List.append_assoc]

/-- A list's flat window = every entry's arm. -/
theorem flatL_arms {κ X γ : Type} (l : List (κ × X)) (size : κ → X → Nat)
    (part : κ → X → Nat → Nat → Nat → List γ) (p k : Nat) :
    flatL l size part p k = arms size part p k 0 l := by
  unfold flatL
  rw [fold_arms size part p k l 0 #[]]
  simp

/-- The counted read's append arm (`c` = the count before the entry). -/
def armC {κ X γ : Type} (size : κ → X → Nat) (part : κ → X → Nat → Nat → Nat → Nat → List γ)
    (p k s c : Nat) (key : κ) (x : X) : List γ :=
  if p + k ≤ s then [] else if s + size key x ≤ p then [] else
    part key x s c (p - s) (min (size key x) (p + k - s))

/-- Every entry's counted arm. -/
def armsC {κ X γ : Type} (size count : κ → X → Nat)
    (part : κ → X → Nat → Nat → Nat → Nat → List γ) (p k : Nat) :
    Nat → Nat → List (κ × X) → List γ
  | _, _, [] => []
  | s, c, kx :: l => armC size part p k s c kx.1 kx.2 ++
      armsC size count part p k (s + size kx.1 kx.2) (c + count kx.1 kx.2) l

theorem armsC_past {κ X γ : Type} (size count : κ → X → Nat)
    (part : κ → X → Nat → Nat → Nat → Nat → List γ) (p k : Nat) :
    ∀ (l : List (κ × X)) (s c : Nat), p + k ≤ s → armsC size count part p k s c l = []
  | [], _, _, _ => rfl
  | kx :: l, s, c, h => by
    simp only [armsC, armC, h, ↓reduceIte, List.nil_append]
    exact armsC_past size count part p k l _ _ (by omega)

theorem fold_armsC {κ X γ : Type} (size count : κ → X → Nat)
    (part : κ → X → Nat → Nat → Nat → Nat → List γ) (p k : Nat) :
    ∀ (l : List (κ × X)) (s c : Nat) (out : Array γ),
    (l.foldl (fun st kx => flatCStep size count part p k st kx.1 kx.2) (s, c, out)).2.2.toList =
      out.toList ++ armsC size count part p k s c l
  | [], s, c, out => by simp [armsC]
  | kx :: l, s, c, out => by
    rw [List.foldl_cons]
    by_cases h0 : p + k ≤ s
    · rw [flatCStep_absorb size count part p k (s, c, out) kx.1 kx.2 h0,
        fold_armsC size count part p k l s c out, armsC_past size count part p k l s c h0,
        armsC_past size count part p k (kx :: l) s c h0]
    · by_cases h1 : s + size kx.1 kx.2 ≤ p
      · have e : flatCStep size count part p k (s, c, out) kx.1 kx.2 =
            (s + size kx.1 kx.2, c + count kx.1 kx.2, out) := by
          simp [flatCStep, h0, h1]
        rw [e, fold_armsC size count part p k l]
        simp only [armsC, armC, h0, h1, ↓reduceIte, List.nil_append]
      · have e : flatCStep size count part p k (s, c, out) kx.1 kx.2 =
            (s + size kx.1 kx.2, c + count kx.1 kx.2,
              out ++ part kx.1 kx.2 s c (p - s) (min (size kx.1 kx.2) (p + k - s))) := by
          simp [flatCStep, h0, h1]
        rw [e, fold_armsC size count part p k l]
        simp only [armsC, armC, h0, h1, ↓reduceIte, Array.toList_appendList, List.append_assoc]

/-- A list's counted flat window = every entry's counted arm. -/
theorem flatCL_armsC {κ X γ : Type} (l : List (κ × X)) (size count : κ → X → Nat)
    (part : κ → X → Nat → Nat → Nat → Nat → List γ) (p k : Nat) :
    flatCL l size count part p k = armsC size count part p k 0 0 l := by
  unfold flatCL
  rw [fold_armsC size count part p k l 0 0 #[]]
  simp

/-- A flat read with an empty window at the start reads nothing. -/
theorem flat_zero {κ X γ : Type} {cmp : κ → κ → Ordering} (m : Std.TreeMap κ X cmp)
    (size : κ → X → Nat) (part : κ → X → Nat → Nat → Nat → List γ) :
    flat m size part 0 0 = [] := by
  unfold flat
  simp only [Id.run, Std.TreeMap.forIn_eq_forIn_toList]
  have key := forIn_stop (fun b (x : κ × X) => flatStep size part 0 0 b x.fst x.snd)
    (fun st => 0 + 0 ≤ st.1)
    (fun b x hb => flatStep_absorb size part 0 0 b x.fst x.snd hb)
    (fun x b => if 0 + 0 ≤ (flatStep size part 0 0 b x.fst x.snd).1
      then pure (ForInStep.done (flatStep size part 0 0 b x.fst x.snd))
      else pure (ForInStep.yield (flatStep size part 0 0 b x.fst x.snd)))
    (fun _ _ => rfl) m.toList (0, #[])
  rw [key]
  simp only [pure_bind]
  rw [foldl_absorb (fun b (x : κ × X) => flatStep size part 0 0 b x.fst x.snd)
    (fun st : Nat × Array γ => 0 + 0 ≤ st.1)
    (fun b x hb => flatStep_absorb size part 0 0 b x.fst x.snd hb) m.toList (0, #[])
    (Nat.le_refl _)]
  rfl

/-- A list's items under `size`. -/
def sumOf {α : Type} (size : α → Nat) (l : List α) : Nat := (l.map size).sum

theorem foldl_sumOf {α : Type} (size : α → Nat) : ∀ (l : List α) (c : Nat),
    l.foldl (fun c x => c + size x) c = c + sumOf size l
  | [], c => by simp [sumOf]
  | x :: l, c => by
    rw [List.foldl_cons, foldl_sumOf size l]
    simp only [sumOf, List.map_cons, List.sum_cons]
    omega

/-- `l`'s entries with their indices from `j`. -/
def indexed {α : Type} : Nat → List α → List (Nat × α)
  | _, [] => []
  | j, x :: l => (j, x) :: indexed (j + 1) l

theorem zipIdx_swap {α : Type} : ∀ (l : List α) (j : Nat),
    (l.zipIdx j).map Prod.swap = indexed j l
  | [], _ => rfl
  | x :: l, j => by
    rw [List.zipIdx_cons, List.map_cons, zipIdx_swap l (j + 1)]
    rfl

/-- The chronological entries a window `[a, e)` reaches: non-empty, first-item index `< e`,
exclusive end `> a`; indices from `j`, first items from `s`. -/
def reached {α : Type} (size : α → Nat) (a e : Nat) : Nat → Nat → List α → List (Nat × Nat × α)
  | _, _, [] => []
  | j, s, x :: l =>
    (if s < e ∧ a < s + size x ∧ 0 < size x then [(j, s, x)] else []) ++
      reached size a e (j + 1) (s + size x) l

theorem reached_append {α : Type} (size : α → Nat) (a e : Nat) :
    ∀ (l₁ l₂ : List α) (j s : Nat), reached size a e j s (l₁ ++ l₂) =
      reached size a e j s l₁ ++ reached size a e (j + l₁.length) (s + sumOf size l₁) l₂
  | [], l₂, j, s => by simp [reached, sumOf]
  | x :: l₁, l₂, j, s => by
    simp only [List.cons_append, reached, reached_append size a e l₁ l₂ (j + 1) (s + size x),
      List.append_assoc, List.length_cons, sumOf, List.map_cons, List.sum_cons]
    rw [show j + 1 + l₁.length = j + (l₁.length + 1) by omega,
      show s + size x + (l₁.map size).sum = s + (size x + (l₁.map size).sum) by omega]

/-- Nothing reached once every entry ends at or before `a`. -/
theorem reached_before {α : Type} (size : α → Nat) (a e : Nat) :
    ∀ (l : List α) (j s : Nat), s + sumOf size l ≤ a → reached size a e j s l = []
  | [], _, _, _ => rfl
  | x :: l, j, s, h => by
    have h' : s + size x + sumOf size l ≤ a := by
      simp only [sumOf, List.map_cons, List.sum_cons] at h ⊢
      omega
    have hn : ¬ (s < e ∧ a < s + size x ∧ 0 < size x) := by omega
    simp only [reached, eq_false hn, ↓reduceIte, List.nil_append]
    exact reached_before size a e l (j + 1) (s + size x) h'

/-- Nothing reached from a first item at or past `e`. -/
theorem reached_past {α : Type} (size : α → Nat) (a e : Nat) :
    ∀ (l : List α) (j s : Nat), e ≤ s → reached size a e j s l = []
  | [], _, _, _ => rfl
  | x :: l, j, s, h => by
    have hn : ¬ (s < e ∧ a < s + size x ∧ 0 < size x) := by omega
    simp only [reached, eq_false hn, ↓reduceIte, List.nil_append]
    exact reached_past size a e l (j + 1) (s + size x) (by omega)

/-- The spine walk = the reached entries of the chronological history (the spine's reverse),
before the accumulator. -/
theorem spineMeet_eq {α : Type} (size : α → Nat) (a e : Nat) :
    ∀ (ys : List α) (acc : List (Nat × Nat × α)),
      spineMeet size a e ys ys.length (sumOf size ys) acc = reached size a e 0 0 ys.reverse ++ acc
  | [], acc => by simp [spineMeet, reached]
  | y :: ys, acc => by
    have hsum : sumOf size (y :: ys) = size y + sumOf size ys := by
      simp [sumOf]
    have hrev : sumOf size ys.reverse = sumOf size ys := by
      simp [sumOf, List.map_reverse, List.sum_reverse]
    rw [List.reverse_cons, reached_append, List.length_reverse, hrev]
    simp only [List.length_cons, spineMeet, Nat.add_sub_cancel]
    rw [hsum]
    by_cases h : size y + sumOf size ys ≤ a
    · simp only [h, ↓reduceIte]
      rw [reached_before size a e ys.reverse 0 0 (by rw [hrev]; omega)]
      have hn : ¬ (sumOf size ys < e ∧ a < sumOf size ys + size y ∧ 0 < size y) := by omega
      simp only [reached, Nat.zero_add, eq_false hn, ↓reduceIte, List.nil_append, List.append_nil]
    · simp only [h, ↓reduceIte]
      rw [show size y + sumOf size ys - size y = sumOf size ys by omega, spineMeet_eq size a e ys]
      by_cases hk : sumOf size ys < e ∧ 0 < size y
      · have hk' : sumOf size ys < e ∧ a < sumOf size ys + size y ∧ 0 < size y := by omega
        simp only [reached, Nat.zero_add, eq_true hk, eq_true hk', ↓reduceIte, List.append_nil,
          List.singleton_append, List.append_assoc]
      · have hk' : ¬ (sumOf size ys < e ∧ a < sumOf size ys + size y ∧ 0 < size y) := by omega
        simp only [reached, Nat.zero_add, eq_false hk, eq_false hk', ↓reduceIte, List.append_nil]

/-- At most `e − max s a + 1` entries reached. Each has positive width, first-item index `< e`
and exclusive end `> a`. When `a < e` it contains a window item; at `a = e` one straddling
entry can be kept, with an empty local slice. -/
theorem reached_length {α : Type} (size : α → Nat) (a e : Nat) :
    ∀ (l : List α) (j s : Nat), (reached size a e j s l).length ≤ e - max s a + 1
  | [], _, _ => by simp [reached]
  | x :: l, j, s => by
    have ih := reached_length size a e l (j + 1) (s + size x)
    simp only [reached, List.length_append]
    by_cases hc : s < e ∧ a < s + size x ∧ 0 < size x
    · simp only [eq_true hc, ↓reduceIte, List.length_singleton]
      by_cases hp : e ≤ s + size x
      · rw [reached_past size a e l (j + 1) (s + size x) hp, List.length_nil]
        omega
      · omega
    · simp only [eq_false hc, ↓reduceIte, List.length_nil, Nat.zero_add]
      omega

/-- The spine walk keeps at most `e − a + 1` entries, whatever the history (`a` = the window's
start, `e` its end). -/
theorem spineMeet_length {α : Type} (size : α → Nat) (a e : Nat) (ys : List α) :
    (spineMeet size a e ys ys.length (sumOf size ys) []).length ≤ e - a + 1 := by
  rw [spineMeet_eq, List.append_nil]
  have h := reached_length size a e ys.reverse 0 0
  rw [Nat.zero_max] at h
  exact h

/-- A history's spine walk (its cached size, its items by one fold), bounded the same way. -/
theorem spineMeet_hist_length {α : Type} (size : α → Nat) (a e : Nat) (h : Hist α) :
    (spineMeet size a e h.newest h.size (h.newest.foldl (fun c x => c + size x) 0) []).length ≤
      e - a + 1 := by
  rw [h.size_eq, foldl_sumOf, Nat.zero_add]
  exact spineMeet_length size a e h.newest

/-- A flat read's arms over indexed entries = the arms of the entries its window reaches, given
that an empty entry's `(0, 0)` call reads nothing. -/
theorem arms_reached {α γ : Type} (size : α → Nat) (part : Nat → α → Nat → Nat → Nat → List γ)
    (p k : Nat) (empty : ∀ j x s, size x = 0 → part j x s 0 0 = []) :
    ∀ (l : List α) (j s : Nat), arms (fun _ x => size x) part p k s (indexed j l) =
      (reached size p (p + k) j s l).flatMap
        fun t => part t.1 t.2.2 t.2.1 (p - t.2.1) (min (size t.2.2) (p + k - t.2.1))
  | [], _, _ => rfl
  | x :: l, j, s => by
    simp only [indexed, arms, reached, List.flatMap_append,
      arms_reached size part p k empty l (j + 1) (s + size x)]
    congr 1
    simp only [arm]
    by_cases h0 : p + k ≤ s
    · have hn : ¬ (s < p + k ∧ p < s + size x ∧ 0 < size x) := by omega
      simp only [h0, ↓reduceIte, eq_false hn, List.flatMap_nil]
    · by_cases h1 : s + size x ≤ p
      · have hn : ¬ (s < p + k ∧ p < s + size x ∧ 0 < size x) := by omega
        simp only [h0, h1, ↓reduceIte, eq_false hn, List.flatMap_nil]
      · by_cases h2 : 0 < size x
        · have hy : s < p + k ∧ p < s + size x ∧ 0 < size x := by omega
          simp only [h0, h1, ↓reduceIte, eq_true hy, List.flatMap_cons, List.flatMap_nil,
            List.append_nil]
        · have hn : ¬ (s < p + k ∧ p < s + size x ∧ 0 < size x) := by omega
          simp only [h0, h1, ↓reduceIte, eq_false hn, List.flatMap_nil]
          rw [show size x = 0 by omega, show p - s = 0 by omega, Nat.zero_min]
          exact empty j x s (by omega)

/-- The counted read's arms over unit-keyed entries (count 1 each) = the arms of the entries its
window reaches (`c` = the index), given that an empty entry's `(0, 0)` call reads nothing. -/
theorem armsC_reached {α γ : Type} (size : Unit → α → Nat)
    (part : Unit → α → Nat → Nat → Nat → Nat → List γ) (p k : Nat)
    (empty : ∀ x s c, size () x = 0 → part () x s c 0 0 = []) :
    ∀ (l : List α) (s c : Nat),
      armsC size (fun _ _ => 1) part p k s c (l.map fun x => ((), x)) =
        (reached (size ()) p (p + k) c s l).flatMap
          fun t => part () t.2.2 t.2.1 t.1 (p - t.2.1) (min (size () t.2.2) (p + k - t.2.1))
  | [], _, _ => rfl
  | x :: l, s, c => by
    simp only [List.map_cons, armsC, reached, List.flatMap_append,
      armsC_reached size part p k empty l (s + size () x) (c + 1)]
    congr 1
    simp only [armC]
    by_cases h0 : p + k ≤ s
    · have hn : ¬ (s < p + k ∧ p < s + size () x ∧ 0 < size () x) := by omega
      simp only [h0, ↓reduceIte, eq_false hn, List.flatMap_nil]
    · by_cases h1 : s + size () x ≤ p
      · have hn : ¬ (s < p + k ∧ p < s + size () x ∧ 0 < size () x) := by omega
        simp only [h0, h1, ↓reduceIte, eq_false hn, List.flatMap_nil]
      · by_cases h2 : 0 < size () x
        · have hy : s < p + k ∧ p < s + size () x ∧ 0 < size () x := by omega
          simp only [h0, h1, ↓reduceIte, eq_true hy, List.flatMap_cons, List.flatMap_nil,
            List.append_nil]
        · have hn : ¬ (s < p + k ∧ p < s + size () x ∧ 0 < size () x) := by omega
          simp only [h0, h1, ↓reduceIte, eq_false hn, List.flatMap_nil]
          rw [show size () x = 0 by omega, show p - s = 0 by omega, Nat.zero_min]
          exact empty x s c (by omega)

end FvapiProof.Store.N26Window
