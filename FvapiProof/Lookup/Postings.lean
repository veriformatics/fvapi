import Fvapi.Store.Discovery
import FvapiProof.Store.K2Parts

/-! The postings of a key (contract `docs/contracts/U5-lookup.md` L11): what `IndexChunks.named`
finds in the ordered parts = every item of the index that stands under the key, in the index's
order. -/
namespace FvapiProof.Lookup

open Std Fvapi.Store FvapiProof.Store.K2Tree FvapiProof.Store.K2Parts

theorem collect_toList (key : String) : ∀ (items : List IndexItem) (found : Array EntryId),
    (collect key found items).toList = found.toList ++ items.filterMap (posting key) := by
  intro items
  induction items with
  | nil => simp [collect]
  | cons item rest ih =>
    intro found
    have step : collect key found (item :: rest) = collect key (match posting key item with
      | some entry => found.push entry
      | none => found) rest := rfl
    rw [step, ih]
    cases equal : posting key item <;> simp [equal]

theorem posting_key {key : String} {item : IndexItem} {entry : EntryId}
    (found : posting key item = some entry) :
    indexKey item = .text key :: entryKey entry := by
  cases item <;> simp only [posting, reduceCtorEq] at found <;> split at found <;>
    simp_all [indexKey]

theorem below_posting {key : String} {items : List IndexItem}
    (below : ∀ x ∈ items, keyCompare (indexKey x) [.text key] = .lt) :
    items.filterMap (posting key) = [] := by
  refine List.filterMap_eq_nil_iff.mpr fun x member => ?_
  cases found : posting key x with
  | none => rfl
  | some entry =>
    have less := below x member
    rw [posting_key found] at less
    simp [keyCompare, List.compareLex, atomCompare, entryKey] at less

/-- Behind a key that stands beyond `key` + does not begin with it, no key begins with it. -/
theorem beyond {key : String} {bound k : List KeyAtom} (above : keyCompare bound [.text key] = .gt)
    (other : ∀ rest, bound ≠ .text key :: rest) (later : keyCompare k bound ≠ .lt) :
    ∀ rest, k ≠ .text key :: rest := by
  rintro rest rfl
  cases bound with
  | nil => simp [keyCompare, List.compareLex] at above
  | cons a as =>
    simp only [keyCompare, List.compareLex] at above later
    cases first : atomCompare a (.text key) with
    | lt => simp [first] at above
    | eq =>
      have : a = .text key := LawfulEqCmp.eq_of_compare first
      exact other as (by rw [this])
    | gt =>
      have : atomCompare (.text key) a = .lt := by
        rw [OrientedCmp.eq_swap (cmp := atomCompare), first]
        rfl
      simp [this] at later

theorem beyond_posting {key : String} {bound : List KeyAtom} {items : List IndexItem}
    (above : keyCompare bound [.text key] = .gt) (other : ∀ rest, bound ≠ .text key :: rest)
    (later : ∀ x ∈ items, keyCompare (indexKey x) bound ≠ .lt) :
    items.filterMap (posting key) = [] := by
  refine List.filterMap_eq_nil_iff.mpr fun x member => ?_
  cases found : posting key x with
  | none => rfl
  | some entry => exact absurd (posting_key found) (beyond above other (later x member) _)

/-- The next part = the first one behind. -/
theorem next_part {c : IndexChunks} {pre suf : Entries IndexPart} {bound : List KeyAtom}
    {part : IndexPart} (split : c.parts.toList = pre ++ (bound, part) :: suf) :
    c.parts.getEntryGT? bound = suf.head? := by
  have asc : Ascending c.parts.toList := TreeMap.ordered_keys_toList
  rw [getEntryGT?_eq_find, split, List.find?_append]
  rw [split] at asc
  have parts := List.pairwise_append.mp asc
  have before : pre.find? (fun e => (keyCompare e.1 bound).isGT) = none := by
    refine List.find?_eq_none.mpr fun e member => ?_
    rw [parts.2.2 e member (bound, part) (by simp)]
    decide
  have self : keyCompare bound bound = .eq := ReflCmp.compare_self
  rw [before, Option.none_or, List.find?_cons]
  simp only [self]
  cases suf with
  | nil => rfl
  | cons e rest =>
    have less := (List.pairwise_cons.mp parts.2.1).1 e (by simp)
    have more : keyCompare e.1 bound = .gt := by
      rw [OrientedCmp.eq_swap (cmp := keyCompare), less]
      rfl
    simp [more]

theorem behind_exact {c : IndexChunks} (shape : Layout c) (key : String) :
    ∀ (suf pre : Entries IndexPart) (bound : List KeyAtom) (part : IndexPart) (fuel : Nat)
      (found : Array EntryId), c.parts.toList = pre ++ (bound, part) :: suf →
      (∀ e ∈ suf, keyCompare e.1 [.text key] = .gt) → suf.length ≤ fuel →
      (c.behind key fuel bound found).toList =
        found.toList ++ (suf.flatMap fun e => e.2.items).filterMap (posting key) := by
  intro suf
  induction suf with
  | nil =>
    intro pre bound part fuel found split _ _
    cases fuel with
    | zero => simp [IndexChunks.behind]
    | succ fuel => simp [IndexChunks.behind, next_part split]
  | cons e rest ih =>
    intro pre bound part fuel found split above room
    obtain ⟨next, following⟩ := e
    cases fuel with
    | zero => simp at room
    | succ fuel =>
      obtain ⟨y, ys, itemsIs, boundIs⟩ :=
        canonical_tail shape.bounds split (Or.inr trivial) (next, following) (by simp)
      dsimp only at itemsIs boundIs
      have aboveNext : keyCompare next [.text key] = .gt := above (next, following) (by simp)
      have later : ∀ x ∈ ((next, following) :: rest).flatMap fun e => e.2.items,
          keyCompare (indexKey x) next ≠ .lt := by
        intro x member
        rw [boundIs]
        have asc := shape.ascending
        rw [flatten_split split] at asc
        have asc := (List.pairwise_append.mp asc).2.1
        simp only [List.flatMap_cons, itemsIs] at asc member
        rcases List.mem_cons.mp member with rfl | inside
        · rw [ReflCmp.compare_self (cmp := keyCompare)]
          decide
        · rw [OrientedCmp.eq_swap (cmp := keyCompare), (List.pairwise_cons.mp asc).1 x inside]
          decide
      unfold IndexChunks.behind
      rw [next_part split, List.head?_cons]
      split
      · rename_i text more part' equal
        simp only [Option.some.injEq, Prod.mk.injEq] at equal
        obtain ⟨nextIs, rfl⟩ := equal
        subst nextIs
        split
        · rename_i same
          rw [ih (pre ++ [(bound, part)]) _ following fuel _ (by simp [split])
            (fun e member => above e (by simp [member])) (by simpa using room),
            collect_toList, List.flatMap_cons, List.filterMap_append, List.append_assoc]
        · rename_i other
          rw [beyond_posting aboveNext (fun rest equal => other (by
            simp only [List.cons.injEq, KeyAtom.text.injEq] at equal
            simp [equal.1])) later, List.append_nil]
      · rename_i other
        rw [beyond_posting aboveNext (fun rest equal => other key rest following (by
          rw [equal])) later, List.append_nil]

/-- L11: exactly the items that stand under the key. -/
theorem named_exact {c : IndexChunks} (shape : Layout c) (key : String) :
    (c.named key).toList = c.flatten.filterMap (posting key) := by
  unfold IndexChunks.named
  cases found : c.parts.getEntryLE? [.text key] with
  | none => simp [IndexChunks.flatten, empty_of_none shape found]
  | some e =>
    obtain ⟨bound, part⟩ := e
    obtain ⟨pre, suf, split, atOrBelow, after⟩ := locate found
    dsimp only
    rw [behind_exact shape key suf pre bound part _ _ split after (by
        have := congrArg List.length split
        rw [TreeMap.length_toList] at this
        simp only [List.length_append, List.length_cons] at this
        omega), collect_toList, flatten_split split, List.filterMap_append, List.filterMap_append,
      below_posting (pre_below shape split atOrBelow)]

end FvapiProof.Lookup
