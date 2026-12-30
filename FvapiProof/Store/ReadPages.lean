import FvapiRef.Store.ReadValues
import FvapiProof.Json.Size

/-! C7: a page that builds its own values = `Fvapi.Store.page` over all of them, which the reviewed
`PageExact` speaks about: the same items, next position + total. Every text's size is a sum of its
items' sizes (`printSize_eq`), so a prefix whose items alone pass the budget ends the search. -/
namespace FvapiProof.Store.ReadPages

open Fvapi.Store Fvapi.Json
open FvapiProof.Json.Size (listSize_closed memberSize printSize_object)

/-! ### Members as a list -/

def listOf : Members → List PageItem
  | .audits items => items.toList.map fun audit => .object (.audit audit.ordinal)
  | .answers items => items.toList.map fun answer => .object (.answer answer.caller answer.id)
  | .rows items => items.toList.map fun row => .object (.row row.caller row.id row.revision)
  | .catalog items => items.toList.map fun identity => .object (.entry identity)
  | .attempts items => items.toList.map .record
  | .index items => items.toList.map .index
  | .matched items => items.toList.map .entry

theorem size_eq (members : Members) : members.size = (listOf members).length := by
  cases members <;> simp [Members.size, listOf]

theorem at_eq (members : Members) (position : Nat) :
    members.at? position = (listOf members)[position]? := by
  cases members <;> simp [Members.at?, listOf]

theorem mapM_at {α β ε : Type} {f : α → Except ε β} : ∀ {xs : List α} {ys : List β},
    xs.mapM f = .ok ys → xs.length = ys.length ∧
      ∀ i : Nat, (xs[i]?).map f = (ys[i]?).map .ok
  | [], ys, all => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at all
    subst all
    exact ⟨rfl, fun i => by simp⟩
  | x :: xs, ys, all => by
    rw [List.mapM_cons] at all
    cases first : f x with
    | error error => simp [first, bind, Except.bind] at all
    | ok y =>
      cases rest : xs.mapM f with
      | error error => simp [first, rest, bind, Except.bind] at all
      | ok zs =>
        simp only [first, rest, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at all
        subst all
        obtain ⟨length, each⟩ := mapM_at rest
        refine ⟨by simp [length], fun i => ?_⟩
        cases i with
        | zero => simp [first]
        | succ i => simpa using each i

/-! ### The values that a page can hold -/

/-- What `Members.values` builds from the values behind the page's position. -/
def cutAt (budget : Nat) : Nat → Nat → List Value → List (Value × Nat)
  | 0, _, _ => []
  | _ + 1, _, [] => []
  | count + 1, used, value :: rest =>
    if budget < used + printSize value then [(value, used + printSize value)]
    else (value, used + printSize value) :: cutAt budget count (used + printSize value + 1) rest

theorem values_eq {members : Members} {root : SealedRoot} {hash : Hash} {items : List Value}
    (all : (listOf members).mapM (PageItem.value root hash) = .ok items) (budget : Nat) :
    ∀ count position used, members.values root hash budget count position used =
      .ok (cutAt budget count used (items.drop position)) := by
  intro count
  induction count with
  | zero => intro position used; rfl
  | succ count ih =>
    intro position used
    obtain ⟨length, each⟩ := mapM_at all
    have here := each position
    rw [Members.values, at_eq]
    cases found : (listOf members)[position]? with
    | none =>
      have over : items.length ≤ position := by
        rw [← length]
        exact List.getElem?_eq_none_iff.mp found
      rw [List.drop_eq_nil_of_le over]
      rfl
    | some item =>
      rw [found] at here
      have inside : position < items.length := by
        rw [← length]
        exact (List.getElem?_eq_some_iff.mp found).1
      rw [List.getElem?_eq_getElem inside, Option.map_some, Option.map_some,
        Option.some.injEq] at here
      rw [List.drop_eq_getElem_cons inside, cutAt]
      simp only [here, bind, Except.bind]
      split
      · rfl
      · rw [ih]
        rfl

theorem listSize_cons (x y : Value) (rest : List Value) :
    listSize (x :: y :: rest) = printSize x + 1 + listSize (y :: rest) := rfl

theorem listSize_take_le {xs : List Value} {a b : Nat} (less : a ≤ b) :
    listSize (xs.take a) ≤ listSize (xs.take b) := by
  rw [listSize_closed, listSize_closed]
  have split : xs.take b = xs.take a ++ (xs.take b).drop a := by
    conv => lhs; rw [← List.take_append_drop a (xs.take b), List.take_take, Nat.min_eq_left less]
  rw [split]
  simp only [List.map_append, List.sum_append, List.length_append]
  omega

theorem cut_spec (budget : Nat) : ∀ (count used : Nat) (xs : List Value),
    (cutAt budget count used xs).length ≤ min count xs.length ∧
    (cutAt budget count used xs).map (·.1) = xs.take (cutAt budget count used xs).length ∧
    (∀ c, c < (cutAt budget count used xs).length →
      ((cutAt budget count used xs).map (·.2))[c]? = some (used + listSize (xs.take (c + 1)))) ∧
    ((cutAt budget count used xs).length < min count xs.length →
      0 < (cutAt budget count used xs).length ∧
      budget < used + listSize (xs.take (cutAt budget count used xs).length))
  | 0, used, xs => by simp [cutAt]
  | count + 1, used, [] => by simp [cutAt]
  | count + 1, used, x :: rest => by
    unfold cutAt
    by_cases over : budget < used + printSize x
    · simp only [over, ↓reduceIte]
      refine ⟨by simp, by simp, fun c less => ?_,
        fun _ => ⟨by simp, by simpa [listSize] using over⟩⟩
      have : c = 0 := by simpa using less
      subst this
      simp [listSize]
    · simp only [over, ↓reduceIte]
      obtain ⟨bounded, values, sizes, ended⟩ := cut_spec budget count (used + printSize x + 1) rest
      refine ⟨?_, by simp [values], fun c less => ?_, fun short => ?_⟩
      · simp only [List.length_cons]
        omega
      · cases c with
        | zero => simp [listSize]
        | succ c =>
          have inner : c < (cutAt budget count (used + printSize x + 1) rest).length := by
            simpa using less
          have shown := sizes c inner
          cases rest with
          | nil => cases count <;> simp [cutAt] at inner
          | cons y tail =>
            simp only [List.map_cons, List.getElem?_cons_succ, shown, List.take_succ_cons,
              listSize_cons, Option.some.injEq]
            omega
      · have inner : (cutAt budget count (used + printSize x + 1) rest).length <
            min count rest.length := by
          simp only [List.length_cons] at short
          omega
        obtain ⟨positive, passed⟩ := ended inner
        refine ⟨by simp, ?_⟩
        cases rest with
        | nil => simp at inner
        | cons y tail =>
          obtain ⟨n, same⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp positive)
          simp only [List.length_cons, List.take_succ_cons, same, listSize_cons] at passed ⊢
          omega

/-! ### The page -/

theorem pageLength_le (xs : List Value) (limit budget : Nat) (size : List Value → Bool → Nat) :
    pageLength xs limit budget size ≤ xs.length := by
  unfold pageLength
  split
  · exact Nat.zero_le _
  · rename_i nonempty
    have positive : 1 ≤ xs.length := by
      cases xs with
      | nil => simp at nonempty
      | cons _ _ => simp
    split
    · exact positive
    · cases found : (fittingPageLengths xs limit budget size).max? with
      | none => simpa using positive
      | some greatest =>
        have member := (List.max?_eq_some_iff.mp found).1
        have := List.mem_range'_1.mp (List.mem_filter.mp member).1
        simp only [Option.getD_some]
        omega

/-- A prefix that holds every fitting candidate decides the length. -/
theorem pageLength_prefix {rest : List Value} {known limit budget : Nat}
    {size size' : List Value → Bool → Nat} (bounded : known ≤ min limit rest.length)
    (same : ∀ c more, 1 ≤ c → c ≤ known →
      size' (rest.take c) more = size (rest.take c) (decide (c < rest.length)))
    (long : ∀ c, known < c → c ≤ min limit rest.length →
      budget < size (rest.take c) (decide (c < rest.length)))
    (positive : rest ≠ [] → 0 < limit → 0 < known) :
    pageLength (rest.take known) limit budget size' = pageLength rest limit budget size := by
  unfold pageLength
  by_cases none : rest.isEmpty = true ∨ limit = 0
  · have both : (rest.take known).isEmpty = true ∨ limit = 0 := by
      rcases none with empty | zero
      · left
        rw [List.isEmpty_iff] at empty ⊢
        rw [empty, List.take_nil]
      · exact .inr zero
    simp only [none, both, ↓reduceIte]
  · have some' : rest ≠ [] := fun empty => none (.inl (by simp [empty]))
    have here := positive some' (Nat.pos_of_ne_zero fun zero => none (.inr zero))
    have kept : ¬ ((rest.take known).isEmpty = true ∨ limit = 0) := by
      rintro (empty | zero)
      · rw [List.isEmpty_iff, List.take_eq_nil_iff] at empty
        rcases empty with zero | empty
        · omega
        · exact some' empty
      · exact none (.inr zero)
    simp only [none, kept, ↓reduceIte, List.take_take, Nat.min_eq_left here]
    rw [same 1 _ (Nat.le_refl 1) here]
    congr 1
    congr 1
    unfold fittingPageLengths
    have counts : min limit (rest.take known).length = known := by
      rw [List.length_take]
      omega
    have whole : List.range' 1 (min limit rest.length) =
        List.range' 1 known ++ List.range' (1 + known) (min limit rest.length - known) := by
      rw [List.range'_append_1]
      congr 1
      omega
    rw [counts, whole, List.filter_append]
    have none' : (List.range' (1 + known) (min limit rest.length - known)).filter (fun candidate =>
        decide (size (rest.take candidate) (decide (candidate < rest.length)) ≤ budget)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro c member
      have := List.mem_range'_1.mp member
      have := long c (by omega) (by omega)
      simp only [decide_eq_true_eq]
      omega
    rw [none', List.append_nil]
    congr 1
    apply List.filter_congr
    intro c member
    have := List.mem_range'_1.mp member
    rw [List.take_take, Nat.min_eq_left (by omega : c ≤ known), same c _ (by omega) (by omega)]

theorem pageOf_eq {items : List Value} {position limit budget : Nat}
    {around : Option Value → Nat → Bool → Nat} (inside : position ≤ items.length) :
    pageOf (cutAt budget limit 0 (items.drop position)) position items.length limit budget around =
      page items position limit budget fun selected more =>
        around selected.getLast? selected.length more + listSize selected := by
  obtain ⟨bounded, values, sizes, ended⟩ := cut_spec budget limit 0 (items.drop position)
  generalize cutAt budget limit 0 (items.drop position) = built at bounded values sizes ended ⊢
  have length : (items.drop position).length = items.length - position := List.length_drop ..
  have lengths := pageLength_prefix (rest := items.drop position) (known := built.length)
    (limit := limit) (budget := budget)
    (size := fun selected more =>
      around selected.getLast? selected.length more + listSize selected)
    (size' := fun selected _ =>
      around selected.getLast? selected.length
          (decide (position + selected.length < items.length)) +
        (((built.map (·.2)).toArray)[selected.length - 1]?).getD 0) bounded
    (fun c more low high => by
      have counted : ((items.drop position).take c).length = c := by
        rw [List.length_take]
        omega
      have summed := sizes (c - 1) (by omega)
      rw [Nat.sub_add_cancel low] at summed
      have more' : decide (position + c < items.length) =
          decide (c < (items.drop position).length) := by
        rw [length]
        exact decide_eq_decide.mpr (by omega)
      simp only [counted, List.getElem?_toArray, summed, Option.getD_some, more', Nat.zero_add])
    (fun c low high => by
      have passed := (ended (by omega)).2
      have grown := listSize_take_le (xs := items.drop position) (Nat.le_of_lt low)
      omega)
    (fun some' limited => by
      rcases Nat.eq_zero_or_pos built.length with zero | positive
      · have : 0 < (items.drop position).length := List.length_pos_iff.mpr some'
        exact (ended (by omega)).1
      · exact positive)
  have short := pageLength_le ((items.drop position).take built.length) limit budget
    fun selected _ => around selected.getLast? selected.length
        (decide (position + selected.length < items.length)) +
      (((built.map (·.2)).toArray)[selected.length - 1]?).getD 0
  unfold pageOf page
  simp only [values, List.drop_zero]
  rw [lengths] at short ⊢
  generalize pageLength (items.drop position) limit budget _ = n at short ⊢
  rw [List.length_take] at short
  have counted : ((items.drop position).take n).length = n := by
    rw [List.length_take]
    omega
  rw [List.take_take, Nat.min_eq_left (by omega : n ≤ built.length), counted]
  congr 1
  by_cases more : n < (items.drop position).length
  · rw [ite_eq_left more, ite_eq_left (by omega)]
  · rw [ite_eq_right more, ite_eq_right (by omega)]

/-! ### The two kinds of pages -/

theorem cursorPage_size (bound : BoundCollection) (position : Nat) (items : List Value)
    (next : Option String) : (print (cursorPageValue bound position items next)).size =
      printSize (cursorPageValue bound position [] next) + listSize items := by
  rw [← FvapiProof.Json.Size.printSize_eq]
  unfold cursorPageValue
  rw [printSize_object, printSize_object]
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, List.length_append,
    List.length_cons, memberSize]
  have full : printSize (.arr items) = listSize items + 2 := rfl
  have empty : printSize (.arr []) = 2 := rfl
  rw [full, empty]
  omega

theorem plainPage_size (state : State) (caller collection : String) (filter : Value)
    (position total : Nat) (items : List Value) (last : Option Value) (count : Nat)
    (more : Bool) :
    (print (plainPageValue state caller collection filter position total items last count
      more)).size = printSize (plainPageValue state caller collection filter position total []
        last count more) + listSize items := by
  rw [← FvapiProof.Json.Size.printSize_eq]
  have full : printSize (.arr items) = listSize items + 2 := rfl
  have empty : printSize (.arr []) = 2 := rfl
  unfold plainPageValue
  split
  all_goals
    rw [printSize_object, printSize_object]
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, List.length_append,
      List.length_cons, memberSize, full, empty]
    omega

/-- A cursor's page = the page over all values of its collection. -/
theorem bound_page {bound : BoundCollection} {hash : Hash} {items : List Value}
    (all : (listOf bound.members).mapM (PageItem.value bound.root hash) = .ok items)
    (position limit budget : Nat) :
    bound.page hash position limit budget =
      if limit = 0 ∨ 1000 < limit ∨ budget = 0 ∨ maxNumber < budget ∨ items.length < position then
        .error (.semantic .invalid)
      else .ok (page items position limit budget fun selected more =>
        (print (cursorPageValue bound position selected
          (if more then some (String.ofList (List.replicate 32 '0')) else none))).size) := by
  have total : bound.members.size = items.length := by rw [size_eq, (mapM_at all).1]
  unfold BoundCollection.page
  rw [total]
  by_cases refused : limit = 0 ∨ 1000 < limit ∨ budget = 0 ∨ maxNumber < budget ∨
      items.length < position
  · simp only [refused, ↓reduceIte]
    rfl
  · simp only [refused, ↓reduceIte]
    rw [values_eq all]
    simp only [bind, Except.bind, pure, Except.pure]
    rw [pageOf_eq (by omega)]
    congr 2
    funext selected more
    rw [cursorPage_size]
    cases more <;> rfl

/-- A page without cursors likewise. -/
theorem plain_page {root : SealedRoot} {data : CandidateData} {caller collection : String}
    {filter : Value} {owner : Option BlobRef} {hash : Hash} {members : Members}
    {items : List Value}
    (found : readMembers root data caller collection filter owner hash = .ok members)
    (all : (listOf members).mapM (PageItem.value root hash) = .ok items)
    (position limit budget : Nat) :
    plainPage hash root data caller collection filter owner position limit budget =
      if position > items.length ∨ limit = 0 ∨ 1000 < limit ∨ budget = 0 then
        .error (.semantic .invalid)
      else
        let value := fun (selected : List Value) (more : Bool) =>
          plainPageValue root.state caller collection filter position items.length selected
            selected.getLast? selected.length more
        let selected := page items position limit budget fun items more =>
          (print (value items more)).size
        .ok (value selected.items selected.next.isSome) := by
  have total : members.size = items.length := by rw [size_eq, (mapM_at all).1]
  unfold plainPage
  simp only [found, bind, Except.bind, total]
  by_cases refused : position > items.length ∨ limit = 0 ∨ 1000 < limit ∨ budget = 0
  · simp only [refused, ↓reduceIte]
    rfl
  · simp only [refused, ↓reduceIte]
    rw [values_eq all]
    simp only [pure, Except.pure]
    rw [pageOf_eq (by omega)]
    simp only [plainPage_size]

end FvapiProof.Store.ReadPages
