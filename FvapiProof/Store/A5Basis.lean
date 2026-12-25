import FvapiProof.Store.A2Points
import FvapiProof.Store.HistModel
import Fvapi.Store.BasisIndex

open private Fvapi.Store.typedProposal Fvapi.Store.preparedLoop Fvapi.Store.finalizeOutcomes
  from Fvapi.Store.Apply
open private Fvapi.Store.finishLive from Fvapi.Store.Seal
open private Fvapi.Store.Startup.reconstruct from Fvapi.Store.Startup

/-! Store walks SW-A5 (`docs/contracts/U4A-storewalk.md` `| SW-A5 |`): the basis guard's live twin
`basisInvalidA5` = the frozen `basisInvalid` on every serial prestate of an exact root.
`BasisExact bi s` = the index is `BasisIndex.ofState s` + `s`'s groups are `1 … generation`
(startup's `reconstruct` guard); `Stamped base s` = the serial relation (NEW events at base
generation + 1, the generation kept, the operation counter advanced by the NEW count). With the
prestate valid (`AuthorityExact`: operations = ordinals, catalog = the entry roots) the twin's
head counter / group point / working range / last-entry test = the frozen boundary loop, prefix
seek and catalog fold (`basisInvalidA5_eq`). Producers: genesis, both startup routes, the seal
over a batch (`SealShape`: the base itself, or one NEW nonempty group at base generation + 1). -/
namespace FvapiProof.Store.A5Basis

open Fvapi.Store FvapiProof.Store.N6Index FvapiProof.Store.N6Loop FvapiProof.Store.K7Step

/-! ### Lists -/

theorem snoc_induction {α : Type} {P : List α → Prop} (nil : P [])
    (snoc : ∀ xs x, P xs → P (xs ++ [x])) : ∀ xs, P xs := by
  intro xs
  have key : ∀ ys : List α, P ys.reverse := by
    intro ys
    induction ys with
    | nil => exact nil
    | cons x rest ih =>
      rw [List.reverse_cons]
      exact snoc _ x ih
  simpa using key xs.reverse

theorem takeWhile_stop {α : Type} {p : α → Bool} {y : α} (h : p y = false) :
    ∀ (xs ys : List α), (xs ++ y :: ys).takeWhile p = xs.takeWhile p
  | [], ys => by simp [h]
  | x :: xs, ys => by
    rw [List.cons_append, List.takeWhile_cons, List.takeWhile_cons, takeWhile_stop h xs ys]

theorem takeWhile_all {α : Type} {p : α → Bool} {xs : List α} (h : ∀ a ∈ xs, p a) :
    xs.takeWhile p = xs := by
  simpa using List.takeWhile_append_of_pos (l₂ := []) h

theorem mem_of_getLast? {α : Type} {l : List α} {a : α} (h : l.getLast? = some a) : a ∈ l := by
  rw [List.getLast?_eq_getElem?] at h
  obtain ⟨_, same⟩ := List.getElem?_eq_some_iff.mp h
  rw [← same]
  exact List.getElem_mem _

/-! ### Groups (production `generationGroups` = startup's guard) -/

theorem groups_cons (n : Nat) (xs : List Nat) :
    generationGroups (n :: xs) =
      if (generationGroups xs).head? = some n then generationGroups xs
      else n :: generationGroups xs := rfl

theorem mem_of_head? {l : List Nat} {n : Nat} (h : l.head? = some n) : n ∈ l := by
  cases l with
  | nil => cases h
  | cons y ys =>
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    exact List.mem_cons_self ..

theorem groups_mem : ∀ (xs : List Nat) (x : Nat), x ∈ generationGroups xs ↔ x ∈ xs
  | [], x => by simp [generationGroups]
  | n :: xs, x => by
    rw [groups_cons]
    split
    · rename_i head
      have nIn : n ∈ xs := (groups_mem xs n).mp (mem_of_head? head)
      rw [groups_mem xs x, List.mem_cons]
      constructor
      · exact Or.inr
      · intro h
        rcases h with same | inside
        · rw [same]; exact nIn
        · exact inside
    · rw [List.mem_cons, List.mem_cons, groups_mem xs x]

theorem groups_sorted : ∀ xs : List Nat,
    (generationGroups xs).Pairwise (· < ·) → xs.Pairwise (· ≤ ·)
  | [], _ => List.Pairwise.nil
  | n :: xs, sorted => by
    rw [groups_cons] at sorted
    split at sorted
    · rename_i head
      have rest := groups_sorted xs sorted
      refine List.pairwise_cons.mpr ⟨fun y member => ?_, rest⟩
      have inGroups := (groups_mem xs y).mpr member
      cases h : generationGroups xs with
      | nil => rw [h] at inGroups; cases inGroups
      | cons z zs =>
        rw [h] at head sorted inGroups
        simp only [List.head?_cons, Option.some.injEq] at head
        subst head
        rcases List.mem_cons.mp inGroups with same | later
        · exact Nat.le_of_eq same.symm
        · exact Nat.le_of_lt ((List.pairwise_cons.mp sorted).1 y later)
    · obtain ⟨first, rest⟩ := List.pairwise_cons.mp sorted
      refine List.pairwise_cons.mpr ⟨fun y member => ?_, groups_sorted xs rest⟩
      exact Nat.le_of_lt (first y ((groups_mem xs y).mpr member))

theorem groups_constant : ∀ (ys : List Nat) (v : Nat), ys ≠ [] → (∀ y ∈ ys, y = v) →
    generationGroups ys = [v]
  | [], _, h, _ => (h rfl).elim
  | [y], v, _, c => by
    rw [c y (by simp)]
    simp [generationGroups]
  | y :: z :: zs, v, _, c => by
    rw [groups_cons, groups_constant (z :: zs) v (by simp)
      (fun w m => c w (List.mem_cons_of_mem _ m)), c y (by simp)]
    simp

theorem groups_append_fresh (v : Nat) : ∀ xs : List Nat, v ∉ xs →
    generationGroups (xs ++ [v]) = generationGroups xs ++ [v]
  | [], _ => by simp [generationGroups]
  | x :: xs, fresh => by
    have different : v ≠ x := fun equal => fresh (List.mem_cons.mpr (Or.inl equal))
    have tailFresh : v ∉ xs := fun m => fresh (List.mem_cons_of_mem _ m)
    rw [List.cons_append, groups_cons, groups_append_fresh v xs tailFresh, groups_cons]
    cases grouped : generationGroups xs with
    | nil => simp [different]
    | cons first rest => by_cases equal : first = x <;> simp [equal]

theorem groups_suffix (before left right : List Nat)
    (equal : generationGroups left = generationGroups right) :
    generationGroups (before ++ left) = generationGroups (before ++ right) := by
  simp only [generationGroups, List.foldr_append] at equal ⊢
  rw [equal]

/-- One NEW nonempty group at `G + 1` after the committed groups `1 … G`. -/
theorem groups_snoc {xs ys : List Nat} {G : Nat} (groups : generationGroups xs = List.range' 1 G)
    (nonempty : ys ≠ []) (constant : ∀ y ∈ ys, y = G + 1) :
    generationGroups (xs ++ ys) = List.range' 1 (G + 1) := by
  have fresh : G + 1 ∉ xs := by
    intro member
    have grouped := (groups_mem xs _).mpr member
    rw [groups, List.mem_range'_1] at grouped
    omega
  have one : generationGroups ys = generationGroups [G + 1] := by
    rw [groups_constant ys (G + 1) nonempty constant]
    simp [generationGroups]
  rw [groups_suffix xs ys [G + 1] one, groups_append_fresh _ xs fresh, groups,
    List.range'_concat]
  simp [Nat.add_comm]

theorem committed_sorted {L : List Event} {G : Nat}
    (groups : generationGroups (L.map Event.generation) = List.range' 1 G) :
    (L.map Event.generation).Pairwise (· ≤ ·) :=
  groups_sorted _ (by rw [groups]; exact List.pairwise_lt_range')

theorem committed_mem {L : List Event} {G : Nat}
    (groups : generationGroups (L.map Event.generation) = List.range' 1 G) (g : Nat) :
    g ∈ L.map Event.generation ↔ 1 ≤ g ∧ g ≤ G := by
  rw [← groups_mem, groups, List.mem_range'_1]
  constructor <;> intro h <;> omega

/-! ### The index fold -/

theorem extend_groupLast (bi : BasisIndex) (xs : List Event) :
    (bi.extend xs).groupLast =
      xs.foldl (fun m e => m.insert e.generation e.operation) bi.groupLast := by
  induction xs generalizing bi with
  | nil => rfl
  | cons x xs ih => exact ih (bi.step x)

theorem extend_lastEntry (bi : BasisIndex) (xs : List Event) :
    (bi.extend xs).lastEntry = lastEntryAfter bi.lastEntry xs := by
  induction xs generalizing bi with
  | nil => rfl
  | cons x xs ih => exact ih (bi.step x)

theorem extend_headGen (bi : BasisIndex) (xs : List Event) :
    (bi.extend xs).headGen = bi.headGen := by
  induction xs generalizing bi with
  | nil => rfl
  | cons x xs ih => exact ih (bi.step x)

theorem extend_headOp (bi : BasisIndex) (xs : List Event) :
    (bi.extend xs).headOp = bi.headOp := by
  induction xs generalizing bi with
  | nil => rfl
  | cons x xs ih => exact ih (bi.step x)

theorem extend_append (bi : BasisIndex) (xs ys : List Event) :
    bi.extend (xs ++ ys) = (bi.extend xs).extend ys := by
  simp only [BasisIndex.extend, List.foldl_append]

theorem extend_withHead (bi : BasisIndex) (s : State) (xs : List Event) :
    (bi.withHead s).extend xs = (bi.extend xs).withHead s := by
  induction xs generalizing bi with
  | nil => rfl
  | cons x xs ih => exact ih (bi.step x)

theorem withHead_withHead (bi : BasisIndex) (s t : State) :
    (bi.withHead s).withHead t = bi.withHead t := rfl

theorem ofState_eq (s : State) :
    BasisIndex.ofState s = (({} : BasisIndex).extend s.authority.toList).withHead s := by
  simp only [BasisIndex.ofState, FvapiProof.Store.Hist.drop_eq, List.drop_zero]

theorem lastEntryAfter_append (n : Nat) (xs ys : List Event) :
    lastEntryAfter n (xs ++ ys) = lastEntryAfter (lastEntryAfter n xs) ys := by
  simp only [lastEntryAfter, List.foldl_append]

theorem lastEntryAfter_snoc (n : Nat) (xs : List Event) (e : Event) :
    lastEntryAfter n (xs ++ [e]) =
      if hasEntryRoot e then e.operation else lastEntryAfter n xs := by
  simp only [lastEntryAfter, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem observe_observe (bi : BasisIndex) (xs ys : List Event) :
    (bi.observe xs).observe ys = bi.observe (xs ++ ys) := by
  simp only [BasisIndex.observe, lastEntryAfter_append]

/-- `step`'s fields: the event's generation ↦ its operation inserted (the last wins), the entry
scalar advanced on an entry-root event, the head kept. -/
theorem step_fields (bi : BasisIndex) (e : Event) :
    (bi.step e).groupLast = bi.groupLast.insert e.generation e.operation ∧
      (bi.step e).lastEntry = (if hasEntryRoot e then e.operation else bi.lastEntry) ∧
      (bi.step e).headGen = bi.headGen ∧ (bi.step e).headOp = bi.headOp :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- `extend`'s fields: the insert fold, the entry scalar's fold, the head kept. -/
theorem extend_fields (bi : BasisIndex) (xs : List Event) :
    (bi.extend xs).groupLast =
        xs.foldl (fun m e => m.insert e.generation e.operation) bi.groupLast ∧
      (bi.extend xs).lastEntry = lastEntryAfter bi.lastEntry xs ∧
      (bi.extend xs).headGen = bi.headGen ∧ (bi.extend xs).headOp = bi.headOp :=
  ⟨extend_groupLast bi xs, extend_lastEntry bi xs, extend_headGen bi xs, extend_headOp bi xs⟩

/-- `withHead`'s fields: the map and the entry scalar kept, the head = the state's generation +
operation counter. -/
theorem withHead_fields (bi : BasisIndex) (s : State) :
    (bi.withHead s).groupLast = bi.groupLast ∧ (bi.withHead s).lastEntry = bi.lastEntry ∧
      (bi.withHead s).headGen = s.generation ∧ (bi.withHead s).headOp = s.counters.operation :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The committed index's fields (`BasisExact`'s `ofState`): the insert fold over the whole
chronological authority, its last entry-root operation (0 if none), the state's head. -/
theorem ofState_fields (s : State) :
    (BasisIndex.ofState s).groupLast =
        s.authority.toList.foldl (fun m e => m.insert e.generation e.operation) {} ∧
      (BasisIndex.ofState s).lastEntry = lastEntryAfter 0 s.authority.toList ∧
      (BasisIndex.ofState s).headGen = s.generation ∧
      (BasisIndex.ofState s).headOp = s.counters.operation := by
  rw [ofState_eq]
  exact ⟨extend_groupLast _ _, extend_lastEntry _ _, rfl, rfl⟩

/-! ### Exactness + the serial relation -/

/-- The index is the committed state's own, and its groups are `1 … generation` in order. -/
def BasisExact (bi : BasisIndex) (s : State) : Prop :=
  bi = BasisIndex.ofState s ∧
    generationGroups (s.authority.map Event.generation) = List.range' 1 s.generation

/-- The serial relation from a committed base: NEW events at base generation + 1, the generation
kept, the operation counter advanced by the NEW count. -/
def Stamped (base s : State) : Prop :=
  ∃ added : List Event, s.authority.toList = base.authority.toList ++ added ∧
    s.generation = base.generation ∧
    s.counters.operation = base.counters.operation + added.length ∧
    ∀ e ∈ added, e.generation = base.generation + 1

theorem stamped_refl (s : State) : Stamped s s :=
  ⟨[], by simp, rfl, by simp, by simp⟩

theorem stamped_trans {a b c : State} (ab : Stamped a b) (bc : Stamped b c) : Stamped a c := by
  obtain ⟨x, hx, gx, ox, sx⟩ := ab
  obtain ⟨y, hy, gy, oy, sy⟩ := bc
  refine ⟨x ++ y, by rw [hy, hx, List.append_assoc], gy.trans gx, ?_, ?_⟩
  · rw [oy, ox, List.length_append, Nat.add_assoc]
  · intro e member
    rcases List.mem_append.mp member with inX | inY
    · exact sx e inX
    · rw [sy e inY, gx]

theorem stamped_extend (s : State) (tag caller : String) (audits : List Audit)
    (origins : List Origin) (rows : List Row) (entries : List Entry) (answers : List Answer)
    (admissions : List (EntryId × Fvapi.Json.Value)) (deliveries : List Fvapi.Json.Value)
    (descriptors : List AnyRecordRef) :
    Stamped s (extend s tag caller audits origins rows entries answers admissions deliveries
      descriptors) := by
  obtain ⟨event, authority, generation⟩ : ∃ event : Event,
      (extend s tag caller audits origins rows entries answers admissions deliveries
        descriptors).authority.toList = s.authority.toList ++ [event] ∧
      event.generation = s.generation + 1 :=
    ⟨_, FvapiProof.Store.Hist.toList_pushMany _ _, rfl⟩
  refine ⟨[event], authority, rfl, rfl, ?_⟩
  intro e member
  rw [List.mem_singleton.mp member, generation]

theorem stamped_of_shape {s : State} {c : Command} {p : State} (shape : StepShape s c p) :
    Stamped s p := by
  rcases shape with rfl | ⟨tag, caller, audits, origins, rows, entries, answers, admissions,
    deliveries, descriptors, rfl, -⟩
  · exact stamped_refl _
  · exact stamped_extend s tag caller audits origins rows entries answers admissions deliveries
      descriptors

/-- A sealed batch's final state over its base: the base itself (no NEW operation, or the
generation overflow), else one NEW nonempty group at base generation + 1, the generation
bumped. -/
def SealShape (base after : State) : Prop :=
  after = base ∨ (after.generation = base.generation + 1 ∧ ∃ added : List Event, added ≠ [] ∧
    after.authority.toList = base.authority.toList ++ added ∧
    ∀ e ∈ added, e.generation = base.generation + 1)

theorem finalize_sealShape {α : Type} (base state : State)
    (outcomes : List (Except DecisionError α)) (stamped : Stamped base state) :
    SealShape base (Fvapi.Store.finalizeOutcomes base state outcomes).1 := by
  unfold Fvapi.Store.finalizeOutcomes
  split
  · exact Or.inl rfl
  · rename_i moved
    split
    · obtain ⟨added, authority, _, operation, stamps⟩ := stamped
      refine Or.inr ⟨rfl, added, ?_, authority, stamps⟩
      intro empty
      subst empty
      exact moved (by simpa using operation)
    · exact Or.inl rfl

theorem decidePreparedFast_stamped (policy : OwnerPolicy) (hash : Hash) (state : State)
    (command : Command) (facts : Facts) (data : CandidateData)
    (build : CandidateData → State → Result → Except ReadError CandidateData) (effect : Effect)
    (accepted : (decidePreparedFast policy hash state command facts data build).1.outcome =
      .ok effect) :
    Stamped state effect.state := by
  have grown := stamped_of_shape (typedProposal_shape policy state command facts)
  unfold decidePreparedFast at accepted
  generalize Fvapi.Store.typedProposal policy state command facts = proposal at grown accepted
  obtain ⟨next, result, remaining⟩ := proposal
  simp only at grown accepted
  repeat' split at accepted
  all_goals first
    | (simp only [Except.ok.injEq] at accepted; subst accepted; exact grown)
    | cases accepted

theorem preparedLoop_sealShape {ρ ε : Type} (policy : OwnerPolicy) (hash : Hash) (before : State)
    (now : Nat) (start : CandidateData)
    (parse : State → CandidateData → ρ → Except ε (Except DecisionError Command))
    (build : State → CandidateData → State → Result → Except ReadError CandidateData) :
    ∀ (inputs : List ρ) (state : State) (data : CandidateData) (remaining : List Entropy)
      (outcomes : List (Except DecisionError Settled)) (reads : List (List ObjectKey))
      (batch : PreparedBatch), Stamped before state →
      Fvapi.Store.preparedLoop policy hash before now start parse build inputs state data
        remaining outcomes reads = .ok batch → SealShape before batch.state
  | [], state, data, remaining, outcomes, reads, batch, stamped, ran => by
    simp only [Fvapi.Store.preparedLoop] at ran
    revert ran
    have final := finalize_sealShape before state outcomes.reverse stamped
    generalize Fvapi.Store.finalizeOutcomes before state outcomes.reverse = finalized at final
    obtain ⟨final', finalized'⟩ := finalized
    intro ran
    simp only [Except.ok.injEq] at ran
    subst ran
    exact final
  | input :: rest, state, data, remaining, outcomes, reads, batch, stamped, ran => by
    simp only [Fvapi.Store.preparedLoop] at ran
    split at ran
    · cases ran
    · exact preparedLoop_sealShape policy hash before now start parse build rest state data
        remaining _ _ batch stamped ran
    · rw [decidePrepared_eq_fast] at ran
      refine preparedLoop_sealShape policy hash before now start parse build rest _ _ _ _ _ batch
        ?_ ran
      split
      · rename_i effect accepted
        exact stamped_trans stamped (decidePreparedFast_stamped _ _ _ _ _ _ _ effect accepted)
      · exact stamped

/-- The pure batch's prepared state over its base (the seal's basis premise). -/
theorem decideBatchPrepared_sealShape {ρ ε : Type} (policy : OwnerPolicy) (hash : Hash)
    (before : State) (now : Nat) (entropy : List Entropy) (start : CandidateData)
    (inputs : List ρ) (parse : State → CandidateData → ρ → Except ε (Except DecisionError Command))
    (build : State → CandidateData → State → Result → Except ReadError CandidateData)
    {batch : PreparedBatch}
    (ran : decideBatchPrepared policy hash before now entropy start inputs parse build =
      .ok batch) :
    SealShape before batch.state :=
  preparedLoop_sealShape policy hash before now start parse build inputs before start entropy [] []
    batch (stamped_refl before) ran

/-! ### Producers -/

theorem ofState_withHead (s : State) :
    (BasisIndex.ofState s).withHead s = BasisIndex.ofState s := by
  rw [ofState_eq, withHead_withHead]

/-- The seal: the index extended by the batch's NEW authority events, moved to its head. -/
theorem basisExact_seal {bi : BasisIndex} {before after : State} (exact : BasisExact bi before)
    (shape : SealShape before after) :
    BasisExact ((bi.extend (after.authority.drop before.authority.length)).withHead after)
      after := by
  obtain ⟨rfl, groups⟩ := exact
  rcases shape with same | ⟨generation, added, nonempty, authority, stamps⟩
  · rw [same]
    have drop : before.authority.drop before.authority.length = [] := by
      rw [FvapiProof.Store.Hist.drop_eq, FvapiProof.Store.Hist.length_eq, List.drop_length]
    rw [drop]
    exact ⟨ofState_withHead before, groups⟩
  · have drop : after.authority.drop before.authority.length = added := by
      rw [FvapiProof.Store.Hist.drop_eq, FvapiProof.Store.Hist.length_eq, authority,
        List.drop_left]
    rw [drop]
    refine ⟨?_, ?_⟩
    · rw [ofState_eq before, ofState_eq after, authority, extend_append, extend_withHead,
        withHead_withHead]
    · rw [FvapiProof.Store.Hist.map_eq] at groups ⊢
      rw [authority, List.map_append, generation]
      exact groups_snoc groups (by simpa using nonempty) (fun y member => by
        obtain ⟨e, inAdded, rfl⟩ := List.mem_map.mp member
        exact stamps e inAdded)

/-! ### The live guard -/

/-- `catalogAtPrefix`'s per-root term. -/
def isEntry : LogicalRef → Bool
  | .entry _ => true
  | _ => false

theorem hasEntryRoot_eq (e : Event) : hasEntryRoot e = e.roots.any isEntry := by
  unfold hasEntryRoot
  congr 1

theorem catalog_eq (s : State) (op : Nat) :
    catalogAtPrefix s op = ((s.authority.toList.take op).flatMap Event.roots).countP isEntry := by
  rw [FvapiProof.Store.TierB.catalogAtPrefix_listMeaning]
  congr 1

/-- Catalog counts grow with the prefix. -/
theorem catalog_mono (s : State) {op op' : Nat} (le : op ≤ op') :
    catalogAtPrefix s op ≤ catalogAtPrefix s op' := by
  rw [catalog_eq, catalog_eq]
  have split : s.authority.toList.take op' =
      s.authority.toList.take op ++ (s.authority.toList.take op').drop op := by
    conv => lhs; rw [← List.take_append_drop op (s.authority.toList.take op')]
    rw [List.take_take, Nat.min_eq_left le]
  rw [split, List.flatMap_append, List.countP_append]
  exact Nat.le_add_right _ _

/-- The prefix count = the whole count iff no event past `op` carries an entry root. -/
theorem take_count_iff (xs : List Event) (op : Nat) :
    ((xs.take op).flatMap Event.roots).countP isEntry = (xs.flatMap Event.roots).countP isEntry ↔
      ∀ e ∈ xs.drop op, hasEntryRoot e = false := by
  have split : xs.flatMap Event.roots =
      (xs.take op).flatMap Event.roots ++ (xs.drop op).flatMap Event.roots := by
    rw [← List.flatMap_append, List.take_append_drop]
  rw [split, List.countP_append]
  constructor
  · intro h e member
    have zero : ((xs.drop op).flatMap Event.roots).countP isEntry = 0 := by omega
    rw [List.countP_eq_zero] at zero
    rw [hasEntryRoot_eq, List.any_eq_false]
    intro r hr
    exact zero r (List.mem_flatMap.mpr ⟨e, member, hr⟩)
  · intro h
    have zero : ((xs.drop op).flatMap Event.roots).countP isEntry = 0 := by
      rw [List.countP_eq_zero]
      intro r hr
      obtain ⟨e, member, hr⟩ := List.mem_flatMap.mp hr
      have none := h e member
      rw [hasEntryRoot_eq, List.any_eq_false] at none
      exact none r hr
    omega

theorem ordinals_snoc {xs : List Event} {e : Event}
    (ord : (xs ++ [e]).map Event.operation = List.range' 1 (xs ++ [e]).length) :
    xs.map Event.operation = List.range' 1 xs.length ∧ e.operation = 1 + xs.length := by
  rw [List.length_append, List.length_singleton, List.range'_concat, List.map_append,
    List.map_singleton] at ord
  obtain ⟨front, last⟩ := List.append_inj ord (by simp)
  refine ⟨front, ?_⟩
  simpa using last

/-- The last entry-root operation ≤ `k` iff no event past `k` carries an entry root. -/
theorem lastEntry_le_iff : ∀ xs : List Event,
    xs.map Event.operation = List.range' 1 xs.length → ∀ k : Nat,
      (lastEntryAfter 0 xs ≤ k ↔ ∀ e ∈ xs.drop k, hasEntryRoot e = false) := by
  refine snoc_induction ?_ ?_
  · intro _ k
    simp [lastEntryAfter]
  · intro xs e ih ord k
    obtain ⟨ordXs, opE⟩ := ordinals_snoc ord
    have ihk := ih ordXs
    have bound : lastEntryAfter 0 xs ≤ xs.length := (ihk xs.length).mpr (by simp)
    rw [lastEntryAfter_snoc]
    by_cases hk : k ≤ xs.length
    · rw [List.drop_append_of_le_length hk]
      cases he : hasEntryRoot e
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [ihk k]
        constructor
        · intro h x hx
          rcases List.mem_append.mp hx with inner | last
          · exact h x inner
          · rw [List.mem_singleton.mp last]; exact he
        · intro h x hx
          exact h x (List.mem_append.mpr (Or.inl hx))
      · simp only [↓reduceIte]
        constructor
        · intro h
          omega
        · intro h
          have := h e (List.mem_append.mpr (Or.inr (List.mem_singleton_self _)))
          rw [he] at this
          cases this
    · have big : xs.length < k := Nat.lt_of_not_le hk
      rw [List.drop_eq_nil_of_le (by simp; omega)]
      simp only [List.not_mem_nil, false_implies, implies_true, iff_true]
      split
      · omega
      · omega

/-! ### Boundaries over sorted committed groups -/

/-- `generationBoundary`'s list meaning. -/
def bnd (xs : List Event) (g : Nat) : Nat :=
  (xs.takeWhile fun e => Decidable.decide (e.generation ≤ g)).length

theorem boundary_eq (s : State) (g : Nat) : generationBoundary s g = bnd s.authority.toList g :=
  FvapiProof.Store.TierB.generationBoundary_listMeaning s g

theorem prefixGen_eq (s : State) (op : Nat) :
    prefixGeneration s op = ((s.authority.toList.take op).getLast?.map Event.generation).getD 0 :=
  FvapiProof.Store.TierB.prefixGeneration_listMeaning s op

/-- The group map of a sorted ordinal history: each present generation → its boundary. -/
theorem groupLast_eq : ∀ xs : List Event, (xs.map Event.generation).Pairwise (· ≤ ·) →
    xs.map Event.operation = List.range' 1 xs.length → ∀ g, g ∈ xs.map Event.generation →
      (xs.foldl (fun m e => m.insert e.generation e.operation)
        ({} : Std.TreeMap Nat Nat compare)).get? g = some (bnd xs g) := by
  refine snoc_induction ?_ ?_
  · intro _ _ g member
    simp at member
  · intro xs e ih sorted ord g member
    rw [List.map_append, List.map_singleton, List.pairwise_append] at sorted
    obtain ⟨sortedXs, -, below⟩ := sorted
    have belowE : ∀ x ∈ xs, x.generation ≤ e.generation := fun x hx =>
      below _ (List.mem_map_of_mem hx) _ (List.mem_singleton_self _)
    obtain ⟨ordXs, opE⟩ := ordinals_snoc ord
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, Std.TreeMap.get?_eq_getElem?,
      Std.TreeMap.getElem?_insert]
    rw [List.map_append, List.map_singleton, List.mem_append, List.mem_singleton] at member
    by_cases he : e.generation = g
    · have cmp : compare e.generation g = .eq := Nat.compare_eq_eq.mpr he
      simp only [cmp, ↓reduceIte, Option.some.injEq]
      have all : ∀ x ∈ xs ++ [e], Decidable.decide (x.generation ≤ g) = true := by
        intro x hx
        rcases List.mem_append.mp hx with inner | last
        · exact decide_eq_true (he ▸ belowE x inner)
        · rw [List.mem_singleton.mp last]; exact decide_eq_true (Nat.le_of_eq he)
      unfold bnd
      rw [takeWhile_all all, List.length_append, List.length_singleton, opE, Nat.add_comm]
    · have cmp : compare e.generation g ≠ .eq := fun c => he (Nat.compare_eq_eq.mp c)
      simp only [cmp, ↓reduceIte]
      have gIn : g ∈ xs.map Event.generation := by
        rcases member with inner | same
        · exact inner
        · exact absurd same.symm he
      have stop : Decidable.decide (e.generation ≤ g) = false := by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp gIn
        have := belowE x hx
        simp only [decide_eq_false_iff_not, Nat.not_le]
        omega
      rw [← Std.TreeMap.get?_eq_getElem?, ih sortedXs ordXs g gIn]
      unfold bnd
      rw [takeWhile_stop (p := fun e : Event => Decidable.decide (e.generation ≤ g)) stop xs []]

/-- The last event of a sorted history's `≤ g` prefix has generation `g` when `g` occurs. -/
theorem last_takeWhile : ∀ xs : List Event, (xs.map Event.generation).Pairwise (· ≤ ·) →
    ∀ g, g ∈ xs.map Event.generation →
      (xs.takeWhile fun e => Decidable.decide (e.generation ≤ g)).getLast?.map Event.generation =
        some g := by
  refine snoc_induction ?_ ?_
  · intro _ g member
    simp at member
  · intro xs e ih sorted g member
    rw [List.map_append, List.map_singleton, List.pairwise_append] at sorted
    obtain ⟨sortedXs, -, below⟩ := sorted
    have belowE : ∀ x ∈ xs, x.generation ≤ e.generation := fun x hx =>
      below _ (List.mem_map_of_mem hx) _ (List.mem_singleton_self _)
    rw [List.map_append, List.map_singleton, List.mem_append, List.mem_singleton] at member
    by_cases he : e.generation ≤ g
    · have all : ∀ x ∈ xs ++ [e], Decidable.decide (x.generation ≤ g) = true := by
        intro x hx
        rcases List.mem_append.mp hx with inner | last
        · exact decide_eq_true (Nat.le_trans (belowE x inner) he)
        · rw [List.mem_singleton.mp last]; exact decide_eq_true he
      rw [takeWhile_all all, List.getLast?_append, List.getLast?_singleton]
      simp only [Option.some_or, Option.map_some]
      congr 1
      rcases member with inner | same
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp inner
        exact Nat.le_antisymm he (belowE x hx)
      · exact same.symm
    · have gIn : g ∈ xs.map Event.generation := by
        rcases member with inner | same
        · exact inner
        · exact absurd (Nat.le_of_eq same.symm) he
      have stop : Decidable.decide (e.generation ≤ g) = false := by
        simpa using he
      rw [takeWhile_stop (p := fun e : Event => Decidable.decide (e.generation ≤ g)) stop xs []]
      exact ih sortedXs g gIn

/-- A committed state's group point = its boundary (groups 1…G, ordinal operations): the map field's
meaning on `BasisExact`'s index. -/
theorem ofState_point {s : State} (exact : BasisExact (BasisIndex.ofState s) s)
    (ord : s.authority.toList.map Event.operation = List.range' 1 s.authority.toList.length)
    {g : Nat} (pos : 0 < g) (le : g ≤ s.generation) :
    (BasisIndex.ofState s).groupLast.get? g = some (generationBoundary s g) := by
  have groups := exact.2
  rw [FvapiProof.Store.Hist.map_eq] at groups
  rw [(ofState_fields s).1, boundary_eq]
  exact groupLast_eq _ (committed_sorted groups) ord g ((committed_mem groups g).mpr ⟨pos, le⟩)

/-- The committed index's last entry: ≤ op iff no event past op carries an entry root (ordinal
operations): the scalar field's meaning on `BasisExact`'s index. -/
theorem ofState_lastEntry {s : State}
    (ord : s.authority.toList.map Event.operation = List.range' 1 s.authority.toList.length)
    (op : Nat) :
    (BasisIndex.ofState s).lastEntry ≤ op ↔
      ∀ e ∈ s.authority.toList.drop op, hasEntryRoot e = false := by
  rw [(ofState_fields s).2.1]
  exact lastEntry_le_iff _ ord op

/-! ### The serial prestate context -/

/-- A serial prestate over its committed base, in list terms: `L` = the base's events, `N` = the
NEW ones; the index after observing `N`. -/
structure Ctx (bi : BasisIndex) (pre : State) (L N : List Event) (G : Nat) : Prop where
  auth : pre.authority.toList = L ++ N
  gen : pre.generation = G
  opCount : pre.counters.operation = L.length + N.length
  catalog : pre.counters.catalog = ((L ++ N).flatMap Event.roots).countP isEntry
  ord : (L ++ N).map Event.operation = List.range' 1 (L.length + N.length)
  groups : generationGroups (L.map Event.generation) = List.range' 1 G
  stamps : ∀ e ∈ N, e.generation = G + 1
  groupLast : bi.groupLast = L.foldl (fun m e => m.insert e.generation e.operation) {}
  lastEntry : bi.lastEntry = lastEntryAfter 0 (L ++ N)
  headGen : bi.headGen = G
  headOp : bi.headOp = L.length

section Context

variable {bi : BasisIndex} {pre : State} {L N : List Event} {G : Nat}

theorem Ctx.sortedL (ctx : Ctx bi pre L N G) : (L.map Event.generation).Pairwise (· ≤ ·) :=
  committed_sorted ctx.groups

theorem Ctx.ordL (ctx : Ctx bi pre L N G) :
    L.map Event.operation = List.range' 1 L.length := by
  have ord := ctx.ord
  rw [List.map_append, ← List.range'_append] at ord
  exact (List.append_inj ord (by simp)).1

theorem Ctx.belowL (ctx : Ctx bi pre L N G) : ∀ e ∈ L, e.generation ≤ G := fun e member =>
  ((committed_mem ctx.groups e.generation).mp (List.mem_map_of_mem member)).2

/-- The `≤ g` prefix stops inside the base for `g ≤ G` (every NEW event is at `G + 1`). -/
theorem Ctx.bnd_pre (ctx : Ctx bi pre L N G) {g : Nat} (le : g ≤ G) :
    bnd (L ++ N) g = bnd L g := by
  unfold bnd
  cases N with
  | nil => rw [List.append_nil]
  | cons n ns =>
    have stop : Decidable.decide (n.generation ≤ g) = false := by
      have := ctx.stamps n (List.mem_cons_self ..)
      simp only [decide_eq_false_iff_not, Nat.not_le]
      omega
    rw [takeWhile_stop (p := fun e : Event => Decidable.decide (e.generation ≤ g)) stop L ns]

theorem Ctx.bnd_head (ctx : Ctx bi pre L N G) : bnd L G = L.length := by
  unfold bnd
  rw [takeWhile_all (fun e member => decide_eq_true (ctx.belowL e member))]

theorem Ctx.boundary (ctx : Ctx bi pre L N G) {g : Nat} (le : g ≤ G) :
    generationBoundary pre g = bnd L g := by
  rw [boundary_eq, ctx.auth, ctx.bnd_pre le]

/-- At a committed group's boundary the prefix ends in that group. -/
theorem Ctx.prefix_boundary (ctx : Ctx bi pre L N G) {g : Nat} (pos : 0 < g) (le : g ≤ G) :
    prefixGeneration pre (bnd L g) = g := by
  have gIn : g ∈ L.map Event.generation := (committed_mem ctx.groups g).mpr ⟨pos, le⟩
  have within : bnd L g ≤ L.length := by
    unfold bnd
    exact (List.takeWhile_prefix _).length_le
  rw [prefixGen_eq, ctx.auth, List.take_append_of_le_length within]
  have takeIs : L.take (bnd L g) = L.takeWhile fun e => Decidable.decide (e.generation ≤ g) :=
    (List.prefix_iff_eq_take.mp (List.takeWhile_prefix _)).symm
  rw [takeIs, last_takeWhile L ctx.sortedL g gIn]
  rfl

/-- Inside the working group (past the base, within the prestate) the prefix ends at `G + 1`. -/
theorem Ctx.prefix_working (ctx : Ctx bi pre L N G) {op : Nat} (lt : L.length < op)
    (le : op ≤ L.length + N.length) : prefixGeneration pre op = G + 1 := by
  rw [prefixGen_eq, ctx.auth, List.take_append,
    List.take_of_length_le (Nat.le_of_lt lt), List.getLast?_append]
  have nonempty : N.take (op - L.length) ≠ [] := by
    intro empty
    rcases List.take_eq_nil_iff.mp empty with zero | nil
    · omega
    · subst nil
      simp at le
      omega
  cases last : (N.take (op - L.length)).getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.mp last) nonempty
  | some t =>
    have inN : t ∈ N := List.mem_of_mem_take (mem_of_getLast? last)
    show t.generation = G + 1
    exact ctx.stamps t inN

theorem Ctx.committed_iff (ctx : Ctx bi pre L N G) {g op : Nat} (pos : 0 < g) (le : g ≤ G) :
    bi.committedAt g op = true ↔
      op = generationBoundary pre g ∧ prefixGeneration pre op = g := by
  have pg := ctx.prefix_boundary pos le
  rw [ctx.boundary le]
  unfold BasisIndex.committedAt
  rw [ctx.headGen, ctx.headOp]
  by_cases hG : g = G
  · subst hG
    have pg' : prefixGeneration pre L.length = g := by rw [← ctx.bnd_head]; exact pg
    simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq]
    rw [ctx.bnd_head]
    constructor
    · intro h
      subst h
      exact ⟨rfl, pg'⟩
    · intro h
      exact h.1
  · have ne : (g == G) = false := by simpa using hG
    simp only [ne, Bool.false_eq_true, ↓reduceIte, beq_iff_eq]
    rw [ctx.groupLast, groupLast_eq L ctx.sortedL ctx.ordL g
      ((committed_mem ctx.groups g).mpr ⟨pos, le⟩)]
    constructor
    · intro h
      have same := Option.some.inj h
      subst same
      exact ⟨rfl, pg⟩
    · intro h
      rw [h.1]

theorem Ctx.working_iff (ctx : Ctx bi pre L N G) {g op : Nat}
    (opLe : op ≤ pre.counters.operation) :
    (g = pre.generation + 1 ∧ bi.headOp < op) ↔
      (g = pre.generation + 1 ∧ generationBoundary pre pre.generation < op ∧
        prefixGeneration pre op = g) := by
  rw [ctx.gen, ctx.headOp, ctx.boundary (Nat.le_refl G), ctx.bnd_head]
  rw [ctx.opCount] at opLe
  constructor
  · rintro ⟨rfl, lt⟩
    exact ⟨rfl, lt, ctx.prefix_working lt opLe⟩
  · rintro ⟨rfl, lt, -⟩
    exact ⟨rfl, lt⟩

theorem Ctx.catalog_iff (ctx : Ctx bi pre L N G) (op : Nat) :
    catalogAtPrefix pre op = pre.counters.catalog ↔ bi.lastEntry ≤ op := by
  rw [catalog_eq, ctx.auth, ctx.catalog, ctx.lastEntry, take_count_iff,
    lastEntry_le_iff (L ++ N) (by rw [ctx.ord, List.length_append]) op]

theorem Ctx.headGeneration (ctx : Ctx bi pre L N G) :
    headGenerationA5 bi pre = prefixGeneration pre pre.counters.operation := by
  have lastL : L ≠ [] → L.getLast?.map Event.generation = some G := by
    intro nonempty
    obtain ⟨e, member⟩ : ∃ e, e ∈ L := by
      cases L with
      | nil => exact absurd rfl nonempty
      | cons e es => exact ⟨e, List.mem_cons_self ..⟩
    have bounds := (committed_mem ctx.groups e.generation).mp (List.mem_map_of_mem member)
    have gIn : G ∈ L.map Event.generation :=
      (committed_mem ctx.groups G).mpr ⟨by omega, Nat.le_refl G⟩
    have lastG := last_takeWhile L ctx.sortedL G gIn
    rwa [takeWhile_all (fun e member => decide_eq_true (ctx.belowL e member))] at lastG
  unfold headGenerationA5
  rw [ctx.headOp, ctx.headGen, ctx.gen, prefixGen_eq, ctx.auth, ctx.opCount,
    ← List.length_append, List.take_length, List.getLast?_append, List.length_append]
  cases N with
  | nil =>
    simp only [List.length_nil, Nat.add_zero, Nat.lt_irrefl, decide_false, Bool.false_eq_true,
      ↓reduceIte, List.getLast?_nil, Option.none_or]
    by_cases empty : L = []
    · subst empty
      simp
    · have notZero : (L.length == 0) = false := by simpa using empty
      rw [notZero, lastL empty]
      rfl
  | cons n ns =>
    have notZero : (L.length + (n :: ns).length == 0) = false := by simp
    have more : Decidable.decide (L.length < L.length + (n :: ns).length) = true := by simp
    rw [notZero, more]
    cases last : (n :: ns).getLast? with
    | none => simp at last
    | some t =>
      show G + 1 = t.generation
      exact (ctx.stamps t (mem_of_getLast? last)).symm

/-- `b.ValidAt pre` ⇔ the twin, for a basis naming the current catalog. -/
theorem Ctx.live_iff (ctx : Ctx bi pre L N G) (b : Basis)
    (cat : b.catalog = pre.counters.catalog) :
    basisLiveA5 bi pre b = true ↔ b.ValidAt pre := by
  have catIff : b.catalog = catalogAtPrefix pre b.operation ↔ bi.lastEntry ≤ b.operation := by
    rw [cat, eq_comm]
    exact ctx.catalog_iff b.operation
  unfold basisLiveA5 Basis.ValidAt BasisDenotes
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨store, dec⟩, opLe⟩, genLe⟩, last⟩, arms⟩
    refine ⟨store, dec, opLe, genLe, catIff.mpr last, ?_⟩
    rcases arms with (genesis | ⟨⟨pos, le⟩, point⟩) | working
    · exact Or.inl genesis
    · rw [ctx.gen] at le
      have arm := (ctx.committed_iff pos le).mp point
      exact Or.inr (Or.inl ⟨pos, by rw [ctx.gen]; exact le, arm.1, arm.2⟩)
    · exact Or.inr (Or.inr ((ctx.working_iff opLe).mp working))
  · rintro ⟨store, dec, opLe, genLe, catOk, arms⟩
    refine ⟨⟨⟨⟨⟨store, dec⟩, opLe⟩, genLe⟩, catIff.mp catOk⟩, ?_⟩
    rcases arms with genesis | ⟨pos, le, bd, pg⟩ | working
    · exact Or.inl (Or.inl genesis)
    · have le' : b.generation ≤ G := by rw [← ctx.gen]; exact le
      exact Or.inl (Or.inr ⟨⟨pos, le⟩, (ctx.committed_iff pos le').mpr ⟨bd, pg⟩⟩)
    · exact Or.inr ((ctx.working_iff opLe).mpr working)

theorem not_iff {x : Bool} {p : Prop} (h : x = true ↔ p) : (!x) = true ↔ ¬p := by
  rw [← h]
  cases x <;> simp

/-- The twin = the frozen `basisInvalid` on the context's prestate, every command. -/
theorem Ctx.invalid_eq (ctx : Ctx bi pre L N G) (c : Command) :
    basisInvalidA5 bi pre c = Decidable.decide (Fvapi.Store.basisInvalid pre c) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff]
  cases c with
  | lookup r =>
    simp only [basisInvalidA5, Fvapi.Store.basisInvalid]
    refine not_iff ?_
    simp only [Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨⟨expected, same⟩, live⟩
      exact ⟨(ctx.live_iff r.basis (by rw [same, expected])).mp live, expected, same⟩
    · rintro ⟨valid, expected, same⟩
      exact ⟨⟨expected, same⟩, (ctx.live_iff r.basis (by rw [same, expected])).mpr valid⟩
  | check r =>
    simp only [basisInvalidA5, Fvapi.Store.basisInvalid]
    refine not_iff ?_
    simp only [Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨⟨expected, same⟩, live⟩
      exact ⟨(ctx.live_iff r.basis (by rw [same, expected])).mp live, expected, same⟩
    · rintro ⟨valid, expected, same⟩
      exact ⟨⟨expected, same⟩, (ctx.live_iff r.basis (by rw [same, expected])).mpr valid⟩
  | semanticFailure r =>
    simp only [basisInvalidA5, Fvapi.Store.basisInvalid]
    refine not_iff ?_
    rw [ctx.headGeneration]
    simp only [Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨⟨⟨operation, catalog⟩, generation⟩, live⟩
      exact ⟨(ctx.live_iff r.basis catalog).mp live, operation, catalog, generation⟩
    · rintro ⟨valid, operation, catalog, generation⟩
      exact ⟨⟨⟨operation, catalog⟩, generation⟩, (ctx.live_iff r.basis catalog).mpr valid⟩
  | request _ _ _ => simp [basisInvalidA5, Fvapi.Store.basisInvalid]
  | update _ => simp [basisInvalidA5, Fvapi.Store.basisInvalid]
  | admit _ => simp [basisInvalidA5, Fvapi.Store.basisInvalid]
  | issue _ _ => simp [basisInvalidA5, Fvapi.Store.basisInvalid]
  | provision _ _ => simp [basisInvalidA5, Fvapi.Store.basisInvalid]
  | noop _ => simp [basisInvalidA5, Fvapi.Store.basisInvalid]

end Context

/-! ### From a valid serial prestate -/

open FvapiSpec.StoreModel in
theorem ordinals {s : State} (valid : (toState s).Valid) :
    s.authority.toList.map Event.operation = List.range' 1 s.authority.toList.length := by
  obtain ⟨_, _, ⟨ops, _⟩, _⟩ := valid
  simpa [toState, chron_eq, toEvent, List.map_map, Function.comp_def] using ops

open FvapiSpec.StoreModel in
theorem operation_count {s : State} (valid : (toState s).Valid) :
    s.counters.operation = s.authority.toList.length := by
  obtain ⟨_, _, ⟨_, _, _, _, _, count, _⟩, _⟩ := valid
  simpa [toState, toCounters] using count

open FvapiSpec.StoreModel in
theorem family_isEntry (r : LogicalRef) :
    (FvapiSpec.Store.logicalFamily (toLogicalRef r) == 0) = isEntry r := by
  cases r <;> rfl

open FvapiSpec.StoreModel in
theorem roots_count : ∀ xs : List Event,
    ((xs.map toEvent).flatMap FvapiSpec.Store.Event.roots).countP
        (fun ref => FvapiSpec.Store.logicalFamily ref == 0) =
      (xs.flatMap Event.roots).countP isEntry
  | [] => rfl
  | e :: xs => by
    rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, List.countP_append,
      List.countP_append, roots_count xs]
    congr 1
    show (e.roots.map toLogicalRef).countP _ = _
    rw [List.countP_map]
    congr 1
    funext r
    exact family_isEntry r

theorem refs_count (s : FvapiSpec.Store.State) :
    (FvapiSpec.Store.logicalRefs s).countP (fun ref => FvapiSpec.Store.logicalFamily ref == 0) =
      s.entries.length := by
  simp [FvapiSpec.Store.logicalRefs, List.countP_append, List.countP_map, Function.comp_def,
    FvapiSpec.Store.logicalFamily]

open FvapiSpec.StoreModel in
theorem catalog_count {s : State} (valid : (toState s).Valid) :
    s.counters.catalog = (s.authority.toList.flatMap Event.roots).countP isEntry := by
  obtain ⟨_, _, ⟨_, _, _, families, _, _, _, _, _, catalog⟩, _⟩ := valid
  have fam := congrArg List.length (families 0 (by decide))
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter, refs_count] at fam
  have authority : (toState s).authority = s.authority.toList.map toEvent := by
    simp [toState, chron_eq]
  rw [authority, roots_count] at fam
  have count : s.counters.catalog = (toState s).entries.length := by
    simpa [toState, toCounters] using catalog
  rw [count, fam]

open FvapiSpec.StoreModel in
theorem ctx_of {bi : BasisIndex} {base pre : State} (exact : BasisExact bi base)
    (stamped : Stamped base pre) (valid : (toState pre).Valid) :
    ∃ N, Ctx (bi.observe (pre.authority.drop base.authority.length)) pre base.authority.toList
      N base.generation := by
  obtain ⟨added, authority, generation, operation, stamps⟩ := stamped
  obtain ⟨rfl, groups⟩ := exact
  have count := operation_count valid
  rw [authority, List.length_append] at count
  have drop : pre.authority.drop base.authority.length = added := by
    rw [FvapiProof.Store.Hist.drop_eq, FvapiProof.Store.Hist.length_eq, authority, List.drop_left]
  rw [drop]
  refine ⟨added, authority, generation, count, ?_, ?_, ?_, stamps, ?_, ?_, ?_, ?_⟩
  · rw [catalog_count valid, authority]
  · have ord := ordinals valid
    rw [authority, List.length_append] at ord
    exact ord
  · rw [← FvapiProof.Store.Hist.map_eq]
    exact groups
  · show (BasisIndex.ofState base).groupLast = _
    rw [ofState_eq]
    exact extend_groupLast _ _
  · show lastEntryAfter (BasisIndex.ofState base).lastEntry _ = _
    rw [ofState_eq, lastEntryAfter_append]
    show lastEntryAfter ((({} : BasisIndex).extend base.authority.toList).lastEntry) _ = _
    rw [extend_lastEntry]
  · rfl
  · show base.counters.operation = _
    omega

/-! ### Genesis + startup -/

/-- `finishLive`'s root carries the empty basis index. -/
theorem finishLive_basis {founder : String} {hash : Hash} {state : State}
    {data : CandidateData} {layout : RootLayout} {before : Option (AnyRecordRef × LiveSet)}
    {now : Nat} {root : SealedRoot}
    (ran : Fvapi.Store.finishLive founder hash state data layout before now = .ok root) :
    root.basisIdx = {} := by
  unfold Fvapi.Store.finishLive at ran
  dsimp only at ran
  by_cases same : founder = state.founder
  case neg =>
    simp [same, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ran
  simp only [ne_eq, same, not_true_eq_false, ↓reduceIte] at ran
  obtain ⟨⟨written, reference⟩, put, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
  obtain ⟨_, _, ran⟩ := FvapiProof.Store.TierB.bind_eq_ok ran
  simp only [pure, Except.pure, Except.ok.injEq] at ran
  subst ran
  rfl

/-- Genesis: no authority, generation 0, the empty index. -/
theorem genesis_basis {founder store : String} {now : Nat} {root : SealedRoot}
    (sealed : sealGenesisLive founder sha256 store now = .ok root) :
    BasisExact root.basisIdx root.state := by
  have empty : root.basisIdx = {} := by
    unfold sealGenesisLive at sealed
    exact finishLive_basis sealed
  rw [empty, FvapiProof.Store.N6Seal.finishLive_state sealed]
  exact ⟨rfl, rfl⟩

/-- A reconstructed (opened) root: the index = `BasisIndex.ofState` of its state, whose groups
passed `reconstruct`'s grouping guard. -/
theorem reconstruct_basis {hash : Hash} {limits : Limits}
    {current generation : Fvapi.Json.Value} {root : AnyRecordRef} {cache : ReadCache}
    {selected : List ObjectKey} {sealed : SealedRoot}
    (accepted : Fvapi.Store.Startup.reconstruct hash limits current generation root cache
      selected = .ok sealed) :
    BasisExact sealed.basisIdx sealed.state := by
  open FvapiProof.Store.StartupSound in
  unfold Fvapi.Store.Startup.reconstruct at accepted
  obtain ⟨-, accepted⟩ := guard_ok accepted
  obtain ⟨values, -, accepted⟩ := bind_ok.mp accepted
  obtain ⟨initial, -, accepted⟩ := bind_ok.mp accepted
  obtain ⟨⟨working, data⟩, -, accepted⟩ := bind_ok.mp accepted
  obtain ⟨-, accepted⟩ := guard_ok accepted
  obtain ⟨groups, accepted⟩ := guard_ok accepted
  obtain ⟨-, accepted⟩ := guard_ok accepted
  obtain ⟨-, accepted⟩ := guard_ok accepted
  obtain ⟨-, accepted⟩ := guard_ok accepted
  obtain ⟨-, accepted⟩ := guard_ok accepted
  obtain ⟨authority, -, accepted⟩ := bind_ok.mp accepted
  obtain ⟨requests, -, accepted⟩ := bind_ok.mp accepted
  obtain ⟨answers, -, accepted⟩ := bind_ok.mp accepted
  obtain ⟨changes, -, accepted⟩ := bind_ok.mp accepted
  obtain ⟨views, -, accepted⟩ := bind_ok.mp accepted
  simp only [pure, Except.pure, Except.ok.injEq] at accepted
  subst accepted
  exact ⟨rfl, Classical.not_not.mp groups⟩

/-- Both startup routes: the opened root's index is exact for its state. -/
theorem startup_basis {hash : Hash} {limits : Limits} {current : Bytes}
    {objects : ObjectObservations} {sealed : SealedRoot} {reads : List ObjectKey}
    (opened : startup hash limits current objects = (.ok sealed, reads)) :
    BasisExact sealed.basisIdx sealed.state := by
  obtain ⟨_, _, _, _, _, recon⟩ := FvapiProof.Store.LiveStartup.startup_reconstructs opened
  exact reconstruct_basis recon

/-- SW-A5's agreement: the twin over the observed root index = the frozen guard on every valid
serial prestate of an exact committed base. -/
theorem basisInvalidA5_eq {bi : BasisIndex} {base pre : State} (exact : BasisExact bi base)
    (stamped : Stamped base pre) (valid : (FvapiSpec.StoreModel.toState pre).Valid)
    (c : Command) :
    basisInvalidA5 (bi.observe (pre.authority.drop base.authority.length)) pre c =
      Decidable.decide (Fvapi.Store.basisInvalid pre c) :=
  (ctx_of exact stamped valid).elim fun _ ctx => ctx.invalid_eq c

end FvapiProof.Store.A5Basis
