import FvapiProof.Store.LiveSeal
import FvapiProof.Store.TraversalComplete
import FvapiProof.Store.SurfacePrivate

open private Fvapi.Store.objectCompare Fvapi.Store.objectAddress Fvapi.Store.CandidateData.objects
  from Fvapi.Store.Candidates

/-! Store walks SW-K1: the live set's operations (`add`, `bump`, the release cascade) and the
counting invariant that keeps it exact across seals. -/
namespace FvapiProof.Store.LiveCount

open Fvapi.Store FvapiProof.Store.LiveWalk

/-! ### The backing map -/

private instance : Ord (Bool × String) := lexOrd

private theorem object_compare_pair (first second : Bool × String) :
    Fvapi.Store.objectCompare first second = compare first second := by
  obtain ⟨first, a⟩ := first
  obtain ⟨second, b⟩ := second
  cases first <;> cases second <;> rfl

private instance : Std.TransCmp Fvapi.Store.objectCompare := by
  have same : Fvapi.Store.objectCompare = (compare : Bool × String → Bool × String → Ordering) :=
    funext fun first => funext fun second => object_compare_pair first second
  rw [same]
  infer_instance

private instance : Std.LawfulEqCmp Fvapi.Store.objectCompare := by
  have same : Fvapi.Store.objectCompare = (compare : Bool × String → Bool × String → Ordering) :=
    funext fun first => funext fun second => object_compare_pair first second
  rw [same]
  infer_instance

theorem observe_liveInsert (data : CandidateData) (key : ObjectKey) (bytes : Bytes)
    (other : ObjectKey) :
    (data.liveInsert key bytes).observe other =
      if key = other then .bytes bytes else data.observe other := by
  unfold CandidateData.liveInsert CandidateData.observe
  simp only [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert,
    Std.LawfulEqCmp.compare_eq_iff_eq, FvapiProof.Store.Startup.object_address_injective]
  by_cases same : key = other <;> simp [same]

theorem observe_liveErase (data : CandidateData) (key other : ObjectKey) :
    (data.liveErase key).observe other = if key = other then .missing else data.observe other := by
  unfold CandidateData.liveErase CandidateData.observe
  simp only [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_erase,
    Std.LawfulEqCmp.compare_eq_iff_eq, FvapiProof.Store.Startup.object_address_injective]
  by_cases same : key = other <;> simp [same]

/-! ### Entry lookups after each operation -/

theorem find_insert (live : LiveSet) (key other : ObjectKey) (entry : LiveEntry) :
    (live.map.insert (liveAddress key) entry).get? (liveAddress other) =
      if key = other then some entry else live.find? other := by
  simp only [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert,
    Std.LawfulEqCmp.compare_eq_iff_eq, live_address_injective, LiveSet.find?]

theorem find_erase (live : LiveSet) (key other : ObjectKey) :
    (live.map.erase (liveAddress key)).get? (liveAddress other) =
      if key = other then none else live.find? other := by
  simp only [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_erase,
    Std.LawfulEqCmp.compare_eq_iff_eq, live_address_injective, LiveSet.find?]

theorem find_add (live : LiveSet) (item : LiveNew) (other : ObjectKey) :
    (live.add item).find? other =
      if item.key = other then some ⟨item.ref, item.edges, 0⟩ else live.find? other := by
  unfold LiveSet.add
  exact find_insert live item.key other _

theorem backing_add (live : LiveSet) (item : LiveNew) (other : ObjectKey) :
    (live.add item).backing.observe other =
      if item.key = other then .bytes item.bytes else live.backing.observe other := by
  unfold LiveSet.add
  exact observe_liveInsert _ _ _ _

theorem find_bump (live : LiveSet) (key other : ObjectKey) :
    (live.bump key).find? other =
      if key = other then
        (live.find? key).map (fun entry => { entry with count := entry.count + 1 })
      else live.find? other := by
  unfold LiveSet.bump
  cases found : live.find? key with
  | none =>
    by_cases same : key = other
    · subst same
      simp [found]
    · simp [same]
  | some entry =>
    simp only [Option.map_some]
    exact find_insert live key other _

theorem bump_same (live : LiveSet) (key : ObjectKey) :
    (live.bump key).backing = live.backing ∧ (live.bump key).bytes = live.bytes ∧
      (live.bump key).objects = live.objects ∧ (live.bump key).edges = live.edges := by
  unfold LiveSet.bump
  cases live.find? key <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- `release`'s drop step, named. -/
def dropped (live : LiveSet) (key : ObjectKey) (entry : LiveEntry) : LiveSet :=
  { map := live.map.erase (liveAddress key)
    backing := live.backing.liveErase key
    bytes := live.bytes - entry.ref.bytes
    objects := live.objects - 1
    edges := live.edges - entry.edges.length }

/-- `release`'s lowering step, named. -/
def lowered (live : LiveSet) (key : ObjectKey) (entry : LiveEntry) : LiveSet :=
  { live with map := live.map.insert (liveAddress key) { entry with count := entry.count - 1 } }

theorem release_absent (fuel : Nat) (live : LiveSet) (key : ObjectKey) (rest : List ObjectKey)
    (absent : live.find? key = none) :
    LiveSet.release (fuel + 1) live (key :: rest) = LiveSet.release fuel live rest := by
  conv => lhs; unfold LiveSet.release
  simp [absent]

theorem release_drop (fuel : Nat) (live : LiveSet) (key : ObjectKey) (rest : List ObjectKey)
    (entry : LiveEntry) (found : live.find? key = some entry) (last : entry.count ≤ 1) :
    LiveSet.release (fuel + 1) live (key :: rest) =
      LiveSet.release fuel (dropped live key entry) (entry.edges.map objectKey ++ rest) := by
  conv => lhs; unfold LiveSet.release
  simp [found, last, dropped]

theorem release_lower (fuel : Nat) (live : LiveSet) (key : ObjectKey) (rest : List ObjectKey)
    (entry : LiveEntry) (found : live.find? key = some entry) (more : ¬ entry.count ≤ 1) :
    LiveSet.release (fuel + 1) live (key :: rest) =
      LiveSet.release fuel (lowered live key entry) rest := by
  conv => lhs; unfold LiveSet.release
  simp [found, more, lowered]

theorem find_dropped (live : LiveSet) (key other : ObjectKey) (entry : LiveEntry) :
    (dropped live key entry).find? other = if key = other then none else live.find? other := by
  unfold dropped LiveSet.find?
  exact find_erase live key other

theorem find_lowered (live : LiveSet) (key other : ObjectKey) (entry : LiveEntry) :
    (lowered live key entry).find? other =
      if key = other then some { entry with count := entry.count - 1 } else live.find? other := by
  unfold lowered LiveSet.find?
  exact find_insert live key other _

/-! ### Counting -/

/-- Edge occurrences of `key` among `edges`. -/
def hits (edges : List ObjectRef) (key : ObjectKey) : Nat :=
  edges.countP fun ref => objectKey ref == key

/-- The references `live` holds at `key` (none ⇒ `[]`). -/
def edgesOf (live : LiveSet) (key : ObjectKey) : List ObjectRef :=
  ((live.find? key).map LiveEntry.edges).getD []

/-- The stored length of `live`'s reference at `key` (none ⇒ 0). -/
def refBytes (live : LiveSet) (key : ObjectKey) : Nat :=
  ((live.find? key).map fun entry => entry.ref.bytes).getD 0

/-- Occurrences of `key` among the references of the entries at `keys`. -/
def occ (live : LiveSet) (keys : List ObjectKey) (key : ObjectKey) : Nat :=
  (keys.map fun parent => hits (edgesOf live parent) key).sum

/-- Reachability from `root` along `live`'s references. -/
inductive Reach (live : LiveSet) (root : ObjectKey) : ObjectKey → Prop
  | root : Reach live root root
  | edge {parent child : ObjectKey} : Reach live root parent →
      (∃ ref ∈ edgesOf live parent, objectKey ref = child) → Reach live root child

theorem count_map_key (edges : List ObjectRef) (key : ObjectKey) :
    (edges.map objectKey).count key = hits edges key := by
  unfold hits
  induction edges with
  | nil => rfl
  | cons head tail ih =>
    simp only [List.map_cons, List.count_cons, List.countP_cons, ih]

theorem sum_erase {α : Type} [DecidableEq α] (f : α → Nat) :
    ∀ {keys : List α} {key : α}, key ∈ keys →
      (keys.map f).sum = f key + ((keys.erase key).map f).sum
  | [], _, member => by cases member
  | head :: tail, key, member => by
    by_cases same : head = key
    · subst same
      simp
    · have inside : key ∈ tail := by
        rcases List.mem_cons.mp member with equal | inside
        · exact absurd equal.symm same
        · exact inside
      rw [List.erase_cons_tail (by simpa using same)]
      simp only [List.map_cons, List.sum_cons]
      rw [sum_erase f inside]
      omega

theorem hits_pos {edges : List ObjectRef} {key : ObjectKey} (positive : 0 < hits edges key) :
    ∃ ref ∈ edges, objectKey ref = key := by
  unfold hits at positive
  obtain ⟨ref, member, matched⟩ := List.countP_pos_iff.mp positive
  exact ⟨ref, member, by simpa using matched⟩

theorem hits_of_mem {edges : List ObjectRef} {key : ObjectKey} {ref : ObjectRef}
    (member : ref ∈ edges) (matched : objectKey ref = key) : 0 < hits edges key := by
  unfold hits
  exact List.countP_pos_iff.mpr ⟨ref, member, by simp [matched]⟩

theorem occ_pos {live : LiveSet} {keys : List ObjectKey} {key : ObjectKey}
    (positive : 0 < occ live keys key) :
    ∃ parent ∈ keys, 0 < hits (edgesOf live parent) key := by
  unfold occ at positive
  induction keys with
  | nil => simp at positive
  | cons head tail ih =>
    simp only [List.map_cons, List.sum_cons] at positive
    by_cases first : 0 < hits (edgesOf live head) key
    · exact ⟨head, List.mem_cons_self, first⟩
    · obtain ⟨parent, inside, hit⟩ := ih (by omega)
      exact ⟨parent, List.mem_cons_of_mem _ inside, hit⟩

theorem occ_ge {live : LiveSet} {keys : List ObjectKey} {key parent : ObjectKey}
    (member : parent ∈ keys) : hits (edgesOf live parent) key ≤ occ live keys key := by
  unfold occ
  exact FvapiProof.Store.Traversal.member_le_sum _ _ (List.mem_map.mpr ⟨parent, member, rfl⟩)

theorem reach_cases {live : LiveSet} {root key : ObjectKey} (reached : Reach live root key) :
    key = root ∨ ∃ parent, Reach live root parent ∧ ∃ ref ∈ edgesOf live parent,
      objectKey ref = key := by
  cases reached with
  | root => exact .inl rfl
  | edge previous edge => exact .inr ⟨_, previous, edge⟩

theorem edgesOf_contains {live : LiveSet} {key : ObjectKey} {ref : ObjectRef}
    (member : ref ∈ edgesOf live key) : live.contains key = true := by
  unfold edgesOf at member
  cases found : live.find? key with
  | none => rw [found] at member; cases member
  | some entry => exact contains_of_find found

/-- A release in progress against its starting set `base`: the present keys (`keys`, distinct),
each entry `base`'s reference + references with count = occurrences among the present entries +
the mark at `root` + the pending decrements (`work`), every count ≥ 1, every present key reachable
from `root` kept, the backing = `observe` on exactly the present keys, totals exact. -/
structure Inv (base : LiveSet) (observe : ObjectObservations) (root : ObjectKey) (live : LiveSet)
    (keys work : List ObjectKey) : Prop where
  nodup : keys.Nodup
  present : ∀ key, (∃ entry, live.find? key = some entry) ↔ key ∈ keys
  sub : ∀ key ∈ keys, base.contains key = true
  same : ∀ key entry, live.find? key = some entry →
    ∃ original, base.find? key = some original ∧ entry.ref = original.ref ∧
      entry.edges = original.edges
  counts : ∀ key entry, live.find? key = some entry →
    entry.count = occ base keys key + (if key = root then 1 else 0) + work.count key
  positive : ∀ key entry, live.find? key = some entry → 1 ≤ entry.count
  kept : ∀ key, Reach base root key → base.contains key = true → key ∈ keys
  backing : ∀ key, live.backing.observe key = if key ∈ keys then observe key else .missing
  bytes : live.bytes = (keys.map (refBytes base)).sum
  objects : live.objects = keys.length
  edges : live.edges = (keys.map fun key => (edgesOf base key).length).sum

theorem inv_absent {base : LiveSet} {observe : ObjectObservations} {root : ObjectKey}
    {live : LiveSet} {keys rest : List ObjectKey} {key : ObjectKey}
    (inv : Inv base observe root live keys (key :: rest)) (absent : live.find? key = none) :
    Inv base observe root live keys rest where
  nodup := inv.nodup
  present := inv.present
  sub := inv.sub
  same := inv.same
  counts := by
    intro other entry found
    have count := inv.counts other entry found
    have different : key ≠ other := by
      rintro rfl
      rw [absent] at found
      cases found
    rw [count, List.count_cons]
    simp [different]
  positive := inv.positive
  kept := inv.kept
  backing := inv.backing
  bytes := inv.bytes
  objects := inv.objects
  edges := inv.edges

theorem inv_lower {base : LiveSet} {observe : ObjectObservations} {root : ObjectKey}
    {live : LiveSet} {keys rest : List ObjectKey} {key : ObjectKey} {entry : LiveEntry}
    (inv : Inv base observe root live keys (key :: rest)) (found : live.find? key = some entry)
    (more : ¬ entry.count ≤ 1) : Inv base observe root (lowered live key entry) keys rest where
  nodup := inv.nodup
  present := by
    intro other
    rw [find_lowered]
    by_cases same : key = other
    · subst same
      simp only [↓reduceIte]
      exact ⟨fun _ => (inv.present key).mp ⟨entry, found⟩, fun _ => ⟨_, rfl⟩⟩
    · simp only [same, ↓reduceIte]
      exact inv.present other
  sub := inv.sub
  same := by
    intro other e lookup
    rw [find_lowered] at lookup
    by_cases same : key = other
    · subst same
      simp only [↓reduceIte, Option.some.injEq] at lookup
      subst lookup
      exact inv.same key entry found
    · simp only [same, ↓reduceIte] at lookup
      exact inv.same other e lookup
  counts := by
    intro other e lookup
    rw [find_lowered] at lookup
    by_cases same : key = other
    · subst same
      simp only [↓reduceIte, Option.some.injEq] at lookup
      subst lookup
      have count := inv.counts key entry found
      simp only [List.count_cons, beq_self_eq_true, ↓reduceIte] at count
      show entry.count - 1 = _
      omega
    · simp only [same, ↓reduceIte] at lookup
      have count := inv.counts other e lookup
      rw [count, List.count_cons]
      simp [same]
  positive := by
    intro other e lookup
    rw [find_lowered] at lookup
    by_cases same : key = other
    · subst same
      simp only [↓reduceIte, Option.some.injEq] at lookup
      subst lookup
      show 1 ≤ entry.count - 1
      omega
    · simp only [same, ↓reduceIte] at lookup
      exact inv.positive other e lookup
  kept := inv.kept
  backing := inv.backing
  bytes := inv.bytes
  objects := inv.objects
  edges := inv.edges

theorem inv_drop {base : LiveSet} {observe : ObjectObservations} {root : ObjectKey}
    {live : LiveSet} {keys rest : List ObjectKey} {key : ObjectKey} {entry : LiveEntry}
    (inv : Inv base observe root live keys (key :: rest)) (found : live.find? key = some entry)
    (last : entry.count ≤ 1) :
    Inv base observe root (dropped live key entry) (keys.erase key)
      (entry.edges.map objectKey ++ rest) := by
  have member : key ∈ keys := (inv.present key).mp ⟨entry, found⟩
  have count := inv.counts key entry found
  have pos := inv.positive key entry found
  simp only [List.count_cons, beq_self_eq_true, ↓reduceIte] at count
  have noOcc : occ base keys key = 0 := by split at count <;> omega
  have notRoot : key ≠ root := by
    intro same
    simp only [same, ↓reduceIte] at count
    omega
  obtain ⟨original, originalAt, sameRef, sameEdges⟩ := inv.same key entry found
  have edgesAt : entry.edges = edgesOf base key := by simp [edgesOf, originalAt, sameEdges]
  have bytesAt : entry.ref.bytes = refBytes base key := by simp [refBytes, originalAt, sameRef]
  have absentAfter : key ∉ keys.erase key := inv.nodup.not_mem_erase
  have memErase : ∀ other, other ≠ key → (other ∈ keys.erase key ↔ other ∈ keys) :=
    fun other different => List.mem_erase_of_ne different
  refine ⟨inv.nodup.erase key, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro other
    rw [find_dropped]
    by_cases same : key = other
    · subst same
      simp only [↓reduceIte, reduceCtorEq, exists_false, false_iff]
      exact absentAfter
    · simp only [same, ↓reduceIte]
      rw [memErase other (Ne.symm same)]
      exact inv.present other
  · intro other inside
    exact inv.sub other (List.mem_of_mem_erase inside)
  · intro other e lookup
    rw [find_dropped] at lookup
    by_cases same : key = other
    · simp [same] at lookup
    · simp only [same, ↓reduceIte] at lookup
      exact inv.same other e lookup
  · intro other e lookup
    rw [find_dropped] at lookup
    by_cases same : key = other
    · simp [same] at lookup
    · simp only [same, ↓reduceIte] at lookup
      have before := inv.counts other e lookup
      have splitOcc : occ base keys other =
          hits (edgesOf base key) other + occ base (keys.erase key) other := by
        unfold occ
        exact sum_erase (fun parent => hits (edgesOf base parent) other) member
      rw [before, splitOcc, List.count_cons, List.count_append, count_map_key, edgesAt]
      simp only [beq_iff_eq, same, ↓reduceIte]
      omega
  · intro other e lookup
    rw [find_dropped] at lookup
    by_cases same : key = other
    · simp [same] at lookup
    · simp only [same, ↓reduceIte] at lookup
      exact inv.positive other e lookup
  · intro other reached contained
    have inside := inv.kept other reached contained
    by_cases same : other = key
    · subst same
      exfalso
      rcases reach_cases reached with isRoot | ⟨parent, near, ref, edge, matched⟩
      · exact notRoot isRoot
      · have parentIn := inv.kept parent near (edgesOf_contains edge)
        have hit := hits_of_mem edge matched
        have bound := occ_ge (live := base) (key := other) parentIn
        omega
    · exact (memErase other same).mpr inside
  · intro other
    show (live.backing.liveErase key).observe other = _
    rw [FvapiProof.Store.LiveCount.observe_liveErase, inv.backing other]
    by_cases same : key = other
    · subst same
      simp [absentAfter]
    · simp only [same, ↓reduceIte]
      by_cases inside : other ∈ keys
      · have kept : other ∈ keys.erase key := (memErase other (Ne.symm same)).mpr inside
        simp [inside, kept]
      · have gone : other ∉ keys.erase key := fun h => inside ((memErase other (Ne.symm same)).mp h)
        simp [inside, gone]
  · show live.bytes - entry.ref.bytes = _
    rw [inv.bytes, bytesAt, sum_erase (refBytes base) member]
    omega
  · show live.objects - 1 = _
    rw [inv.objects, List.length_erase_of_mem member]
  · show live.edges - entry.edges.length = _
    rw [inv.edges, edgesAt, sum_erase (fun key => (edgesOf base key).length) member]
    omega

theorem release_cascade {base : LiveSet} {observe : ObjectObservations} {root : ObjectKey} :
    ∀ (fuel : Nat) (live : LiveSet) (keys work : List ObjectKey),
      Inv base observe root live keys work →
      work.length + (keys.map fun key => (edgesOf base key).length).sum ≤ fuel →
      ∃ kept, Inv base observe root (LiveSet.release fuel live work) kept []
  | 0, live, keys, work, inv, bound => by
    have empty : work = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst empty
    exact ⟨keys, by simpa [LiveSet.release] using inv⟩
  | fuel + 1, live, keys, [], inv, _ => ⟨keys, by simpa [LiveSet.release] using inv⟩
  | fuel + 1, live, keys, key :: rest, inv, bound => by
    cases found : live.find? key with
    | none =>
      rw [release_absent fuel live key rest found]
      exact release_cascade fuel live keys rest (inv_absent inv found)
        (by simp only [List.length_cons] at bound; omega)
    | some entry =>
      by_cases last : entry.count ≤ 1
      · rw [release_drop fuel live key rest entry found last]
        have member : key ∈ keys := (inv.present key).mp ⟨entry, found⟩
        obtain ⟨original, originalAt, -, sameEdges⟩ := inv.same key entry found
        have edgesAt : entry.edges = edgesOf base key := by simp [edgesOf, originalAt, sameEdges]
        have split := sum_erase (fun key => (edgesOf base key).length) member
        refine release_cascade fuel _ (keys.erase key) _ (inv_drop inv found last) ?_
        simp only [List.length_append, List.length_map, List.length_cons] at bound ⊢
        rw [edgesAt]
        omega
      · rw [release_lower fuel live key rest entry found last]
        exact release_cascade fuel _ keys rest (inv_lower inv found last)
          (by simp only [List.length_cons] at bound; omega)

/-- A finished release keeps exactly the starting keys reachable from `root`, given ranks that
descend along every reference of an unreachable starting key. -/
theorem cascade_exact {base : LiveSet} {observe : ObjectObservations} {root : ObjectKey}
    {live : LiveSet} {kept : List ObjectKey} (inv : Inv base observe root live kept [])
    (rank : ObjectKey → Nat)
    (descend : ∀ parent, base.contains parent = true → ¬ Reach base root parent →
      ∀ ref ∈ edgesOf base parent, rank (objectKey ref) < rank parent) :
    ∀ key, key ∈ kept ↔ base.contains key = true ∧ Reach base root key := by
  have step : ∀ key ∈ kept, ¬ Reach base root key →
      ∃ parent ∈ kept, ¬ Reach base root parent ∧ rank key < rank parent := by
    intro key member far
    obtain ⟨entry, found⟩ := (inv.present key).mpr member
    have count := inv.counts key entry found
    have pos := inv.positive key entry found
    have notRoot : key ≠ root := fun same => far (same ▸ Reach.root)
    simp only [notRoot, ↓reduceIte, List.count_nil] at count
    obtain ⟨parent, parentIn, hit⟩ := occ_pos (live := base) (keys := kept) (key := key)
      (by omega)
    obtain ⟨ref, edge, matched⟩ := hits_pos hit
    have parentFar : ¬ Reach base root parent := fun near =>
      far (Reach.edge near ⟨ref, edge, matched⟩)
    refine ⟨parent, parentIn, parentFar, ?_⟩
    have := descend parent (inv.sub parent parentIn) parentFar ref edge
    rw [matched] at this
    exact this
  have bound : ∀ key ∈ kept, rank key ≤ (kept.map rank).sum := fun key member =>
    FvapiProof.Store.Traversal.member_le_sum _ _ (List.mem_map.mpr ⟨key, member, rfl⟩)
  have descent : ∀ d, ∀ key ∈ kept, ¬ Reach base root key →
      (kept.map rank).sum ≤ rank key + d → False := by
    intro d
    induction d with
    | zero =>
      intro key member far high
      obtain ⟨parent, parentIn, -, above⟩ := step key member far
      have := bound parent parentIn
      omega
    | succ d ih =>
      intro key member far high
      obtain ⟨parent, parentIn, parentFar, above⟩ := step key member far
      exact ih parent parentIn parentFar (by omega)
  intro key
  constructor
  · intro member
    refine ⟨inv.sub key member, ?_⟩
    exact Classical.byContradiction fun far =>
      descent (kept.map rank).sum key member far (Nat.le_add_left _ _)
  · rintro ⟨contained, reached⟩
    exact inv.kept key reached contained

end FvapiProof.Store.LiveCount
