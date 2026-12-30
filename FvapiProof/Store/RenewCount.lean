import FvapiProof.Store.RenewWalk

open private Fvapi.Store.objectAddress Fvapi.Store.CandidateData.objects
  Fvapi.Store.CandidateData.logical from Fvapi.Store.Candidates

/-! Cost close C2: counting the changed references alone (`advanceRenewed`) leaves the very live set
that counting every reference leaves (`advance`). The replaced objects go first; their shared
references then stand for their next versions'. Both runs end in the counting invariant over the
same starting set with the same keys kept, and that fixes a live set. -/
namespace FvapiProof.Store.RenewCount

open Fvapi.Store FvapiProof.Store.LiveWalk FvapiProof.Store.LiveCount FvapiProof.Store.LiveExact
  FvapiProof.Store.RenewWalk

/-! ### A finished count fixes the set -/

theorem address_key (address : Bool × String) : ∃ key, liveAddress key = address := by
  obtain ⟨record, hex⟩ := address
  cases record
  · exact ⟨⟨.blob, ⟨hex⟩⟩, rfl⟩
  · exact ⟨⟨.record, ⟨hex⟩⟩, rfl⟩

theorem map_of_find {first second : LiveSet} (same : ∀ key, first.find? key = second.find? key) :
    first.map = second.map := by
  apply Std.ExtTreeMap.ext_getElem?
  intro address
  obtain ⟨key, rfl⟩ := address_key address
  exact same key

theorem data_of_observe {first second : CandidateData}
    (same : ∀ key, first.observe key = second.observe key)
    (logical : Fvapi.Store.CandidateData.logical first =
      Fvapi.Store.CandidateData.logical second) : first = second := by
  have objects : Fvapi.Store.CandidateData.objects first =
      Fvapi.Store.CandidateData.objects second := by
    apply Std.ExtTreeMap.ext_getElem?
    intro address
    obtain ⟨key, rfl⟩ := address_key address
    have at' := same key
    unfold CandidateData.observe at at'
    change (((Fvapi.Store.CandidateData.objects first)[liveAddress key]?).map SourceRead.bytes).getD
      .missing = (((Fvapi.Store.CandidateData.objects second)[liveAddress key]?).map
        SourceRead.bytes).getD .missing at at'
    cases one : (Fvapi.Store.CandidateData.objects first)[liveAddress key]? <;>
      cases two : (Fvapi.Store.CandidateData.objects second)[liveAddress key]? <;>
      simp_all
  cases first
  cases second
  cases objects
  cases logical
  rfl

theorem finished_unique {base : LiveSet} {observe : ObjectObservations} {root : ObjectKey}
    {a b : LiveSet} {first second : List ObjectKey} (one : Inv base observe root a first [])
    (two : Inv base observe root b second []) (same : ∀ key, key ∈ first ↔ key ∈ second)
    (logical : Fvapi.Store.CandidateData.logical a.backing =
      Fvapi.Store.CandidateData.logical b.backing) : a = b := by
  have perm : first.Perm second := (List.perm_ext_iff_of_nodup one.nodup two.nodup).mpr same
  have finds : ∀ key, a.find? key = b.find? key := by
    intro key
    cases ha : a.find? key with
    | none =>
      cases hb : b.find? key with
      | none => rfl
      | some entry =>
        obtain ⟨other, found⟩ :=
          (one.present key).mpr ((same key).mpr ((two.present key).mp ⟨entry, hb⟩))
        rw [ha] at found
        cases found
    | some entry =>
      obtain ⟨other, hb⟩ :=
        (two.present key).mpr ((same key).mp ((one.present key).mp ⟨entry, ha⟩))
      obtain ⟨original, baseAt, refA, edgesA⟩ := one.same key entry ha
      obtain ⟨original', baseAt', refB, edgesB⟩ := two.same key other hb
      rw [baseAt] at baseAt'
      cases baseAt'
      have countA := one.counts key entry ha
      have countB := two.counts key other hb
      have occSame : occ base first key = occ base second key := (perm.map _).sum_nat
      rw [hb]
      cases entry
      cases other
      simp only at refA refB edgesA edgesB countA countB
      simp [refA, refB, edgesA, edgesB, countA, countB, occSame]
  have maps := map_of_find finds
  have backings : a.backing = b.backing := by
    refine data_of_observe (fun key => ?_) logical
    rw [one.backing key, two.backing key]
    simp only [same key]
  have bytes : a.bytes = b.bytes := by
    rw [one.bytes, two.bytes]
    exact (perm.map _).sum_nat
  have objects : a.objects = b.objects := by rw [one.objects, two.objects, perm.length_eq]
  have edges : a.edges = b.edges := by
    rw [one.edges, two.edges]
    exact (perm.map _).sum_nat
  cases a
  cases b
  simp_all

/-! ### The logical bindings stay -/

theorem bump_logical (live : LiveSet) (key : ObjectKey) :
    (live.bump key).backing = live.backing := (bump_same live key).1

theorem add_logical (items : List LiveNew) : ∀ live : LiveSet,
    Fvapi.Store.CandidateData.logical (items.foldl LiveSet.add live).backing =
      Fvapi.Store.CandidateData.logical live.backing := by
  induction items with
  | nil => intro live; rfl
  | cons item rest ih => intro live; rw [List.foldl_cons, ih]; rfl

theorem release_logical : ∀ (fuel : Nat) (live : LiveSet) (work : List ObjectKey),
    Fvapi.Store.CandidateData.logical (LiveSet.release fuel live work).backing =
      Fvapi.Store.CandidateData.logical live.backing
  | 0, _, _ => by simp [LiveSet.release]
  | _ + 1, _, [] => by simp [LiveSet.release]
  | fuel + 1, live, key :: rest => by
    cases found : live.find? key with
    | none => rw [release_absent fuel live key rest found, release_logical fuel]
    | some entry =>
      by_cases last : entry.count ≤ 1
      · rw [release_drop fuel live key rest entry found last, release_logical fuel]
        rfl
      · rw [release_lower fuel live key rest entry found last, release_logical fuel]
        rfl

/-! ### The replaced objects leave -/

theorem drop_present {live : LiveSet} {key : ObjectKey} {entry : LiveEntry}
    (found : live.find? key = some entry) : live.drop key = dropped live key entry := by
  unfold LiveSet.drop
  rw [found]
  rfl

theorem drops : ∀ (olds : List ObjectKey) (live : LiveSet), olds.Nodup →
    (∀ old ∈ olds, ∃ entry, live.find? old = some entry) →
    (∀ key, (olds.foldl LiveSet.drop live).find? key =
      if key ∈ olds then none else live.find? key) ∧
    (∀ key, (olds.foldl LiveSet.drop live).backing.observe key =
      if key ∈ olds then .missing else live.backing.observe key) ∧
    (olds.foldl LiveSet.drop live).bytes = live.bytes - (olds.map (refBytes live)).sum ∧
    (olds.foldl LiveSet.drop live).objects = live.objects - olds.length ∧
    (olds.foldl LiveSet.drop live).edges =
      live.edges - (olds.map fun old => (edgesOf live old).length).sum ∧
    Fvapi.Store.CandidateData.logical (olds.foldl LiveSet.drop live).backing =
      Fvapi.Store.CandidateData.logical live.backing
  | [], live, _, _ => by simp
  | old :: rest, live, unique, present => by
    obtain ⟨absent, tail⟩ := List.nodup_cons.mp unique
    obtain ⟨entry, found⟩ := present old List.mem_cons_self
    have step := drop_present found
    have others : ∀ other ∈ rest, (live.drop old).find? other = live.find? other := by
      intro other inside
      rw [step, find_dropped]
      have : old ≠ other := fun same => absent (same ▸ inside)
      simp [this]
    obtain ⟨finds, backs, bytes, objects, edges, logical⟩ := drops rest (live.drop old) tail
      (fun other inside => by
        rw [others other inside]
        exact present other (List.mem_cons_of_mem _ inside))
    have bytesSame : rest.map (refBytes (live.drop old)) = rest.map (refBytes live) :=
      List.map_congr_left fun other inside => by simp only [refBytes, others other inside]
    have edgesSame : (rest.map fun other => (edgesOf (live.drop old) other).length) =
        rest.map fun other => (edgesOf live other).length :=
      List.map_congr_left fun other inside => by simp only [edgesOf, others other inside]
    have headBytes : refBytes live old = entry.ref.bytes := by simp [refBytes, found]
    have headEdges : edgesOf live old = entry.edges := by simp [edgesOf, found]
    refine ⟨fun key => ?_, fun key => ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.foldl_cons, finds key, step, find_dropped]
      by_cases first : old = key
      · subst first
        simp [absent]
      · have : key ≠ old := fun same => first same.symm
        simp [first, this]
    · rw [List.foldl_cons, backs key, step]
      show (if key ∈ rest then _ else (live.backing.liveErase old).observe key) = _
      rw [observe_liveErase]
      by_cases first : old = key
      · subst first
        simp [absent]
      · have : key ≠ old := fun same => first same.symm
        simp [first, this]
    · rw [List.foldl_cons, bytes, bytesSame, step]
      show live.bytes - entry.ref.bytes - _ = _
      simp only [List.map_cons, List.sum_cons, headBytes]
      omega
    · rw [List.foldl_cons, objects, step]
      show live.objects - 1 - _ = _
      simp only [List.length_cons]
      omega
    · rw [List.foldl_cons, edges, edgesSame, step]
      show live.edges - entry.edges.length - _ = _
      simp only [List.map_cons, List.sum_cons, headEdges]
      omega
    · rw [List.foldl_cons, logical, step]
      rfl

/-! ### What the shared references save -/

/-- The replaced objects. -/
def oldsOf (found : List Renewal) : List ObjectKey := found.filterMap Renewal.old

/-- The replaced objects' references that no next version has. -/
def goneOf (found : List Renewal) : List ObjectKey :=
  found.flatMap fun renewal => renewal.gone.map objectKey

theorem hits_append (first second : List ObjectRef) (key : ObjectKey) :
    hits (first ++ second) key = hits first key + hits second key := by
  unfold hits
  exact List.countP_append

theorem gone_count (key : ObjectKey) : ∀ found : List Renewal,
    (goneOf found).count key = (found.map fun r => hits r.gone key).sum
  | [] => rfl
  | r :: rest => by
    have tail := gone_count key rest
    unfold goneOf at tail ⊢
    rw [List.flatMap_cons, List.count_append, count_map_key, tail, List.map_cons, List.sum_cons]

/-- Per renewal + key: the old object's references + the counted ones = the new object's + the ones
given up. -/
theorem balance {live : LiveSet} (key : ObjectKey) : ∀ {found : List Renewal},
    (∀ r ∈ found, RenewalOk live r) →
    ((oldsOf found).map fun old => hits (edgesOf live old) key).sum +
        (found.map fun r => hits r.changed key).sum =
      (found.map fun r => hits r.item.edges key).sum + (found.map fun r => hits r.gone key).sum
  | [], _ => rfl
  | r :: rest, okay => by
    have tail := balance key (found := rest) fun other inside =>
      okay other (List.mem_cons_of_mem _ inside)
    obtain ⟨shared, split, old⟩ := okay r List.mem_cons_self
    unfold oldsOf at tail ⊢
    simp only [List.map_cons, List.sum_cons, split, hits_append]
    cases oldAt : r.old with
    | none =>
      rw [oldAt] at old
      obtain ⟨rfl, gone⟩ := old
      rw [List.filterMap_cons_none oldAt, gone]
      simp only [hits, List.countP_nil] at tail ⊢
      omega
    | some key' =>
      rw [oldAt] at old
      obtain ⟨entry, held, edges⟩ := old
      have edgesAt : edgesOf live key' = shared ++ r.gone := by simp [edgesOf, held, edges]
      rw [List.filterMap_cons_some oldAt]
      simp only [List.map_cons, List.sum_cons, edgesAt, hits_append]
      omega

/-! ### The replaced objects leave together -/

/-- `replaceable`, read. -/
structure Leaving (live : LiveSet) (found : List Renewal) (newRoot oldRoot : ObjectKey) : Prop where
  nodup : (oldRoot :: oldsOf found).Nodup
  newOut : newRoot ∉ oldRoot :: oldsOf found
  single : ∀ key ∈ oldRoot :: oldsOf found, ∃ entry, live.find? key = some entry ∧ entry.count ≤ 1
  held : ∀ old ∈ oldsOf found, 0 < hits (edgesOf live oldRoot) old + (goneOf found).count old
  clear : ∀ r ∈ found, ∀ ref ∈ r.changed, objectKey ref ∉ oldRoot :: oldsOf found

theorem leaving_of {live : LiveSet} {found : List Renewal} {newRoot oldRoot : ObjectKey}
    (can : live.replaceable found newRoot oldRoot (oldsOf found) (goneOf found) = true) :
    Leaving live found newRoot oldRoot := by
  unfold LiveSet.replaceable at can
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true,
    Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at can
  obtain ⟨⟨⟨⟨nodup, newOut⟩, single⟩, held⟩, clear⟩ := can
  refine ⟨nodup, by simpa using newOut, ?_, ?_, ?_⟩
  · intro key inside
    have one := single key inside
    cases found' : live.find? key with
    | none => simp [found'] at one
    | some entry => exact ⟨entry, rfl, by simpa [found'] using one⟩
  · intro old inside
    rcases held old inside with gone | ⟨ref, member, same⟩
    · have := List.count_pos_iff.mpr (List.contains_iff_mem.mp gone)
      omega
    · have := hits_of_mem (edges := edgesOf live oldRoot) member same
      omega
  · intro r inside ref member
    simpa using clear r inside ref member

section Renewed
variable {hash : Hash} {observe : ObjectObservations} {live : LiveSet} {found : List Renewal}
  {newRoot oldRoot : ObjectKey} {keys : List ObjectKey}

/-- The old keys that stay for the release. -/
def leftOf (found : List Renewal) (keys : List ObjectKey) : List ObjectKey :=
  keys.filter fun key => decide (key ∉ oldsOf found)

theorem mem_left {key : ObjectKey} :
    key ∈ leftOf found keys ↔ key ∈ keys ∧ key ∉ oldsOf found := by
  simp [leftOf]

/-- The rooted set `advanceRenewed` releases from. -/
def rootedOf (live : LiveSet) (found : List Renewal) (newRoot : ObjectKey) : LiveSet :=
  (countAll (found.map fun r => { r.item with edges := r.changed })
    ((found.map Renewal.item).foldl LiveSet.add ((oldsOf found).foldl LiveSet.drop live))).bump
    newRoot

theorem split_perm (nodup : keys.Nodup) (unique : (oldsOf found).Nodup)
    (within : ∀ old ∈ oldsOf found, old ∈ keys) :
    keys.Perm (oldsOf found ++ leftOf found keys) := by
  refine (List.perm_ext_iff_of_nodup nodup ?_).mpr fun key => ?_
  · rw [List.nodup_append]
    refine ⟨unique, nodup.filter _, ?_⟩
    intro a inside b member same
    exact (mem_left.mp member).2 (same ▸ inside)
  · rw [List.mem_append, mem_left]
    by_cases inside : key ∈ oldsOf found
    · simp [inside, within key inside]
    · simp [inside]

theorem sum_split (perm : keys.Perm (oldsOf found ++ leftOf found keys)) (f : ObjectKey → Nat) :
    (keys.map f).sum = ((oldsOf found).map f).sum + ((leftOf found keys).map f).sum := by
  rw [(perm.map f).sum_nat, List.map_append, List.sum_append]

theorem renewed_inv
    (start : Start hash observe live (found.map Renewal.item) newRoot oldRoot keys)
    (okay : ∀ r ∈ found, RenewalOk live r) (leaving : Leaving live found newRoot oldRoot) :
    Inv (startOf live (found.map Renewal.item) newRoot) observe newRoot
      (rootedOf live found newRoot)
      (leftOf found keys ++ (found.map Renewal.item).map LiveNew.key)
      (oldRoot :: goneOf found) := by
  have exact := start.exact
  obtain ⟨rootOut, unique⟩ := List.nodup_cons.mp leaving.nodup
  have within : ∀ old ∈ oldsOf found, old ∈ keys := fun old inside => by
    obtain ⟨entry, held, -⟩ := leaving.single old (List.mem_cons_of_mem _ inside)
    exact (exact.support old).mp ⟨entry, held⟩
  have leftIn : ∀ key ∈ leftOf found keys, key ∈ keys := fun key inside => (mem_left.mp inside).1
  have perm := split_perm exact.nodup unique within
  have split := sum_split perm
  obtain ⟨dropFind, dropBack, dropBytes, dropObjects, dropEdges, -⟩ := drops (oldsOf found) live
    unique (fun old inside => by
      obtain ⟨entry, held, -⟩ := leaving.single old (List.mem_cons_of_mem _ inside)
      exact ⟨entry, held⟩)
  have addedNew : ∀ item ∈ found.map Renewal.item,
      ((found.map Renewal.item).foldl LiveSet.add
        ((oldsOf found).foldl LiveSet.drop live)).find? item.key = some ⟨item.ref, item.edges, 0⟩ :=
    fun item member => find_foldl_add_mem _ _ item member start.unique
  have addedOld : ∀ key, key ∉ (found.map Renewal.item).map LiveNew.key →
      ((found.map Renewal.item).foldl LiveSet.add
        ((oldsOf found).foldl LiveSet.drop live)).find? key =
        if key ∈ oldsOf found then none else live.find? key := fun key absent => by
    rw [find_added_old absent, dropFind key]
  have countedSum : ∀ key, ((found.map fun r => { r.item with edges := r.changed }).map
      fun item => hits item.edges key).sum = (found.map fun r => hits r.changed key).sum := by
    intro key
    rw [List.map_map]
    rfl
  have itemSum : ∀ key, ((found.map Renewal.item).map fun item => hits item.edges key).sum =
      (found.map fun r => hits r.item.edges key).sum := by
    intro key
    rw [List.map_map]
    rfl
  have occBase : ∀ key, occ (startOf live (found.map Renewal.item) newRoot)
      (leftOf found keys ++ (found.map Renewal.item).map LiveNew.key) key =
      occ live (leftOf found keys) key + (found.map fun r => hits r.item.edges key).sum := by
    intro key
    rw [occ_append, start.occ_old leftIn, start.occ_new, itemSum]
  have occKeys : ∀ key, occ live keys key =
      ((oldsOf found).map fun old => hits (edgesOf live old) key).sum +
        occ live (leftOf found keys) key := fun key => split _
  have rootedFind := fun key => find_rooted ((found.map Renewal.item).foldl LiveSet.add
    ((oldsOf found).foldl LiveSet.drop live))
    (found.map fun r => { r.item with edges := r.changed }) newRoot key
  have work : ∀ key, (oldRoot :: goneOf found).count key =
      (found.map fun r => hits r.gone key).sum + if oldRoot = key then 1 else 0 := by
    intro key
    rw [List.count_cons, gone_count]
    simp only [beq_iff_eq]
  have presentIff : ∀ key, (∃ entry, (rootedOf live found newRoot).find? key = some entry) ↔
      key ∈ leftOf found keys ++ (found.map Renewal.item).map LiveNew.key := by
    intro key
    unfold rootedOf
    rw [rootedFind key, List.mem_append]
    by_cases inFound : key ∈ (found.map Renewal.item).map LiveNew.key
    · obtain ⟨item, member, rfl⟩ := List.mem_map.mp inFound
      rw [addedNew item member]
      exact ⟨fun _ => .inr inFound, fun _ => ⟨_, rfl⟩⟩
    · rw [addedOld key inFound, mem_left]
      by_cases gone : key ∈ oldsOf found
      · simp only [gone, ↓reduceIte, Option.map_none, reduceCtorEq, exists_false,
          not_true_eq_false, and_false, inFound, or_self]
      · simp only [gone, ↓reduceIte, inFound, or_false, not_false_eq_true, and_true,
          Option.map_eq_some_iff]
        constructor
        · rintro ⟨_, original, held, -⟩
          exact (exact.support key).mp ⟨original, held⟩
        · intro inside
          obtain ⟨original, held⟩ := (exact.support key).mpr inside
          exact ⟨_, original, held, rfl⟩
  refine ⟨?_, presentIff, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨exact.nodup.filter _, start.unique, ?_⟩
    intro a inside b member same
    exact start.apart (leftIn a inside) (same ▸ member)
  · intro key inside
    refine start.inv.sub key (List.mem_append.mpr ?_)
    rcases List.mem_append.mp inside with old | new
    · exact .inl (leftIn key old)
    · exact .inr new
  · intro key entry lookup
    unfold rootedOf at lookup
    rw [rootedFind key] at lookup
    by_cases inFound : key ∈ (found.map Renewal.item).map LiveNew.key
    · obtain ⟨item, member, rfl⟩ := List.mem_map.mp inFound
      rw [addedNew item member] at lookup
      simp only [Option.map_some, Option.some.injEq] at lookup
      subst lookup
      rw [find_startOf, find_foldl_add_mem _ live item member start.unique]
      exact ⟨_, rfl, rfl, rfl⟩
    · rw [addedOld key inFound] at lookup
      by_cases gone : key ∈ oldsOf found
      · simp [gone] at lookup
      · simp only [gone, ↓reduceIte] at lookup
        obtain ⟨original, held, rfl⟩ := Option.map_eq_some_iff.mp lookup
        rw [find_startOf, find_added_old inFound, held]
        exact ⟨_, rfl, rfl, rfl⟩
  · intro key entry lookup
    have balanced := balance key okay
    unfold rootedOf at lookup
    rw [rootedFind key, countedSum] at lookup
    rw [occBase key, work key]
    by_cases inFound : key ∈ (found.map Renewal.item).map LiveNew.key
    · have outside : key ∉ keys := fun inside => start.apart inside inFound
      have oldsZero := start.occ_fresh within key outside
      have leftZero := start.occ_fresh leftIn key outside
      have notOld : ¬ oldRoot = key := fun same => outside (same ▸ start.oldIn)
      unfold occ at oldsZero
      obtain ⟨item, member, rfl⟩ := List.mem_map.mp inFound
      rw [addedNew item member] at lookup
      simp only [Option.map_some, Option.some.injEq] at lookup
      subst lookup
      simp only [notOld, ↓reduceIte]
      omega
    · rw [addedOld key inFound] at lookup
      by_cases gone : key ∈ oldsOf found
      · simp [gone] at lookup
      · simp only [gone, ↓reduceIte] at lookup
        obtain ⟨original, held, rfl⟩ := Option.map_eq_some_iff.mp lookup
        have count := exact.counts key original held
        rw [occKeys key] at count
        simp only
        by_cases isOld : oldRoot = key
        · subst isOld
          simp only [↓reduceIte] at count ⊢
          omega
        · have : ¬ key = oldRoot := fun same => isOld same.symm
          simp only [this, isOld, ↓reduceIte] at count ⊢
          omega
  · intro key entry lookup
    have balanced := balance key okay
    unfold rootedOf at lookup
    rw [rootedFind key, countedSum] at lookup
    by_cases inFound : key ∈ (found.map Renewal.item).map LiveNew.key
    · have outside : key ∉ keys := fun inside => start.apart inside inFound
      have oldsZero := start.occ_fresh within key outside
      unfold occ at oldsZero
      obtain ⟨item, member, rfl⟩ := List.mem_map.mp inFound
      rw [addedNew item member] at lookup
      simp only [Option.map_some, Option.some.injEq] at lookup
      subst lookup
      by_cases isRoot : item.key = newRoot
      · simp [isRoot]
      · obtain ⟨parent, parentIn, hit⟩ := start.parents item member isRoot
        have bound := FvapiProof.Store.Traversal.member_le_sum
          ((found.map Renewal.item).map fun item' => hits item'.edges item.key)
          (hits parent.edges item.key) (List.mem_map.mpr ⟨parent, parentIn, rfl⟩)
        rw [itemSum] at bound
        simp only
        omega
    · rw [addedOld key inFound] at lookup
      by_cases gone : key ∈ oldsOf found
      · simp [gone] at lookup
      · simp only [gone, ↓reduceIte] at lookup
        obtain ⟨original, held, rfl⟩ := Option.map_eq_some_iff.mp lookup
        have := exact.positive key original held
        simp only
        omega
  · -- No leaving key is reachable from the new root.
    have rootLeft : oldRoot ∈ leftOf found keys := mem_left.mpr ⟨start.oldIn, rootOut⟩
    have apart : ∀ key ∈ oldRoot :: oldsOf found,
        occ live ((leftOf found keys).erase oldRoot) key = 0 ∧
          (found.map fun r => hits r.item.edges key).sum = 0 := by
      intro key inside
      have balanced := balance key okay
      have changedZero : (found.map fun r => hits r.changed key).sum = 0 := by
        apply sum_map_zero
        intro r member
        unfold hits
        apply List.countP_eq_zero.mpr
        intro ref edge matched
        simp only [beq_iff_eq] at matched
        exact leaving.clear r member ref edge (matched ▸ inside)
      obtain ⟨entry, held, last⟩ := leaving.single key inside
      have count := exact.counts key entry held
      have leftSplit : occ live (leftOf found keys) key = hits (edgesOf live oldRoot) key +
          occ live ((leftOf found keys).erase oldRoot) key := by
        unfold occ
        exact sum_erase (fun parent => hits (edgesOf live parent) key) rootLeft
      rw [occKeys key, leftSplit] at count
      rcases List.mem_cons.mp inside with isRoot | isOld
      · subst isRoot
        simp only [↓reduceIte] at count
        exact ⟨by omega, by omega⟩
      · have notRoot : ¬ key = oldRoot := fun same => rootOut (same ▸ isOld)
        have holder := leaving.held key isOld
        rw [gone_count] at holder
        simp only [notRoot, ↓reduceIte] at count
        exact ⟨by omega, by omega⟩
    have far : ∀ key, Reach (startOf live (found.map Renewal.item) newRoot) newRoot key →
        key ∉ oldRoot :: oldsOf found := by
      intro key reached
      induction reached with
      | root => exact leaving.newOut
      | @edge parent child previous edge ih =>
        obtain ⟨ref, member, same⟩ := edge
        intro inside
        obtain ⟨leftZero, itemZero⟩ := apart child inside
        have hit := hits_of_mem member same
        have contained := edgesOf_contains member
        rcases List.mem_append.mp ((start.inv.present parent).mp (contains_iff.mp contained)) with
          old | new
        · rw [(start.base_old parent old).1] at hit
          have stays : parent ∈ (leftOf found keys).erase oldRoot := by
            rw [List.mem_erase_of_ne (fun same => ih (by rw [same]; exact List.mem_cons_self))]
            exact mem_left.mpr ⟨old, fun gone => ih (List.mem_cons_of_mem _ gone)⟩
          have bound := occ_ge (live := live) (key := child) stays
          omega
        · obtain ⟨item, itemIn, rfl⟩ := List.mem_map.mp new
          rw [(start.base_new item itemIn).1] at hit
          have bound := FvapiProof.Store.Traversal.member_le_sum
            ((found.map Renewal.item).map fun item' => hits item'.edges child)
            (hits item.edges child) (List.mem_map.mpr ⟨item, itemIn, rfl⟩)
          rw [itemSum] at bound
          omega
    intro key reached contained
    rcases List.mem_append.mp ((start.inv.present key).mp (contains_iff.mp contained)) with
      old | new
    · exact List.mem_append.mpr (.inl (mem_left.mpr
        ⟨old, fun gone => far key reached (List.mem_cons_of_mem _ gone)⟩))
    · exact List.mem_append.mpr (.inr new)
  · intro key
    unfold rootedOf
    rw [(same_rooted _ _ _).1]
    by_cases inFound : key ∈ (found.map Renewal.item).map LiveNew.key
    · obtain ⟨item, member, rfl⟩ := List.mem_map.mp inFound
      rw [backing_foldl_add_mem _ _ item member start.unique]
      simp only [List.mem_append, inFound, or_true, ↓reduceIte]
      exact (start.fresh item member).2.1.symm
    · rw [backing_foldl_add_out _ _ key (fun item member same =>
        inFound (List.mem_map.mpr ⟨item, member, same⟩)), dropBack key]
      simp only [List.mem_append, inFound, or_false, mem_left]
      by_cases gone : key ∈ oldsOf found
      · simp [gone]
      · simp only [gone, ↓reduceIte, not_false_eq_true, and_true]
        exact exact.backing key
  · unfold rootedOf
    rw [(same_rooted _ _ _).2.1, (totals_foldl_add _ _).1, dropBytes, exact.bytes, split,
      List.map_append, List.sum_append, Nat.add_sub_cancel_left]
    congr 1
    · congr 1
      apply List.map_congr_left
      intro key inside
      rw [(start.base_old key (leftIn key inside)).2]
    · rw [List.map_map (f := LiveNew.key)]
      congr 1
      apply List.map_congr_left
      intro item member
      simp only [Function.comp_apply, (start.base_new item member).2]
      obtain ⟨-, -, -, value, read, -⟩ := start.fresh item member
      exact FvapiProof.Store.AdmissionLoans.readObject_ok_len read
  · unfold rootedOf
    have length := perm.length_eq
    rw [List.length_append] at length
    rw [(same_rooted _ _ _).2.2.1, (totals_foldl_add _ _).2.1, dropObjects, exact.objects]
    simp only [List.length_append, List.length_map]
    omega
  · unfold rootedOf
    rw [(same_rooted _ _ _).2.2.2, (totals_foldl_add _ _).2.2, dropEdges, exact.edges, split,
      List.map_append, List.sum_append, Nat.add_sub_cancel_left]
    congr 1
    · congr 1
      apply List.map_congr_left
      intro key inside
      rw [(start.base_old key (leftIn key inside)).1]
    · rw [List.map_map (f := LiveNew.key)]
      congr 1
      apply List.map_congr_left
      intro item member
      simp only [Function.comp_apply, (start.base_new item member).1]

/-- Counting the changed references alone leaves the live set that the full count leaves. -/
theorem advance_renewed {reads : List ObjectKey}
    (start : Start hash observe live (found.map Renewal.item) newRoot oldRoot keys)
    (okay : ∀ r ∈ found, RenewalOk live r)
    (same : ∀ out kept, Inv (startOf live (found.map Renewal.item) newRoot) observe newRoot out kept
      [] → ∀ key, key ∈ kept ↔ key ∈ reads) :
    live.advanceRenewed found newRoot oldRoot =
      live.advance (found.map Renewal.item) (some newRoot) (some oldRoot) := by
  unfold LiveSet.advanceRenewed
  dsimp only
  split
  next can =>
    have leaving : Leaving live found newRoot oldRoot := leaving_of can
    have rooted : ((found.foldl (fun acc renewal => renewal.changed.foldl (fun acc ref =>
        acc.bump (objectKey ref)) acc) (found.foldl (fun acc renewal => acc.add renewal.item)
          ((found.filterMap Renewal.old).foldl LiveSet.drop live))).bump newRoot) =
        rootedOf live found newRoot := by
      unfold rootedOf countAll oldsOf
      rw [List.foldl_map, List.foldl_map]
    rw [rooted]
    have inv := renewed_inv start okay leaving
    obtain ⟨kept, done⟩ := release_cascade
      ((rootedOf live found newRoot).edges + (goneOf found).length + 1) _ _ _ inv (by
        have total := inv.edges
        simp only [List.length_cons]
        omega)
    obtain ⟨kept', done'⟩ := start.finished
    refine finished_unique done done' (fun key => ?_) ?_
    · rw [same _ _ done key, same _ _ done' key]
    · rw [advance_eq]
      dsimp only
      rw [release_logical, release_logical]
      unfold rootedOf
      rw [(same_rooted _ _ _).1, add_logical]
      show _ = Fvapi.Store.CandidateData.logical
        (startOf live (found.map Renewal.item) newRoot).backing
      rw [(same_startOf _ _ _).1, add_logical]
      obtain ⟨-, unique⟩ := List.nodup_cons.mp leaving.nodup
      exact (drops (oldsOf found) live unique (fun old inside => by
        obtain ⟨entry, held, -⟩ := leaving.single old (List.mem_cons_of_mem _ inside)
        exact ⟨entry, held⟩)).2.2.2.2.2
  next => rfl

end Renewed

end FvapiProof.Store.RenewCount
