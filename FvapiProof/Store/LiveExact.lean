import FvapiProof.Store.LiveClosure
import FvapiProof.Store.SurfacePrivate



/-! Store walks SW-K1 `LiveExact`: a root's live set = exactly its frozen closure (the reads of the
frozen visit), per key the validated reference + decoded references, count = occurrences among
the live entries + the root mark, backing = the candidate's bytes on exactly these keys, totals
exact. It implies `LiveSound` (the seal refinement's premise) and holds after genesis, every seal
and both startup routes. -/
namespace FvapiProof.Store.LiveExact

open Fvapi.Store FvapiProof.Store.LiveWalk FvapiProof.Store.LiveSeal
  FvapiProof.Store.LiveCount FvapiProof.Store.LiveClosure

/-- `live` holds exactly `keys` (see the module doc). -/
structure Exact (hash : Hash) (observe : ObjectObservations) (live : LiveSet) (root : ObjectKey)
    (keys : List ObjectKey) : Prop where
  nodup : keys.Nodup
  support : ∀ key, (∃ entry, live.find? key = some entry) ↔ key ∈ keys
  entry : ∀ key entry, live.find? key = some entry →
    objectKey entry.ref = key ∧ ∃ bytes value, observe key = .bytes bytes ∧
      readObject hash entry.ref (.bytes bytes) = .ok value ∧ valueEdges value = entry.edges
  counts : ∀ key entry, live.find? key = some entry →
    entry.count = occ live keys key + if key = root then 1 else 0
  positive : ∀ key entry, live.find? key = some entry → 1 ≤ entry.count
  backing : ∀ key, live.backing.observe key = if key ∈ keys then observe key else .missing
  bytes : live.bytes = (keys.map (refBytes live)).sum
  objects : live.objects = keys.length
  edges : live.edges = (keys.map fun key => (edgesOf live key).length).sum

/-- SW-K1 `LiveExact`: `live` = exactly the frozen closure of `root` over `observe`. -/
def LiveExact (hash : Hash) (observe : ObjectObservations) (live : LiveSet)
    (root : AnyRecordRef) : Prop :=
  ∃ final reads keys, visitList hash observe [] [.record root] = (.ok final, reads) ∧
    (∀ key, key ∈ keys ↔ key ∈ reads) ∧ Exact hash observe live (objectKey (.record root)) keys

/-- An exact live set is sound (the seal refinement's premise), ranked by its frozen visit. -/
theorem exact_sound {hash : Hash} {observe : ObjectObservations} {live : LiveSet}
    {root : AnyRecordRef} (exact : LiveExact hash observe live root) :
    ∃ rank, LiveSound hash observe live rank := by
  obtain ⟨final, reads, keys, visited, same, E⟩ := exact
  obtain ⟨rank, -, edgeFacts, -⟩ := visit_closure visited
  refine ⟨rank, ⟨E.entry, ?_, ?_⟩⟩
  · intro key entry found edge inside
    obtain ⟨keyOf, bytes, value, observed, read, edgesEq⟩ := E.entry key entry found
    have keyIn : key ∈ reads := (same key).mp ((E.support key).mp ⟨entry, found⟩)
    obtain ⟨childIn, lower, childValue, childRead⟩ :=
      edgeFacts key keyIn entry.ref bytes value keyOf observed read edge (edgesEq ▸ inside)
    obtain ⟨child, childFound⟩ := (E.support _).mpr ((same _).mpr childIn)
    obtain ⟨childKey, childBytes, childVal, childObserved, childReadEntry, -⟩ :=
      E.entry _ child childFound
    rw [childObserved] at childRead
    exact ⟨child, childFound, readObject_unique childReadEntry childRead childKey, lower⟩
  · intro key held
    obtain ⟨entry, found⟩ := contains_iff.mp held
    rw [E.backing key]
    simp [(E.support key).mp ⟨entry, found⟩]

/-! ### What the pruned walk reads -/

/-- A NEW read: its key, a validated read of `observe`'s bytes by its reference, references =
the decoded ones, outside the live set. -/
def NewRead (hash : Hash) (observe : ObjectObservations) (live : LiveSet) (item : LiveNew) :
    Prop :=
  objectKey item.ref = item.key ∧ observe item.key = .bytes item.bytes ∧
    live.contains item.key = false ∧
    ∃ value, readObject hash item.ref (.bytes item.bytes) = .ok value ∧
      valueEdges value = item.edges

theorem live_alias_cont (hash : Hash) (O : ObjectObservations) (live : LiveSet) (fuel : Nat)
    (fast : FastCache) (reference : ObjectRef) (rest : List VisitTask) (found : List LiveNew)
    (valid : reference.Valid) (entry : LiveEntry)
    (hf : live.find? (objectKey reference) = some entry) (other : entry.ref ≠ reference)
    (v : ObjectValue)
    (hv : readObject hash reference (live.backing.observe (objectKey reference)) = .ok v) :
    traverseLive hash O live fuel fast (.enter reference :: rest) found =
      traverseLive hash O live fuel fast rest found := by
  conv => lhs; unfold traverseLive
  simp [valid, hf, other, hv]

theorem live_miss_zero (hash : Hash) (O : ObjectObservations) (live : LiveSet) (fast : FastCache)
    (reference : ObjectRef) (rest : List VisitTask) (found : List LiveNew)
    (valid : reference.Valid) (hf : live.find? (objectKey reference) = none)
    (hc : fast.find? (objectKey reference) = none) (v : ObjectValue)
    (hv : readObject hash reference (O (objectKey reference)) = .ok v) (b : Bytes)
    (hs : O (objectKey reference) = .bytes b) :
    traverseLive hash O live 0 fast (.enter reference :: rest) found =
      (.error (.corrupt .graph), found.reverse) := by
  rw [hs] at hv
  conv => lhs; unfold traverseLive
  simp [valid, hf, hc, hs, hv]

theorem traverseLive_found (hash : Hash) (observe : ObjectObservations) (live : LiveSet)
    (fuel : Nat) (fast : FastCache) (tasks : List VisitTask) (found : List LiveNew)
    (good : ∀ item ∈ found, NewRead hash observe live item) :
    ∀ item ∈ (traverseLive hash observe live fuel fast tasks found).2,
      NewRead hash observe live item := by
  match tasks with
  | [] =>
    rw [live_nil]
    intro item member
    exact good item (List.mem_reverse.mp member)
  | .finish key :: rest =>
    rw [live_finish]
    exact traverseLive_found hash observe live fuel _ rest found good
  | .enter reference :: rest =>
    by_cases valid : reference.Valid
    case neg =>
      rw [live_invalid (h := valid)]
      intro item member
      exact good item (List.mem_reverse.mp member)
    cases hf : live.find? (objectKey reference) with
    | some entry =>
      by_cases own : entry.ref = reference
      · rw [live_own (valid := valid) (entry := entry) (hf := hf) (own := own)]
        exact traverseLive_found hash observe live fuel fast rest found good
      · cases hr : readObject hash reference (live.backing.observe (objectKey reference)) with
        | error e =>
          rw [live_alias_error (valid := valid) (entry := entry) (hf := hf) (other := own)
            (he := hr)]
          intro item member
          exact good item (List.mem_reverse.mp member)
        | ok v =>
          rw [live_alias_cont hash observe live fuel fast reference rest found valid entry hf own
            v hr]
          exact traverseLive_found hash observe live fuel fast rest found good
    | none =>
      cases hc : fast.find? (objectKey reference) with
      | some cachedEntry =>
        cases hr : fast.recheck hash reference cachedEntry.bytes with
        | error e =>
          rw [live_hit_error (valid := valid) (hf := hf) (hc := hc) (he := hr)]
          intro item member
          exact good item (List.mem_reverse.mp member)
        | ok next =>
          by_cases gray : cachedEntry.shade = .gray
          · rw [live_hit_gray (valid := valid) (hf := hf) (hc := hc) (hv := hr) (hg := gray)]
            intro item member
            exact good item (List.mem_reverse.mp member)
          · rw [live_hit_cont (valid := valid) (hf := hf) (hc := hc) (hv := hr) (hg := gray)]
            exact traverseLive_found hash observe live fuel next rest found good
      | none =>
        cases hr : readObject hash reference (observe (objectKey reference)) with
        | error e =>
          rw [live_miss_error (valid := valid) (hf := hf) (hc := hc) (he := hr)]
          intro item member
          exact good item (List.mem_reverse.mp member)
        | ok v =>
          obtain ⟨b, hs⟩ := FvapiProof.Store.AdmissionWalk.readObject_ok_bytes hr
          by_cases empty : fuel = 0
          · subst empty
            rw [live_miss_zero hash observe live fast reference rest found valid hf hc v hr b hs]
            intro item member
            exact good item (List.mem_reverse.mp member)
          · obtain ⟨m, rfl⟩ : ∃ m, fuel = m + 1 := ⟨fuel - 1, by omega⟩
            rw [live_miss_read (valid := valid) (hf := hf) (hc := hc) (v := v) (hv := hr) (b := b)
              (hs := hs) (m := m)]
            refine traverseLive_found hash observe live m _ _ _ ?_
            intro item member
            rcases List.mem_cons.mp member with rfl | older
            · have absent : live.contains (objectKey reference) = false := by
                cases h : live.contains (objectKey reference) with
                | false => rfl
                | true =>
                  obtain ⟨entry, found'⟩ := contains_iff.mp h
                  rw [hf] at found'
                  cases found'
              rw [hs] at hr
              exact ⟨rfl, hs, absent, v, hr, rfl⟩
            · exact good item older
termination_by (fuel, tasks.length)
decreasing_by all_goals simp_wf; omega

/-! ### `advance`'s folds -/

theorem find_foldl_add_out (found : List LiveNew) :
    ∀ (live : LiveSet) (key : ObjectKey), (∀ item ∈ found, item.key ≠ key) →
      (found.foldl LiveSet.add live).find? key = live.find? key := by
  induction found with
  | nil => intro live key _; rfl
  | cons head rest ih =>
    intro live key out
    rw [List.foldl_cons, ih (live.add head) key (fun item inside => out item
      (List.mem_cons_of_mem _ inside)), find_add]
    simp [out head List.mem_cons_self]

theorem find_foldl_add_mem (found : List LiveNew) :
    ∀ (live : LiveSet) (item : LiveNew), item ∈ found → (found.map LiveNew.key).Nodup →
      (found.foldl LiveSet.add live).find? item.key = some ⟨item.ref, item.edges, 0⟩ := by
  induction found with
  | nil => intro live item member; cases member
  | cons head rest ih =>
    intro live item member unique
    obtain ⟨absent, tail⟩ : (∀ other ∈ rest, ¬ other.key = head.key) ∧
        (rest.map LiveNew.key).Nodup := by simpa using unique
    rw [List.foldl_cons]
    rcases List.mem_cons.mp member with rfl | inside
    · rw [find_foldl_add_out rest (live.add item) item.key (fun other inside same =>
        absent other inside same), find_add]
      simp
    · exact ih (live.add head) item inside tail

theorem backing_foldl_add_out (found : List LiveNew) :
    ∀ (live : LiveSet) (key : ObjectKey), (∀ item ∈ found, item.key ≠ key) →
      (found.foldl LiveSet.add live).backing.observe key = live.backing.observe key := by
  induction found with
  | nil => intro live key _; rfl
  | cons head rest ih =>
    intro live key out
    rw [List.foldl_cons, ih (live.add head) key (fun item inside => out item
      (List.mem_cons_of_mem _ inside)), backing_add]
    simp [out head List.mem_cons_self]

theorem backing_foldl_add_mem (found : List LiveNew) :
    ∀ (live : LiveSet) (item : LiveNew), item ∈ found → (found.map LiveNew.key).Nodup →
      (found.foldl LiveSet.add live).backing.observe item.key = .bytes item.bytes := by
  induction found with
  | nil => intro live item member; cases member
  | cons head rest ih =>
    intro live item member unique
    obtain ⟨absent, tail⟩ : (∀ other ∈ rest, ¬ other.key = head.key) ∧
        (rest.map LiveNew.key).Nodup := by simpa using unique
    rw [List.foldl_cons]
    rcases List.mem_cons.mp member with rfl | inside
    · rw [backing_foldl_add_out rest (live.add item) item.key (fun other inside same =>
        absent other inside same), backing_add]
      simp
    · exact ih (live.add head) item inside tail

theorem totals_foldl_add (found : List LiveNew) :
    ∀ live : LiveSet,
      (found.foldl LiveSet.add live).bytes =
          live.bytes + (found.map fun item => item.bytes.size).sum ∧
        (found.foldl LiveSet.add live).objects = live.objects + found.length ∧
        (found.foldl LiveSet.add live).edges =
          live.edges + (found.map fun item => item.edges.length).sum := by
  induction found with
  | nil => intro live; simp
  | cons head rest ih =>
    intro live
    obtain ⟨b, o, e⟩ := ih (live.add head)
    rw [List.foldl_cons, b, o, e]
    simp only [LiveSet.add, List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem find_foldl_bump (edges : List ObjectRef) :
    ∀ (live : LiveSet) (key : ObjectKey),
      (edges.foldl (fun acc ref => acc.bump (objectKey ref)) live).find? key =
        (live.find? key).map fun entry => { entry with count := entry.count + hits edges key } := by
  induction edges with
  | nil =>
    intro live key
    show live.find? key = _
    cases live.find? key with
    | none => rfl
    | some entry =>
      cases entry
      simp [hits]
  | cons head rest ih =>
    intro live key
    rw [List.foldl_cons, ih, find_bump]
    by_cases same : objectKey head = key
    · subst same
      cases live.find? (objectKey head) <;> simp [hits]
      omega
    · simp only [same, ↓reduceIte]
      cases live.find? key <;> simp [hits, same]

theorem same_foldl_bump (edges : List ObjectRef) :
    ∀ live : LiveSet,
      (edges.foldl (fun acc ref => acc.bump (objectKey ref)) live).backing = live.backing ∧
        (edges.foldl (fun acc ref => acc.bump (objectKey ref)) live).bytes = live.bytes ∧
        (edges.foldl (fun acc ref => acc.bump (objectKey ref)) live).objects = live.objects ∧
        (edges.foldl (fun acc ref => acc.bump (objectKey ref)) live).edges = live.edges := by
  induction edges with
  | nil => intro live; exact ⟨rfl, rfl, rfl, rfl⟩
  | cons head rest ih =>
    intro live
    obtain ⟨a, b, c, d⟩ := ih (live.bump (objectKey head))
    obtain ⟨a', b', c', d'⟩ := bump_same live (objectKey head)
    rw [List.foldl_cons]
    exact ⟨a.trans a', b.trans b', c.trans c', d.trans d'⟩

/-- The count fold of `advance`: every found entry's references counted. -/
def countAll (found : List LiveNew) (live : LiveSet) : LiveSet :=
  found.foldl (fun acc item => item.edges.foldl (fun acc ref => acc.bump (objectKey ref)) acc) live

theorem find_countAll (found : List LiveNew) :
    ∀ (live : LiveSet) (key : ObjectKey),
      (countAll found live).find? key = (live.find? key).map fun entry =>
        { entry with count := entry.count + (found.map fun item => hits item.edges key).sum } := by
  induction found with
  | nil =>
    intro live key
    show live.find? key = _
    cases live.find? key with
    | none => rfl
    | some entry =>
      cases entry
      simp
  | cons head rest ih =>
    intro live key
    unfold countAll at ih ⊢
    rw [List.foldl_cons, ih, find_foldl_bump]
    cases live.find? key <;> simp
    omega

theorem same_countAll (found : List LiveNew) :
    ∀ live : LiveSet,
      (countAll found live).backing = live.backing ∧ (countAll found live).bytes = live.bytes ∧
        (countAll found live).objects = live.objects ∧
        (countAll found live).edges = live.edges := by
  induction found with
  | nil => intro live; exact ⟨rfl, rfl, rfl, rfl⟩
  | cons head rest ih =>
    intro live
    unfold countAll at ih ⊢
    rw [List.foldl_cons]
    obtain ⟨a, b, c, d⟩ := ih _
    obtain ⟨a', b', c', d'⟩ := same_foldl_bump head.edges live
    exact ⟨a.trans a', b.trans b', c.trans c', d.trans d'⟩

/-- `advance` = its release from the rooted, counted set. -/
theorem advance_eq (live : LiveSet) (found : List LiveNew) (newRoot oldRoot : ObjectKey) :
    live.advance found (some newRoot) (some oldRoot) =
      let rooted := (countAll found (found.foldl LiveSet.add live)).bump newRoot
      LiveSet.release (rooted.edges + rooted.objects + 1) rooted [oldRoot] := rfl

theorem advance_eq_none (live : LiveSet) (found : List LiveNew) (newRoot : ObjectKey) :
    live.advance found (some newRoot) none =
      (countAll found (found.foldl LiveSet.add live)).bump newRoot := rfl

/-! ### The release's starting state -/

/-- The rooted, counted set `advance` releases from. -/
def startOf (live : LiveSet) (found : List LiveNew) (newRoot : ObjectKey) : LiveSet :=
  (countAll found (found.foldl LiveSet.add live)).bump newRoot

theorem find_rooted (added : LiveSet) (counts : List LiveNew) (newRoot key : ObjectKey) :
    ((countAll counts added).bump newRoot).find? key = (added.find? key).map fun entry =>
      { entry with count := entry.count + (counts.map fun item => hits item.edges key).sum +
        if key = newRoot then 1 else 0 } := by
  rw [find_bump]
  by_cases same : newRoot = key
  · subst same
    simp only [↓reduceIte, find_countAll, Option.map_map]
    cases added.find? newRoot <;> simp
  · simp only [same, ↓reduceIte, find_countAll]
    have : ¬ key = newRoot := fun h => same h.symm
    cases added.find? key <;> simp [this]

theorem same_rooted (added : LiveSet) (counts : List LiveNew) (newRoot : ObjectKey) :
    ((countAll counts added).bump newRoot).backing = added.backing ∧
      ((countAll counts added).bump newRoot).bytes = added.bytes ∧
      ((countAll counts added).bump newRoot).objects = added.objects ∧
      ((countAll counts added).bump newRoot).edges = added.edges := by
  obtain ⟨a, b, c, d⟩ := bump_same (countAll counts added) newRoot
  obtain ⟨a', b', c', d'⟩ := same_countAll counts added
  exact ⟨a.trans a', b.trans b', c.trans c', d.trans d'⟩

theorem find_startOf (live : LiveSet) (found : List LiveNew) (newRoot key : ObjectKey) :
    (startOf live found newRoot).find? key =
      ((found.foldl LiveSet.add live).find? key).map fun entry =>
        { entry with count := entry.count + (found.map fun item => hits item.edges key).sum +
          if key = newRoot then 1 else 0 } :=
  find_rooted _ found newRoot key

theorem same_startOf (live : LiveSet) (found : List LiveNew) (newRoot : ObjectKey) :
    (startOf live found newRoot).backing = (found.foldl LiveSet.add live).backing ∧
      (startOf live found newRoot).bytes = (found.foldl LiveSet.add live).bytes ∧
      (startOf live found newRoot).objects = (found.foldl LiveSet.add live).objects ∧
      (startOf live found newRoot).edges = (found.foldl LiveSet.add live).edges :=
  same_rooted _ found newRoot

theorem sum_map_zero {α : Type} (f : α → Nat) :
    ∀ (values : List α), (∀ value ∈ values, f value = 0) → (values.map f).sum = 0
  | [], _ => rfl
  | head :: tail, zero => by
    simp only [List.map_cons, List.sum_cons, zero head List.mem_cons_self,
      sum_map_zero f tail (fun value inside => zero value (List.mem_cons_of_mem _ inside))]

theorem occ_append (live : LiveSet) (first second : List ObjectKey) (key : ObjectKey) :
    occ live (first ++ second) key = occ live first key + occ live second key := by
  unfold occ
  rw [List.map_append, List.sum_append]

/-- What an advance starts from: the previous exact set + the NEW reads, each held by another NEW
read or the new root. -/
structure Start (hash : Hash) (observe : ObjectObservations) (live : LiveSet)
    (found : List LiveNew) (newRoot oldRoot : ObjectKey) (keys : List ObjectKey) : Prop where
  exact : Exact hash observe live oldRoot keys
  fresh : ∀ item ∈ found, NewRead hash observe live item
  unique : (found.map LiveNew.key).Nodup
  closed : ∀ parent ∈ keys, ∀ ref ∈ edgesOf live parent, objectKey ref ∈ keys
  oldIn : oldRoot ∈ keys
  parents : ∀ item ∈ found, item.key ≠ newRoot →
    ∃ parent ∈ found, 0 < hits parent.edges item.key

variable {hash : Hash} {observe : ObjectObservations} {live : LiveSet} {found : List LiveNew}
  {newRoot oldRoot : ObjectKey} {keys : List ObjectKey}

theorem Start.held (start : Start hash observe live found newRoot oldRoot keys) (key : ObjectKey) :
    live.contains key = true ↔ key ∈ keys :=
  contains_iff.trans (start.exact.support key)

theorem Start.outside (start : Start hash observe live found newRoot oldRoot keys) :
    ∀ item ∈ found, item.key ∉ keys := by
  intro item member inside
  have := (start.fresh item member).2.2.1
  rw [(start.held item.key).mpr inside] at this
  cases this

theorem Start.apart (start : Start hash observe live found newRoot oldRoot keys) {key : ObjectKey}
    (inside : key ∈ keys) : key ∉ found.map LiveNew.key := by
  intro member
  obtain ⟨item, itemIn, same⟩ := List.mem_map.mp member
  exact start.outside item itemIn (same ▸ inside)

theorem Start.base_new (start : Start hash observe live found newRoot oldRoot keys) :
    ∀ item ∈ found, edgesOf (startOf live found newRoot) item.key = item.edges ∧
      refBytes (startOf live found newRoot) item.key = item.ref.bytes := by
  intro item member
  simp [edgesOf, refBytes, find_startOf, find_foldl_add_mem found live item member start.unique]

theorem find_added_old {key : ObjectKey} (absent : key ∉ found.map LiveNew.key) :
    (found.foldl LiveSet.add live).find? key = live.find? key := by
  apply find_foldl_add_out
  intro item member same
  exact absent (List.mem_map.mpr ⟨item, member, same⟩)

theorem Start.base_old (start : Start hash observe live found newRoot oldRoot keys) :
    ∀ key ∈ keys, edgesOf (startOf live found newRoot) key = edgesOf live key ∧
      refBytes (startOf live found newRoot) key = refBytes live key := by
  intro key inside
  unfold edgesOf refBytes
  rw [find_startOf, find_added_old (start.apart inside)]
  cases live.find? key <;> simp

theorem Start.occ_old (start : Start hash observe live found newRoot oldRoot keys)
    {part : List ObjectKey} (within : ∀ key ∈ part, key ∈ keys) (key : ObjectKey) :
    occ (startOf live found newRoot) part key = occ live part key := by
  unfold occ
  congr 1
  apply List.map_congr_left
  intro parent inside
  rw [(start.base_old parent (within parent inside)).1]

theorem Start.occ_new (start : Start hash observe live found newRoot oldRoot keys)
    (key : ObjectKey) : occ (startOf live found newRoot) (found.map LiveNew.key) key =
      (found.map fun item => hits item.edges key).sum := by
  unfold occ
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro item member
  simp only [Function.comp_apply, (start.base_new item member).1]

/-- No old entry refers to a key outside the old set. -/
theorem Start.occ_fresh (start : Start hash observe live found newRoot oldRoot keys)
    {part : List ObjectKey} (within : ∀ key ∈ part, key ∈ keys) :
    ∀ key ∉ keys, occ live part key = 0 := by
  intro key absent
  unfold occ
  apply sum_map_zero
  intro parent inside
  unfold hits
  apply List.countP_eq_zero.mpr
  intro ref edge matched
  have := start.closed parent (within parent inside) ref edge
  simp only [beq_iff_eq] at matched
  rw [matched] at this
  exact absent this

/-- The release's starting state satisfies the cascade invariant: the previous exact set plus the
NEW entries, counts = occurrences among both + the new root mark + the pending old root mark. -/
theorem Start.inv (start : Start hash observe live found newRoot oldRoot keys) :
    Inv (startOf live found newRoot) observe newRoot (startOf live found newRoot)
      (keys ++ found.map LiveNew.key) [oldRoot] := by
  have exact := start.exact
  have fresh := start.fresh
  have unique := start.unique
  have oldIn := start.oldIn
  have parents := start.parents
  have outside := start.outside
  have addedNew : ∀ item ∈ found,
      (found.foldl LiveSet.add live).find? item.key = some ⟨item.ref, item.edges, 0⟩ :=
    fun item member => find_foldl_add_mem found live item member start.unique
  have addedOld : ∀ key, key ∉ found.map LiveNew.key →
      (found.foldl LiveSet.add live).find? key = live.find? key := fun _ => find_added_old
  have baseNew := start.base_new
  have baseOld := start.base_old
  have occOld := start.occ_old (fun _ inside => inside)
  have occNew := start.occ_new
  have occFresh := start.occ_fresh (fun _ inside => inside)
  have presentIff : ∀ key, (∃ entry, (startOf live found newRoot).find? key = some entry) ↔
      key ∈ keys ++ found.map LiveNew.key := by
    intro key
    rw [find_startOf, List.mem_append]
    by_cases inFound : key ∈ found.map LiveNew.key
    · obtain ⟨item, member, rfl⟩ := List.mem_map.mp inFound
      simp [addedNew item member, List.mem_map.mpr ⟨item, member, rfl⟩]
    · rw [addedOld key inFound]
      simp only [inFound, or_false, Option.map_eq_some_iff]
      constructor
      · rintro ⟨_, original, found', -⟩
        exact (exact.support key).mp ⟨original, found'⟩
      · intro inside
        obtain ⟨original, found'⟩ := (exact.support key).mpr inside
        exact ⟨_, original, found', rfl⟩
  refine ⟨?_, presentIff, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨exact.nodup, unique, ?_⟩
    intro a inside b member same
    obtain ⟨item, itemIn, rfl⟩ := List.mem_map.mp member
    exact outside item itemIn (same ▸ inside)
  · intro key inside
    exact contains_iff.mpr ((presentIff key).mpr inside)
  · intro key entry found'
    exact ⟨entry, found', rfl, rfl⟩
  · intro key entry found'
    rw [occ_append, occOld, occNew]
    rw [find_startOf] at found'
    by_cases inFound : key ∈ found.map LiveNew.key
    · obtain ⟨item, member, rfl⟩ := List.mem_map.mp inFound
      rw [addedNew item member] at found'
      simp only [Option.map_some, Option.some.injEq] at found'
      subst found'
      have notOld : (oldRoot == item.key) = false := by
        simp only [beq_eq_false_iff_ne]
        exact fun same => outside item member (same ▸ oldIn)
      rw [occFresh item.key (outside item member)]
      simp only [List.count_cons, List.count_nil, notOld, Bool.false_eq_true, ↓reduceIte]
      omega
    · rw [addedOld key inFound] at found'
      obtain ⟨original, originalAt, rfl⟩ := Option.map_eq_some_iff.mp found'
      have count := exact.counts key original originalAt
      simp only [List.count_cons, List.count_nil]
      by_cases oldSame : key = oldRoot
      · subst oldSame
        simp only [↓reduceIte, beq_self_eq_true] at count ⊢
        omega
      · have : (oldRoot == key) = false := by simp [Ne.symm oldSame]
        simp only [oldSame, ↓reduceIte, this, Bool.false_eq_true] at count ⊢
        omega
  · intro key entry found'
    rw [find_startOf] at found'
    by_cases inFound : key ∈ found.map LiveNew.key
    · obtain ⟨item, member, rfl⟩ := List.mem_map.mp inFound
      rw [addedNew item member] at found'
      simp only [Option.map_some, Option.some.injEq] at found'
      subst found'
      by_cases isRoot : item.key = newRoot
      · simp [isRoot]
      · obtain ⟨parent, parentIn, hit⟩ := parents item member isRoot
        have bound := FvapiProof.Store.Traversal.member_le_sum
          (found.map fun item' => hits item'.edges item.key) (hits parent.edges item.key)
          (List.mem_map.mpr ⟨parent, parentIn, rfl⟩)
        simp only
        omega
    · rw [addedOld key inFound] at found'
      obtain ⟨original, originalAt, rfl⟩ := Option.map_eq_some_iff.mp found'
      have := exact.positive key original originalAt
      simp only
      omega
  · intro key _ contained
    exact (presentIff key).mp (contains_iff.mp contained)
  · intro key
    rw [(same_startOf live found newRoot).1]
    by_cases inFound : key ∈ found.map LiveNew.key
    · obtain ⟨item, member, rfl⟩ := List.mem_map.mp inFound
      rw [backing_foldl_add_mem found live item member unique]
      have inside : item.key ∈ keys ++ found.map LiveNew.key :=
        List.mem_append.mpr (.inr (List.mem_map.mpr ⟨item, member, rfl⟩))
      simp only [inside, ↓reduceIte]
      exact (fresh item member).2.1.symm
    · rw [backing_foldl_add_out found live key (fun item member same =>
        inFound (List.mem_map.mpr ⟨item, member, same⟩)), exact.backing key]
      by_cases inKeys : key ∈ keys
      · have inside : key ∈ keys ++ found.map LiveNew.key := List.mem_append.mpr (.inl inKeys)
        simp only [inKeys, inside, ↓reduceIte]
      · have gone : key ∉ keys ++ found.map LiveNew.key := by
          rw [List.mem_append]
          exact fun h => h.elim inKeys inFound
        simp only [inKeys, gone, ↓reduceIte]
  · rw [(same_startOf live found newRoot).2.1, (totals_foldl_add found live).1, exact.bytes,
      List.map_append, List.sum_append, List.map_map]
    congr 1
    · congr 1
      apply List.map_congr_left
      intro key inside
      rw [(baseOld key inside).2]
    · congr 1
      apply List.map_congr_left
      intro item member
      simp only [Function.comp_apply, (baseNew item member).2]
      obtain ⟨-, observed, -, value, read, -⟩ := fresh item member
      exact (FvapiProof.Store.AdmissionLoans.readObject_ok_len read)
  · rw [(same_startOf live found newRoot).2.2.1, (totals_foldl_add found live).2.1,
      exact.objects, List.length_append, List.length_map]
  · rw [(same_startOf live found newRoot).2.2.2, (totals_foldl_add found live).2.2,
      exact.edges, List.map_append, List.sum_append, List.map_map]
    congr 1
    · congr 1
      apply List.map_congr_left
      intro key inside
      rw [(baseOld key inside).1]
    · congr 1
      apply List.map_congr_left
      intro item member
      simp only [Function.comp_apply, (baseNew item member).1]

/-! ### From a finished release to `Exact` -/

/-- Validated entries: each entry's reference reads `observe`'s bytes; references = decoded. -/
def Validated (hash : Hash) (observe : ObjectObservations) (live : LiveSet) : Prop :=
  ∀ key entry, live.find? key = some entry →
    objectKey entry.ref = key ∧ ∃ bytes value, observe key = .bytes bytes ∧
      readObject hash entry.ref (.bytes bytes) = .ok value ∧ valueEdges value = entry.edges

theorem exact_of_inv {hash : Hash} {observe : ObjectObservations} {base : LiveSet}
    {root : ObjectKey} {live : LiveSet} {kept : List ObjectKey}
    (inv : Inv base observe root live kept []) (validated : Validated hash observe base) :
    Exact hash observe live root kept := by
  have edgesSame : ∀ key ∈ kept, edgesOf live key = edgesOf base key ∧
      refBytes live key = refBytes base key := by
    intro key inside
    obtain ⟨entry, found⟩ := (inv.present key).mpr inside
    obtain ⟨original, originalAt, sameRef, sameEdges⟩ := inv.same key entry found
    simp [edgesOf, refBytes, found, originalAt, sameRef, sameEdges]
  refine ⟨inv.nodup, inv.present, ?_, ?_, inv.positive, inv.backing, ?_, inv.objects, ?_⟩
  · intro key entry found
    obtain ⟨original, originalAt, sameRef, sameEdges⟩ := inv.same key entry found
    obtain ⟨keyOf, bytes, value, observed, read, edgesEq⟩ := validated key original originalAt
    refine ⟨by rw [sameRef]; exact keyOf, bytes, value, observed, by rw [sameRef]; exact read, ?_⟩
    rw [sameEdges]
    exact edgesEq
  · intro key entry found
    rw [inv.counts key entry found]
    simp only [List.count_nil, Nat.add_zero]
    congr 1
    unfold occ
    congr 1
    apply List.map_congr_left
    intro parent inside
    rw [(edgesSame parent inside).1]
  · rw [inv.bytes]
    congr 1
    apply List.map_congr_left
    intro key inside
    rw [(edgesSame key inside).2]
  · rw [inv.edges]
    congr 1
    apply List.map_congr_left
    intro key inside
    rw [(edgesSame key inside).1]

/-! ### Reachability: along the live references = along validated references -/

theorem reach_of_store {hash : Hash} {observe : ObjectObservations} {base : LiveSet}
    {root : ObjectKey} (validated : Validated hash observe base)
    (present : ∀ key, StoreReach hash observe root key → base.contains key = true) :
    ∀ key, StoreReach hash observe root key → Reach base root key := by
  intro key reached
  induction reached with
  | root => exact Reach.root
  | @edge parent reference edge bytes value reachedParent keyOf observed read member ih =>
    obtain ⟨entry, found⟩ := contains_iff.mp (present parent reachedParent)
    obtain ⟨entryKey, entryBytes, entryValue, entryObserved, entryRead, entryEdges⟩ :=
      validated parent entry found
    rw [observed] at entryObserved
    cases entryObserved
    have refEq := readObject_unique read entryRead (keyOf.trans entryKey.symm)
    subst refEq
    rw [read] at entryRead
    cases entryRead
    exact Reach.edge ih ⟨edge, by simp [edgesOf, found, ← entryEdges, member], rfl⟩

theorem store_of_reach {hash : Hash} {observe : ObjectObservations} {base : LiveSet}
    {root : ObjectKey} (validated : Validated hash observe base) :
    ∀ key, Reach base root key → StoreReach hash observe root key := by
  intro key reached
  induction reached with
  | root => exact StoreReach.root
  | @edge parent child reachedParent edge ih =>
    obtain ⟨ref, member, rfl⟩ := edge
    unfold edgesOf at member
    cases found : base.find? parent with
    | none => rw [found] at member; cases member
    | some entry =>
      rw [found] at member
      obtain ⟨keyOf, bytes, value, observed, read, edgesEq⟩ := validated _ entry found
      exact StoreReach.edge ih keyOf observed read (by rw [edgesEq]; exact member)

/-! ### The shipped seal's live set -/

theorem sealBatchLive_spec {founder : String} {hash : Hash} {limits : Limits}
    {before root : SealedRoot} {state : State} {candidate : CandidateData} {now : Nat}
    (sealed : sealBatchLive founder hash limits before state candidate now = .ok root) :
    Keeps candidate root.data ∧ ∃ fast found,
      traverseLive hash root.data.observe before.live addressKeyBudget {}
        [.enter (.record root.reference)] [] = (.ok fast, found) ∧
      root.live = before.live.advance found (some (objectKey (.record root.reference)))
        (some (objectKey (.record before.reference))) ∧
      root.fresh = found.map LiveNew.key := by
  unfold sealBatchLive at sealed
  dsimp only at sealed
  obtain ⟨⟨first, authority⟩, firstAt, sealed⟩ := FvapiProof.Store.TierB.bind_eq_ok sealed
  obtain ⟨⟨second, requests⟩, secondAt, sealed⟩ := FvapiProof.Store.TierB.bind_eq_ok sealed
  obtain ⟨⟨third, answers⟩, thirdAt, sealed⟩ := FvapiProof.Store.TierB.bind_eq_ok sealed
  obtain ⟨⟨fourth, changes⟩, fourthAt, sealed⟩ := FvapiProof.Store.TierB.bind_eq_ok sealed
  obtain ⟨⟨fifth, views⟩, fifthAt, sealed⟩ := FvapiProof.Store.TierB.bind_eq_ok sealed
  have keeps := keeps_trans (appendItems_keeps firstAt) (keeps_trans (appendItems_keeps secondAt)
    (keeps_trans (appendItems_keeps thirdAt) (keeps_trans (appendItems_keeps fourthAt)
      (refreshViews_keeps fifthAt))))
  unfold Fvapi.Store.finishLive at sealed
  dsimp only at sealed
  by_cases same : founder = state.founder
  case neg =>
    simp [same, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at sealed
  simp only [ne_eq, same, not_true_eq_false, ↓reduceIte] at sealed
  obtain ⟨⟨written, reference⟩, put, sealed⟩ := FvapiProof.Store.TierB.bind_eq_ok sealed
  obtain ⟨fast, walked, sealed⟩ := FvapiProof.Store.TierB.bind_eq_ok sealed
  simp only [pure, Except.pure, Except.ok.injEq] at sealed
  subst sealed
  refine ⟨keeps_trans keeps (putRecord_keeps put), fast, _, Prod.ext walked rfl, ?_, rfl⟩
  simp

theorem exact_keeps {hash : Hash} {observe observe' : ObjectObservations} {live : LiveSet}
    {root : ObjectKey} {keys : List ObjectKey} (exact : Exact hash observe live root keys)
    (keeps : ∀ key bytes, observe key = .bytes bytes → observe' key = .bytes bytes) :
    Exact hash observe' live root keys := by
  refine ⟨exact.nodup, exact.support, ?_, exact.counts, exact.positive, ?_, exact.bytes,
    exact.objects, exact.edges⟩
  · intro key entry found
    obtain ⟨keyOf, bytes, value, observed, read, edges⟩ := exact.entry key entry found
    exact ⟨keyOf, bytes, value, keeps key bytes observed, read, edges⟩
  · intro key
    rw [exact.backing key]
    by_cases inside : key ∈ keys
    · obtain ⟨entry, found⟩ := (exact.support key).mpr inside
      obtain ⟨-, bytes, -, observed, -, -⟩ := exact.entry key entry found
      simp only [inside, ↓reduceIte]
      rw [observed, keeps key bytes observed]
    · simp only [inside, ↓reduceIte]

theorem store_reach_cases {hash : Hash} {observe : ObjectObservations} {root key : ObjectKey}
    (reached : StoreReach hash observe root key) :
    key = root ∨ ∃ parent reference edge bytes value, StoreReach hash observe root parent ∧
      objectKey reference = parent ∧ observe parent = .bytes bytes ∧
      readObject hash reference (.bytes bytes) = .ok value ∧ edge ∈ valueEdges value ∧
      objectKey edge = key := by
  cases reached with
  | root => exact .inl rfl
  | edge previous keyOf observed read member =>
    exact .inr ⟨_, _, _, _, _, previous, keyOf, observed, read, member, rfl⟩

theorem Start.validated {hash : Hash} {observe : ObjectObservations} {live : LiveSet}
    {found : List LiveNew} {newRoot oldRoot : ObjectKey} {keys : List ObjectKey}
    (start : Start hash observe live found newRoot oldRoot keys) :
    Validated hash observe (startOf live found newRoot) := by
  intro key entry lookup
  rw [find_startOf] at lookup
  by_cases inFound : key ∈ found.map LiveNew.key
  · obtain ⟨item, member, rfl⟩ := List.mem_map.mp inFound
    rw [find_foldl_add_mem found live item member start.unique] at lookup
    simp only [Option.map_some, Option.some.injEq] at lookup
    subst lookup
    obtain ⟨itemKey, itemObserved, -, value, read, edges⟩ := start.fresh item member
    exact ⟨itemKey, item.bytes, value, itemObserved, read, edges⟩
  · rw [find_foldl_add_out found live key (fun item member same =>
      inFound (List.mem_map.mpr ⟨item, member, same⟩))] at lookup
    obtain ⟨original, originalAt, rfl⟩ := Option.map_eq_some_iff.mp lookup
    exact start.exact.entry key original originalAt

/-- A successful pruned walk from the new root: the frozen walk's reads, the advance's start, and
every finished release from it keeps exactly those reads. -/
theorem walk_facts {hash : Hash} {before root : SealedRoot} {candidate : CandidateData}
    {fast : FastCache} {found : List LiveNew}
    (exact : LiveExact hash before.data.observe before.live before.reference)
    (keeps : Keeps before.data candidate) (keepsRoot : Keeps candidate root.data)
    (walked : traverseLive hash root.data.observe before.live addressKeyBudget {}
      [.enter (.record root.reference)] [] = (.ok fast, found)) :
    ∃ final reads keys,
      visitList hash root.data.observe [] [.record root.reference] = (.ok final, reads) ∧
      Start hash root.data.observe before.live found (objectKey (.record root.reference))
        (objectKey (.record before.reference)) keys ∧
      ∀ out kept, Inv (startOf before.live found (objectKey (.record root.reference)))
        root.data.observe (objectKey (.record root.reference)) out kept [] →
        ∀ key, key ∈ kept ↔ key ∈ reads := by
  have keepsAll := keeps_trans keeps keepsRoot
  obtain ⟨final₀, reads₀, keys₀, visited₀, same₀, E₀⟩ := exact
  obtain ⟨rank₀, sound₀⟩ := exact_sound ⟨final₀, reads₀, keys₀, visited₀, same₀, E₀⟩
  have sound := sound_keeps sound₀ keepsAll
  have E := exact_keeps E₀ keepsAll
  have matched := traverseLive_matches sound (.record root.reference)
  rw [walked] at matched
  cases frozenRun : traverse hash root.data.observe addressKeyBudget []
      [VisitTask.enter (ObjectRef.record root.reference)] [] with
  | mk frozenResult reads =>
  rw [frozenRun] at matched
  cases frozenResult with
  | error e => exact absurd matched (by simp [Matches])
  | ok final =>
  simp only [Matches] at matched
  have visited : visitList hash root.data.observe [] [.record root.reference] =
      (.ok final, reads) := frozenRun
  obtain ⟨-, rootIn, edgeFacts, complete⟩ := visit_closure visited
  have soundReads := visit_sound visited
  have readsNodup := visit_reads_nodup visited
  have freshItems : ∀ item ∈ found, NewRead hash root.data.observe before.live item := by
    have all := traverseLive_found hash root.data.observe before.live addressKeyBudget {}
      [.enter (.record root.reference)] [] (by simp)
    rw [walked] at all
    exact all
  have unique : (found.map LiveNew.key).Nodup := by
    rw [matched]
    exact readsNodup.filter _
  have liveKey : ∀ key, before.live.contains key = true ↔ key ∈ keys₀ := fun key =>
    contains_iff.trans (E.support key)
  have foundKeys : ∀ key, key ∈ found.map LiveNew.key ↔
      key ∈ reads ∧ before.live.contains key = false := by
    intro key
    rw [matched, List.mem_filter]
    simp
  have readsSplit : ∀ key ∈ reads, key ∈ keys₀ ∨ key ∈ found.map LiveNew.key := by
    intro key inside
    cases hk : before.live.contains key with
    | true => exact .inl ((liveKey key).mp hk)
    | false => exact .inr ((foundKeys key).mpr ⟨inside, hk⟩)
  have closedOld : ∀ parent ∈ keys₀, ∀ ref ∈ edgesOf before.live parent, objectKey ref ∈ keys₀ := by
    intro parent inside ref member
    obtain ⟨entry, found'⟩ := (E.support parent).mpr inside
    unfold edgesOf at member
    rw [found'] at member
    obtain ⟨child, childFound, -, -⟩ := sound₀.closed parent entry found' ref member
    exact (E.support _).mp ⟨child, childFound⟩
  have oldIn : objectKey (.record before.reference) ∈ keys₀ := by
    obtain ⟨-, rootIn₀, -, -⟩ := visit_closure visited₀
    exact (same₀ _).mpr rootIn₀
  have parents : ∀ item ∈ found, item.key ≠ objectKey (.record root.reference) →
      ∃ parent ∈ found, 0 < hits parent.edges item.key := by
    intro item member notRoot
    have inReads := ((foundKeys item.key).mp (List.mem_map.mpr ⟨item, member, rfl⟩)).1
    rcases store_reach_cases (soundReads item.key inReads) with isRoot |
      ⟨parent, reference, edge, bytes, value, reachedParent, keyOf, observed, read, inside, edgeKey⟩
    · exact absurd isRoot notRoot
    · have parentIn := complete parent reachedParent
      rcases readsSplit parent parentIn with old | new
      · exfalso
        obtain ⟨entry, found'⟩ := (E.support parent).mpr old
        obtain ⟨entryKey, entryBytes, entryValue, entryObserved, entryRead, entryEdges⟩ :=
          E.entry parent entry found'
        rw [observed] at entryObserved
        cases entryObserved
        have refEq := readObject_unique read entryRead (keyOf.trans entryKey.symm)
        subst refEq
        rw [read] at entryRead
        cases entryRead
        have edgeIn : edge ∈ edgesOf before.live parent := by
          simp [edgesOf, found', ← entryEdges, inside]
        have childOld := closedOld parent old edge edgeIn
        rw [edgeKey] at childOld
        have := (freshItems item member).2.2.1
        rw [(liveKey item.key).mpr childOld] at this
        cases this
      · obtain ⟨other, otherIn, otherKey⟩ := List.mem_map.mp new
        obtain ⟨otherRef, otherObserved, -, otherValue, otherRead, otherEdges⟩ :=
          freshItems other otherIn
        rw [otherKey, observed] at otherObserved
        cases otherObserved
        have refEq := readObject_unique read otherRead (keyOf.trans (otherKey ▸ otherRef).symm)
        subst refEq
        rw [read] at otherRead
        cases otherRead
        refine ⟨other, otherIn, hits_of_mem (by rw [← otherEdges]; exact inside) edgeKey⟩
  have start : Start hash root.data.observe before.live found (objectKey (.record root.reference))
      (objectKey (.record before.reference)) keys₀ :=
    ⟨E, freshItems, unique, closedOld, oldIn, parents⟩
  have inv := start.inv
  have validatedStart := start.validated
  have startPresent : ∀ key, StoreReach hash root.data.observe
      (objectKey (.record root.reference)) key →
      (startOf before.live found (objectKey (.record root.reference))).contains key = true := by
    intro key reached
    have inReads := complete key reached
    exact inv.sub key (List.mem_append.mpr (readsSplit key inReads))
  have descend : ∀ parent,
      (startOf before.live found (objectKey (.record root.reference))).contains parent = true →
      ¬ Reach (startOf before.live found (objectKey (.record root.reference)))
        (objectKey (.record root.reference)) parent →
      ∀ ref ∈ edgesOf (startOf before.live found (objectKey (.record root.reference))) parent,
        rank₀ (objectKey ref) < rank₀ parent := by
    intro parent contained far ref member
    have inside := (inv.present parent).mp (contains_iff.mp contained)
    rcases List.mem_append.mp inside with old | new
    · have absent : parent ∉ found.map LiveNew.key := fun inFound =>
        ((foundKeys parent).mp inFound).2 ▸ (liveKey parent).mpr old |> Bool.false_ne_true
      have edgesAt : edgesOf (startOf before.live found (objectKey (.record root.reference)))
          parent = edgesOf before.live parent := by
        unfold edgesOf
        rw [find_startOf, find_foldl_add_out found before.live parent (fun item member same =>
          absent (List.mem_map.mpr ⟨item, member, same⟩))]
        cases before.live.find? parent <;> simp
      rw [edgesAt] at member
      obtain ⟨entry, found'⟩ := (E.support parent).mpr old
      unfold edgesOf at member
      rw [found'] at member
      obtain ⟨-, -, -, lower⟩ := sound₀.closed parent entry found' ref member
      exact lower
    · exfalso
      have inReads := ((foundKeys parent).mp new).1
      exact far (reach_of_store validatedStart startPresent parent (soundReads parent inReads))
  refine ⟨final, reads, keys₀, visited, start, fun out kept invFinal => ?_⟩
  have cascade := cascade_exact invFinal rank₀ descend
  intro key
  rw [cascade key]
  constructor
  · rintro ⟨-, reached⟩
    exact complete key (store_of_reach validatedStart key reached)
  · intro inside
    exact ⟨inv.sub key (List.mem_append.mpr (readsSplit key inside)),
      reach_of_store validatedStart startPresent key (soundReads key inside)⟩

theorem Start.finished {hash : Hash} {observe : ObjectObservations} {live : LiveSet}
    {found : List LiveNew} {newRoot oldRoot : ObjectKey} {keys : List ObjectKey}
    (start : Start hash observe live found newRoot oldRoot keys) :
    ∃ kept, Inv (startOf live found newRoot) observe newRoot
      (live.advance found (some newRoot) (some oldRoot)) kept [] := by
  rw [advance_eq]
  refine release_cascade _ (startOf live found newRoot) _ _ start.inv ?_
  have total := start.inv.edges
  simp only [List.length_cons, List.length_nil]
  show _ ≤ (startOf live found newRoot).edges + (startOf live found newRoot).objects + 1
  omega

/-- `exact_seal`'s core over any seal's walk facts: a root whose data keeps the candidate's bytes
(which keep the previous root's) and whose live set = the previous one advanced by the root walk is
exact. -/
theorem exact_of_walk {hash : Hash} {before root : SealedRoot} {candidate : CandidateData}
    {fast : FastCache} {found : List LiveNew}
    (exact : LiveExact hash before.data.observe before.live before.reference)
    (keeps : Keeps before.data candidate) (keepsRoot : Keeps candidate root.data)
    (walked : traverseLive hash root.data.observe before.live addressKeyBudget {}
      [.enter (.record root.reference)] [] = (.ok fast, found))
    (liveEq : root.live = before.live.advance found (some (objectKey (.record root.reference)))
      (some (objectKey (.record before.reference)))) :
    LiveExact hash root.data.observe root.live root.reference := by
  obtain ⟨final, reads, keys, visited, start, same⟩ := walk_facts exact keeps keepsRoot walked
  obtain ⟨kept, inv⟩ := start.finished
  refine ⟨final, reads, kept, visited, same _ _ inv, ?_⟩
  rw [liveEq]
  exact exact_of_inv inv start.validated

/-- SW-K1 `liveExact_seal`: a shipped seal over a candidate that keeps the previous root's bytes
leaves its root's live set exact. -/
theorem exact_seal {founder : String} {hash : Hash} {limits : Limits} {before root : SealedRoot}
    {state : State} {candidate : CandidateData} {now : Nat}
    (exact : LiveExact hash before.data.observe before.live before.reference)
    (keeps : Keeps before.data candidate)
    (sealed : sealBatchLive founder hash limits before state candidate now = .ok root) :
    LiveExact hash root.data.observe root.live root.reference := by
  obtain ⟨keepsRoot, fast, found, walked, liveEq, -⟩ := sealBatchLive_spec sealed
  exact exact_of_walk exact keeps keepsRoot walked liveEq

/-! ### Genesis: every key NEW, no release -/

theorem fresh_inv {hash : Hash} {observe : ObjectObservations} {newRoot : ObjectKey}
    {found : List LiveNew} (fresh : ∀ item ∈ found, NewRead hash observe {} item)
    (unique : (found.map LiveNew.key).Nodup)
    (parents : ∀ item ∈ found, item.key ≠ newRoot →
      ∃ parent ∈ found, 0 < hits parent.edges item.key) :
    Inv (startOf {} found newRoot) observe newRoot (startOf {} found newRoot)
      (found.map LiveNew.key) [] := by
  have addedNew : ∀ item ∈ found,
      (found.foldl LiveSet.add {}).find? item.key = some ⟨item.ref, item.edges, 0⟩ :=
    fun item member => find_foldl_add_mem found {} item member unique
  have addedOld : ∀ key, key ∉ found.map LiveNew.key →
      (found.foldl LiveSet.add {}).find? key = none := by
    intro key absent
    rw [find_foldl_add_out found {} key (fun item member same =>
      absent (List.mem_map.mpr ⟨item, member, same⟩))]
    simp [LiveSet.find?]
  have baseNew : ∀ item ∈ found, edgesOf (startOf {} found newRoot) item.key = item.edges ∧
      refBytes (startOf {} found newRoot) item.key = item.ref.bytes := by
    intro item member
    simp [edgesOf, refBytes, find_startOf, addedNew item member]
  have occNew : ∀ key, occ (startOf {} found newRoot) (found.map LiveNew.key) key =
      (found.map fun item => hits item.edges key).sum := by
    intro key
    unfold occ
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro item member
    simp only [Function.comp_apply, (baseNew item member).1]
  have presentIff : ∀ key, (∃ entry, (startOf {} found newRoot).find? key = some entry) ↔
      key ∈ found.map LiveNew.key := by
    intro key
    rw [find_startOf]
    by_cases inFound : key ∈ found.map LiveNew.key
    · obtain ⟨item, member, rfl⟩ := List.mem_map.mp inFound
      simp [addedNew item member, List.mem_map.mpr ⟨item, member, rfl⟩]
    · rw [addedOld key inFound]
      simp [inFound]
  have emptyTotals := totals_foldl_add found ({} : LiveSet)
  refine ⟨unique, presentIff, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro key inside
    exact contains_iff.mpr ((presentIff key).mpr inside)
  · intro key entry found'
    exact ⟨entry, found', rfl, rfl⟩
  · intro key entry found'
    rw [occNew]
    rw [find_startOf] at found'
    by_cases inFound : key ∈ found.map LiveNew.key
    · obtain ⟨item, member, rfl⟩ := List.mem_map.mp inFound
      rw [addedNew item member] at found'
      simp only [Option.map_some, Option.some.injEq] at found'
      subst found'
      simp
    · rw [addedOld key inFound] at found'
      cases found'
  · intro key entry found'
    rw [find_startOf] at found'
    by_cases inFound : key ∈ found.map LiveNew.key
    · obtain ⟨item, member, rfl⟩ := List.mem_map.mp inFound
      rw [addedNew item member] at found'
      simp only [Option.map_some, Option.some.injEq] at found'
      subst found'
      by_cases isRoot : item.key = newRoot
      · simp [isRoot]
      · obtain ⟨parent, parentIn, hit⟩ := parents item member isRoot
        have bound := FvapiProof.Store.Traversal.member_le_sum
          (found.map fun item' => hits item'.edges item.key) (hits parent.edges item.key)
          (List.mem_map.mpr ⟨parent, parentIn, rfl⟩)
        simp only
        omega
    · rw [addedOld key inFound] at found'
      cases found'
  · intro key _ contained
    exact (presentIff key).mp (contains_iff.mp contained)
  · intro key
    rw [(same_startOf {} found newRoot).1]
    by_cases inFound : key ∈ found.map LiveNew.key
    · obtain ⟨item, member, rfl⟩ := List.mem_map.mp inFound
      rw [backing_foldl_add_mem found {} item member unique]
      simp only [List.mem_map.mpr ⟨item, member, rfl⟩, ↓reduceIte]
      exact (fresh item member).2.1.symm
    · rw [backing_foldl_add_out found {} key (fun item member same =>
        inFound (List.mem_map.mpr ⟨item, member, same⟩))]
      simp only [inFound, ↓reduceIte]
      rfl
  · rw [(same_startOf {} found newRoot).2.1, emptyTotals.1, List.map_map]
    simp only [Nat.zero_add]
    show _ = _
    congr 1
    apply List.map_congr_left
    intro item member
    simp only [Function.comp_apply, (baseNew item member).2]
    obtain ⟨-, -, -, value, read, -⟩ := fresh item member
    exact (FvapiProof.Store.AdmissionLoans.readObject_ok_len read)
  · rw [(same_startOf {} found newRoot).2.2.1, emptyTotals.2.1, List.length_map]
    show 0 + found.length = found.length
    omega
  · rw [(same_startOf {} found newRoot).2.2.2, emptyTotals.2.2, List.map_map]
    simp only [Nat.zero_add]
    show _ = _
    congr 1
    apply List.map_congr_left
    intro item member
    simp only [Function.comp_apply, (baseNew item member).1]

theorem sealGenesisLive_spec {founder : String} {hash : Hash} {store : String} {now : Nat}
    {root : SealedRoot} (sealed : sealGenesisLive founder hash store now = .ok root) :
    ∃ fast found,
      traverseLive hash root.data.observe {} addressKeyBudget {}
        [.enter (.record root.reference)] [] = (.ok fast, found) ∧
      root.live = startOf {} found (objectKey (.record root.reference)) ∧
      root.fresh = found.map LiveNew.key := by
  unfold sealGenesisLive Fvapi.Store.finishLive at sealed
  dsimp only at sealed
  simp only [ne_eq, not_true_eq_false, ↓reduceIte] at sealed
  obtain ⟨⟨written, reference⟩, put, sealed⟩ := FvapiProof.Store.TierB.bind_eq_ok sealed
  obtain ⟨fast, walked, sealed⟩ := FvapiProof.Store.TierB.bind_eq_ok sealed
  simp only [pure, Except.pure, Except.ok.injEq] at sealed
  subst sealed
  exact ⟨fast, _, Prod.ext walked rfl, rfl, rfl⟩

/-- SW-K1 `liveExact_genesis`: the shipped genesis seal's live set is exact. -/
theorem exact_genesis {founder : String} {hash : Hash} {store : String} {now : Nat}
    {root : SealedRoot} (sealed : sealGenesisLive founder hash store now = .ok root) :
    LiveExact hash root.data.observe root.live root.reference := by
  obtain ⟨fast, found, walked, liveEq, -⟩ := sealGenesisLive_spec sealed
  have matched := traverseLive_matches (live_sound_empty hash root.data.observe (fun _ => 0))
    (.record root.reference)
  rw [walked] at matched
  cases frozenRun : traverse hash root.data.observe addressKeyBudget []
      [VisitTask.enter (ObjectRef.record root.reference)] [] with
  | mk frozenResult reads =>
  rw [frozenRun] at matched
  cases frozenResult with
  | error e => exact absurd matched (by simp [Matches])
  | ok final =>
  simp only [Matches] at matched
  have filterAll : reads.filter (fun key => !({} : LiveSet).contains key) = reads := by
    apply List.filter_eq_self.mpr
    intro key _
    simp [LiveSet.contains]
  rw [filterAll] at matched
  have visited : visitList hash root.data.observe [] [.record root.reference] =
      (.ok final, reads) := frozenRun
  obtain ⟨-, -, -, complete⟩ := visit_closure visited
  have soundReads := visit_sound visited
  have freshItems : ∀ item ∈ found, NewRead hash root.data.observe {} item := by
    have all := traverseLive_found hash root.data.observe {} addressKeyBudget {}
      [.enter (.record root.reference)] [] (by simp)
    rw [walked] at all
    exact all
  have unique : (found.map LiveNew.key).Nodup := by
    rw [matched]
    exact visit_reads_nodup visited
  have parents : ∀ item ∈ found, item.key ≠ objectKey (.record root.reference) →
      ∃ parent ∈ found, 0 < hits parent.edges item.key := by
    intro item member notRoot
    have inReads : item.key ∈ reads := by
      rw [← matched]
      exact List.mem_map.mpr ⟨item, member, rfl⟩
    rcases store_reach_cases (soundReads item.key inReads) with isRoot |
      ⟨parent, reference, edge, bytes, value, reachedParent, keyOf, observed, read, inside, edgeKey⟩
    · exact absurd isRoot notRoot
    · have parentIn := complete parent reachedParent
      rw [← matched] at parentIn
      obtain ⟨other, otherIn, otherKey⟩ := List.mem_map.mp parentIn
      obtain ⟨otherRef, otherObserved, -, otherValue, otherRead, otherEdges⟩ :=
        freshItems other otherIn
      rw [otherKey, observed] at otherObserved
      cases otherObserved
      have refEq := readObject_unique read otherRead (keyOf.trans (otherKey ▸ otherRef).symm)
      subst refEq
      rw [read] at otherRead
      cases otherRead
      exact ⟨other, otherIn, hits_of_mem (by rw [← otherEdges]; exact inside) edgeKey⟩
  have inv := fresh_inv freshItems unique parents
  have validatedStart : Validated hash root.data.observe
      (startOf {} found (objectKey (.record root.reference))) := by
    intro key entry lookup
    rw [find_startOf] at lookup
    by_cases inFound : key ∈ found.map LiveNew.key
    · obtain ⟨item, member, rfl⟩ := List.mem_map.mp inFound
      rw [find_foldl_add_mem found {} item member unique] at lookup
      simp only [Option.map_some, Option.some.injEq] at lookup
      subst lookup
      obtain ⟨itemKey, itemObserved, -, value, read, edges⟩ := freshItems item member
      exact ⟨itemKey, item.bytes, value, itemObserved, read, edges⟩
    · rw [find_foldl_add_out found {} key (fun item member same =>
        inFound (List.mem_map.mpr ⟨item, member, same⟩))] at lookup
      simp [LiveSet.find?] at lookup
  refine ⟨final, reads, found.map LiveNew.key, visited, fun key => by rw [matched], ?_⟩
  rw [liveEq]
  exact exact_of_inv inv validatedStart

end FvapiProof.Store.LiveExact
