import FvapiProof.Store.AdmissionLoans
import FvapiProof.Store.TraversalBudget
import FvapiProof.Store.TraversalTotal
import FvapiProof.Store.Formats.Cache
import Std.Data.TreeMap.Lemmas

/-! Store walks SW-K1: the pruned walk (`traverseLive`) refines the frozen walk (`traverse`) when
the live set is sound over the observations (`LiveSound`): the same first error, and on success
the pruned walk's NEW reads = the frozen reads outside the live set, in order. The frozen walk
re-reads a live key's uncached subgraph (`old_walk`: it always succeeds and adds only black live
keys); the pruned walk skips it. -/
namespace FvapiProof.Store.LiveWalk

open Fvapi.Store

/-! ### Reads -/

theorem decodePayload_kind {e : Kind} {v p : Fvapi.Json.Value} (h : decodePayload e v = .ok p) :
    kindOfName (textAt v "kind") = some e := by
  unfold decodePayload at h
  split at h
  · cases h
  · split at h
    · cases h
    · next kind found =>
      split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · next same =>
            have equal : kind = e := Classical.byContradiction same
            exact equal ▸ found

theorem decodeRecord_kind {e : Kind} {bytes : Bytes} {p : Fvapi.Json.Value}
    (h : decodeRecord e bytes = .ok p) :
    ∃ v, Fvapi.Json.decode bytes.toByteArray = .ok v ∧ kindOfName (textAt v "kind") = some e := by
  unfold decodeRecord at h
  split at h
  · cases h
  · next v hv =>
    split at h
    · exact ⟨v, hv, decodePayload_kind h⟩
    · cases h

theorem readObject_valid {hash : Hash} {reference : ObjectRef} {source : SourceRead}
    {value : ObjectValue} (h : readObject hash reference source = .ok value) :
    reference.Valid := by
  unfold readObject at h
  split at h
  · cases h
  · next valid => exact Classical.byContradiction valid

/-- Two references that read the same bytes and share a key are one reference: the key fixes the
space + digest, the bytes the length, a record's envelope its kind. -/
theorem readObject_unique {hash : Hash} {first second : ObjectRef} {bytes : Bytes}
    {v w : ObjectValue} (hf : readObject hash first (.bytes bytes) = .ok v)
    (hs : readObject hash second (.bytes bytes) = .ok w)
    (same : objectKey first = objectKey second) : first = second := by
  have lf := FvapiProof.Store.AdmissionLoans.readObject_ok_len hf
  have ls := FvapiProof.Store.AdmissionLoans.readObject_ok_len hs
  cases first with
  | blob a =>
    cases second with
    | blob b =>
      obtain ⟨da, ba⟩ := a
      obtain ⟨db, bb⟩ := b
      simp only [objectKey, ObjectKey.mk.injEq, true_and] at same
      simp only [ObjectRef.bytes] at lf ls
      subst same
      have : ba = bb := by omega
      subst this
      rfl
    | record b => simp [objectKey] at same
  | record a =>
    cases second with
    | blob b => simp [objectKey] at same
    | record b =>
      obtain ⟨pa, -, da⟩ := FvapiProof.Store.AdmissionLoans.readObject_record_ok hf
      obtain ⟨pb, -, db⟩ := FvapiProof.Store.AdmissionLoans.readObject_record_ok hs
      obtain ⟨va, hva, ka⟩ := decodeRecord_kind da
      obtain ⟨vb, hvb, kb⟩ := decodeRecord_kind db
      rw [hva] at hvb
      cases hvb
      have kinds : a.kind = b.kind := Option.some.inj (ka.symm.trans kb)
      obtain ⟨ak, ad, ab⟩ := a
      obtain ⟨bk, bd, bb⟩ := b
      simp only [objectKey, ObjectKey.mk.injEq, true_and] at same
      simp only [ObjectRef.bytes] at lf ls
      simp only at kinds
      subst same
      subst kinds
      have : ab = bb := by omega
      subst this
      rfl

/-! ### Fuel: the frozen walk reads distinct valid keys, so its budget never runs out. -/

private theorem nodup_map_injective {α β : Type} {f : α → β} (inj : ∀ a b, f a = f b → a = b) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: rest, h => by
    obtain ⟨absent, tail⟩ := List.nodup_cons.mp h
    refine List.nodup_cons.mpr ⟨fun member => ?_, nodup_map_injective inj tail⟩
    obtain ⟨b, inside, same⟩ := List.mem_map.mp member
    exact absent (inj b a same ▸ inside)

theorem key_budget (keys : List ObjectKey) (unique : keys.Nodup)
    (valid : ∀ key ∈ keys, ∃ reference : ObjectRef, reference.Valid ∧ objectKey reference = key) :
    keys.length < addressKeyBudget := by
  have injective : ∀ a b : ObjectKey,
      FvapiSpec.Store.Formats.Convert.key a = FvapiSpec.Store.Formats.Convert.key b → a = b :=
    fun a b same => by
      simpa only [FvapiProof.Store.Formats.key_roundtrip_prod] using
        congrArg FvapiSpec.Store.Formats.Convert.keyBack same
  have keyValid : ∀ key ∈ keys.map FvapiSpec.Store.Formats.Convert.key,
      FvapiProof.Store.Traversal.KeyValid key := by
    intro key member
    obtain ⟨original, inside, rfl⟩ := List.mem_map.mp member
    obtain ⟨reference, ok, rfl⟩ := valid original inside
    rw [FvapiProof.Store.Formats.key_of_object]
    apply FvapiProof.Store.Traversal.reference_key_valid
    have back := FvapiProof.Store.Formats.object_valid
      (FvapiSpec.Store.Formats.Convert.object reference)
    rw [FvapiProof.Store.Formats.object_roundtrip_prod] at back
    exact back.mp ok
  have bound := FvapiProof.Store.Traversal.fresh_key_budget _
    (nodup_map_injective injective unique) keyValid
  simpa only [List.length_map] using bound

/-! ### Live-set lookups -/

private instance : Ord (Bool × String) := lexOrd

theorem live_compare_pair (first second : Bool × String) :
    liveCompare first second = compare first second := by
  obtain ⟨first, a⟩ := first
  obtain ⟨second, b⟩ := second
  cases first <;> cases second <;> rfl

instance : Std.TransCmp liveCompare := by
  have same : liveCompare = (compare : Bool × String → Bool × String → Ordering) :=
    funext fun first => funext fun second => live_compare_pair first second
  rw [same]
  infer_instance

instance : Std.LawfulEqCmp liveCompare := by
  have same : liveCompare = (compare : Bool × String → Bool × String → Ordering) :=
    funext fun first => funext fun second => live_compare_pair first second
  rw [same]
  infer_instance

theorem live_address_injective (first second : ObjectKey) :
    liveAddress first = liveAddress second ↔ first = second := by
  obtain ⟨first, ⟨a⟩⟩ := first
  obtain ⟨second, ⟨b⟩⟩ := second
  cases first <;> cases second <;> simp [liveAddress]

theorem contains_iff {live : LiveSet} {key : ObjectKey} :
    live.contains key = true ↔ ∃ entry, live.find? key = some entry := by
  unfold LiveSet.contains LiveSet.find?
  rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.contains_eq_isSome_getElem?]
  cases live.map[liveAddress key]? <;> simp

theorem contains_of_find {live : LiveSet} {key : ObjectKey} {entry : LiveEntry}
    (found : live.find? key = some entry) : live.contains key = true :=
  contains_iff.mpr ⟨entry, found⟩

theorem find_none_of_contains {live : LiveSet} {key : ObjectKey}
    (absent : live.contains key = false) : live.find? key = none := by
  cases found : live.find? key with
  | none => rfl
  | some entry => simp [contains_of_find found] at absent

/-! ### Soundness: what the pruned walk relies on -/

/-- `live` is sound over `observe`: each entry = a stored object its reference reads (decoded
references = `edges`), closed under its edges with their exact references, ranked (each edge
descends), and the backing = `observe` on every live key. -/
structure LiveSound (hash : Hash) (observe : ObjectObservations) (live : LiveSet)
    (rank : ObjectKey → Nat) : Prop where
  entry : ∀ key entry, live.find? key = some entry →
    objectKey entry.ref = key ∧ ∃ bytes value, observe key = .bytes bytes ∧
      readObject hash entry.ref (.bytes bytes) = .ok value ∧ valueEdges value = entry.edges
  closed : ∀ key entry, live.find? key = some entry → ∀ edge ∈ entry.edges,
    ∃ child, live.find? (objectKey edge) = some child ∧ child.ref = edge ∧
      rank (objectKey edge) < rank key
  backing : ∀ key, live.contains key = true → live.backing.observe key = observe key

/-! ### The frozen walk's steps (full results) -/

section Steps
variable (hash : Hash) (O : ObjectObservations) (fuel : Nat) (cache : ReadCache)
  (reference : ObjectRef) (rest : List VisitTask) (readsRev : List ObjectKey)

theorem trav_hit_error (entry : CacheEntry) (valid : reference.Valid)
    (hc : cached cache (objectKey reference) = some entry) (e : ReadError)
    (he : readObject hash reference (.bytes entry.bytes) = .error e) :
    traverse hash O fuel cache (.enter reference :: rest) readsRev =
      (.error e, readsRev.reverse) := by
  conv => lhs; unfold traverse
  simp [valid, hc, he]

theorem trav_hit_gray (entry : CacheEntry) (valid : reference.Valid)
    (hc : cached cache (objectKey reference) = some entry) (v : ObjectValue)
    (hv : readObject hash reference (.bytes entry.bytes) = .ok v) (hg : entry.shade = .gray) :
    traverse hash O fuel cache (.enter reference :: rest) readsRev =
      (.error (.corrupt .graph), readsRev.reverse) := by
  conv => lhs; unfold traverse
  simp [valid, hc, hv, hg]

theorem trav_miss_error (valid : reference.Valid) (hc : cached cache (objectKey reference) = none)
    (e : ReadError) (he : readObject hash reference (O (objectKey reference)) = .error e) :
    traverse hash O fuel cache (.enter reference :: rest) readsRev =
      (.error e, (objectKey reference :: readsRev).reverse) := by
  conv => lhs; unfold traverse
  simp [valid, hc, he]

end Steps

/-! ### Cache facts -/

theorem cached_some {cache : ReadCache} {key : ObjectKey} {entry : CacheEntry}
    (found : cached cache key = some entry) : entry ∈ cache ∧ entry.key = key := by
  unfold cached at found
  exact ⟨List.mem_of_find?_eq_some found, by simpa using List.find?_some found⟩

theorem cached_none {cache : ReadCache} {key : ObjectKey} (missing : cached cache key = none) :
    key ∉ cache.map CacheEntry.key := by
  unfold cached at missing
  intro member
  obtain ⟨entry, inside, rfl⟩ := List.mem_map.mp member
  have := List.find?_eq_none.mp missing entry inside
  simp at this

theorem cached_filter {cache : ReadCache} {key : ObjectKey} (p : CacheEntry → Bool)
    (keep : ∀ entry ∈ cache, entry.key = key → p entry = true) :
    cached (cache.filter p) key = cached cache key := by
  induction cache with
  | nil => rfl
  | cons head tail ih =>
    have tailKeep : ∀ entry ∈ tail, entry.key = key → p entry = true :=
      fun entry member same => keep entry (List.mem_cons_of_mem _ member) same
    by_cases same : head.key = key
    · have kept := keep head List.mem_cons_self same
      simp [cached, kept, same]
    · have rest := ih tailKeep
      unfold cached at rest ⊢
      by_cases kept : p head = true
      · simp [kept, same, rest]
      · simp [kept, same, rest]

theorem blacken_eq_map (cache : ReadCache) (key : ObjectKey) :
    blacken cache key =
      cache.map fun item => if item.key = key then { item with shade := .black } else item := rfl

theorem blacken_absent {cache : ReadCache} {key : ObjectKey}
    (absent : key ∉ cache.map CacheEntry.key) : blacken cache key = cache := by
  rw [blacken_eq_map]
  conv => rhs; rw [← List.map_id cache]
  apply List.map_congr_left
  intro item member
  have : item.key ≠ key := fun same => absent (List.mem_map.mpr ⟨item, member, same⟩)
  simp [this]

theorem blacken_append (first second : ReadCache) (key : ObjectKey) :
    blacken (first ++ second) key = blacken first key ++ blacken second key := by
  simp [blacken_eq_map, List.map_append]

theorem blacken_keys (cache : ReadCache) (key : ObjectKey) :
    (blacken cache key).map CacheEntry.key = cache.map CacheEntry.key := by
  rw [blacken_eq_map, List.map_map]
  apply List.map_congr_left
  intro item _
  by_cases same : item.key = key <;> simp [same]

theorem mem_blacken {cache : ReadCache} {key : ObjectKey} {entry : CacheEntry}
    (member : entry ∈ blacken cache key) :
    ∃ original ∈ cache, entry.key = original.key ∧ entry.bytes = original.bytes ∧
      (original.key = key → entry.shade = .black) ∧ (original.key ≠ key → entry = original) := by
  rw [blacken_eq_map] at member
  obtain ⟨original, inside, rfl⟩ := List.mem_map.mp member
  refine ⟨original, inside, ?_, ?_, ?_, ?_⟩ <;> by_cases same : original.key = key <;> simp [same]

theorem filter_blacken (cache : ReadCache) (key : ObjectKey) (p : ObjectKey → Bool) :
    (blacken cache key).filter (fun entry => p entry.key) =
      blacken (cache.filter fun entry => p entry.key) key := by
  rw [blacken_eq_map, blacken_eq_map, List.filter_map]
  congr 1
  apply List.filter_congr
  intro item _
  by_cases same : item.key = key <;> simp [same]

/-! ### The frozen walk over a live key's uncached subgraph -/

/-- Frozen-walk cache facts: entries hold `observe`'s bytes; keys distinct + valid. -/
structure Frozen (observe : ObjectObservations) (cache : ReadCache) : Prop where
  aligned : ∀ entry ∈ cache, observe entry.key = .bytes entry.bytes
  distinct : (cache.map CacheEntry.key).Nodup
  valid : ∀ entry ∈ cache, ∃ reference : ObjectRef, reference.Valid ∧
    objectKey reference = entry.key

theorem frozen_budget {observe : ObjectObservations} {cache : ReadCache}
    (frozen : Frozen observe cache) : cache.length < addressKeyBudget := by
  have bound := key_budget (cache.map CacheEntry.key) frozen.distinct (by
    intro key member
    obtain ⟨entry, inside, rfl⟩ := List.mem_map.mp member
    exact frozen.valid entry inside)
  simpa using bound

theorem frozen_push {observe : ObjectObservations} {cache : ReadCache} {reference : ObjectRef}
    {bytes : Bytes} {shade : Shade} (frozen : Frozen observe cache) (valid : reference.Valid)
    (absent : objectKey reference ∉ cache.map CacheEntry.key)
    (observed : observe (objectKey reference) = .bytes bytes) :
    Frozen observe (cache ++ [⟨objectKey reference, bytes, shade⟩]) where
  aligned := by
    intro entry member
    rcases List.mem_append.mp member with inside | last
    · exact frozen.aligned entry inside
    · simp only [List.mem_singleton] at last
      subst last
      exact observed
  distinct := by
    rw [List.map_append, List.nodup_append]
    exact ⟨frozen.distinct, by simp, by
      intro a inside b last same
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at last
      subst last
      exact absent (same ▸ inside)⟩
  valid := by
    intro entry member
    rcases List.mem_append.mp member with inside | last
    · exact frozen.valid entry inside
    · simp only [List.mem_singleton] at last
      subst last
      exact ⟨reference, valid, rfl⟩

theorem frozen_blacken {observe : ObjectObservations} {cache : ReadCache} {key : ObjectKey}
    (frozen : Frozen observe cache) : Frozen observe (blacken cache key) where
  aligned := by
    intro entry member
    obtain ⟨original, inside, sameKey, sameBytes, -, -⟩ := mem_blacken member
    rw [sameKey, sameBytes]
    exact frozen.aligned original inside
  distinct := by
    rw [blacken_keys]
    exact frozen.distinct
  valid := by
    intro entry member
    obtain ⟨original, inside, sameKey, -, -, -⟩ := mem_blacken member
    rw [sameKey]
    exact frozen.valid original inside

/-- Entering live key `reference` (its entry's own reference) that the frozen walk has not
cached: the walk reads exactly the uncached live descendants, each once, all black at the end,
and continues with `rest`. Gray live entries rank above `reference` (the walk's own path). -/
theorem old_walk {hash : Hash} {observe : ObjectObservations} {live : LiveSet}
    {rank : ObjectKey → Nat} (sound : LiveSound hash observe live rank) (n : Nat) :
    ∀ (reference : ObjectRef) (entry : LiveEntry),
      live.find? (objectKey reference) = some entry → entry.ref = reference →
      rank (objectKey reference) < n →
    ∀ (fuel : Nat) (cache : ReadCache) (rest : List VisitTask) (readsRev : List ObjectKey),
      Frozen observe cache → fuel + cache.length = addressKeyBudget →
      (∀ e ∈ cache, e.shade = .gray → live.contains e.key = true →
        rank (objectKey reference) < rank e.key) →
      ∃ added : ReadCache, (∀ e ∈ added, live.contains e.key = true ∧ e.shade = .black) ∧
        Frozen observe (cache ++ added) ∧
        traverse hash observe fuel cache (.enter reference :: rest) readsRev =
          traverse hash observe (fuel - added.length) (cache ++ added) rest
            ((added.map CacheEntry.key).reverse ++ readsRev) := by
  induction n with
  | zero => intro _ _ _ _ bound; omega
  | succ n ih =>
    intro reference entry found own bound fuel cache rest readsRev frozen budget gray
    obtain ⟨-, bytes, value, observed, read, edgesOf⟩ := sound.entry _ entry found
    rw [own] at read
    have valid := readObject_valid read
    have liveKey := contains_of_find found
    cases hc : cached cache (objectKey reference) with
    | some cachedEntry =>
      obtain ⟨member, cachedKey⟩ := cached_some hc
      have aligned := frozen.aligned cachedEntry member
      rw [cachedKey, observed] at aligned
      have sameBytes : cachedEntry.bytes = bytes := (SourceRead.bytes.inj aligned).symm
      have black : cachedEntry.shade ≠ .gray := by
        intro isGray
        have above := gray cachedEntry member isGray (by rw [cachedKey]; exact liveKey)
        rw [cachedKey] at above
        exact Nat.lt_irrefl _ above
      refine ⟨[], by simp, by simpa using frozen, ?_⟩
      rw [FvapiProof.Store.AdmissionWalk.trav_hit_cont (hc := hc) (v := value)
        (hv := by rw [sameBytes]; exact read) (hg := black) (valid := valid)]
      simp
    | none =>
      have absent := cached_none hc
      have pushed : Frozen observe (cache ++ [⟨objectKey reference, bytes, .gray⟩]) :=
        frozen_push frozen valid absent observed
      have pushedBudget := frozen_budget pushed
      simp only [List.length_append, List.length_cons, List.length_nil] at pushedBudget
      obtain ⟨remaining, rfl⟩ : ∃ m, fuel = m + 1 := ⟨fuel - 1, by omega⟩
      have readSource : readObject hash reference (observe (objectKey reference)) = .ok value := by
        rw [observed]; exact read
      rw [FvapiProof.Store.AdmissionWalk.trav_miss_read (valid := valid) (hc := hc) (v := value)
        (hv := readSource) (b := bytes) (hs := observed) (m := remaining), edgesOf]
      -- The entry's edges, one live child at a time (each below `reference`).
      have walkEdges : ∀ (edges : List ObjectRef), (∀ e ∈ edges, e ∈ entry.edges) →
          ∀ (fuel' : Nat) (cache' : ReadCache) (readsRev' : List ObjectKey),
            Frozen observe cache' → fuel' + cache'.length = addressKeyBudget →
            (∀ e ∈ cache', e.shade = .gray → live.contains e.key = true →
              rank (objectKey reference) ≤ rank e.key) →
            ∃ added' : ReadCache,
              (∀ e ∈ added', live.contains e.key = true ∧ e.shade = .black) ∧
              Frozen observe (cache' ++ added') ∧
              traverse hash observe fuel' cache'
                  (edges.map VisitTask.enter ++ .finish (objectKey reference) :: rest) readsRev' =
                traverse hash observe (fuel' - added'.length) (cache' ++ added')
                  (.finish (objectKey reference) :: rest)
                  ((added'.map CacheEntry.key).reverse ++ readsRev') := by
        intro edges
        induction edges with
        | nil =>
          intro _ fuel' cache' readsRev' frozen' _ _
          exact ⟨[], by simp, by simpa using frozen', by simp⟩
        | cons edge others ihEdges =>
          intro inside fuel' cache' readsRev' frozen' budget' gray'
          obtain ⟨child, childFound, childRef, childRank⟩ :=
            sound.closed _ entry found edge (inside edge List.mem_cons_self)
          obtain ⟨first, firstLive, firstFrozen, firstWalk⟩ :=
            ih edge child childFound childRef (by omega) fuel' cache'
              (others.map VisitTask.enter ++ .finish (objectKey reference) :: rest) readsRev'
              frozen' budget' (by
                intro e member isGray isLive
                have := gray' e member isGray isLive
                omega)
          have firstBound := frozen_budget firstFrozen
          simp only [List.length_append] at firstBound
          obtain ⟨second, secondLive, secondFrozen, secondWalk⟩ :=
            ihEdges (fun e member => inside e (List.mem_cons_of_mem _ member))
              (fuel' - first.length) (cache' ++ first)
              ((first.map CacheEntry.key).reverse ++ readsRev') firstFrozen
              (by simp only [List.length_append]; omega) (by
                intro e member isGray isLive
                rcases List.mem_append.mp member with old | new
                · exact gray' e old isGray isLive
                · have := (firstLive e new).2
                  rw [this] at isGray
                  cases isGray)
          refine ⟨first ++ second, ?_, by simpa only [List.append_assoc] using secondFrozen, ?_⟩
          · intro e member
            rcases List.mem_append.mp member with a | b
            · exact firstLive e a
            · exact secondLive e b
          · rw [List.map_cons, List.cons_append, firstWalk, secondWalk]
            simp only [List.length_append, List.append_assoc, List.map_append,
              List.reverse_append, Nat.sub_sub]
      obtain ⟨added', addedLive, addedFrozen, edgesWalk⟩ :=
        walkEdges entry.edges (fun e member => member) remaining
          (cache ++ [⟨objectKey reference, bytes, .gray⟩]) (objectKey reference :: readsRev)
          pushed (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
          (by
            intro e member isGray isLive
            rcases List.mem_append.mp member with old | last
            · exact Nat.le_of_lt (gray e old isGray isLive)
            · simp only [List.mem_singleton] at last
              subst last
              exact Nat.le_refl _)
      have addedAbsent : objectKey reference ∉ added'.map CacheEntry.key := by
        have distinct := addedFrozen.distinct
        simp only [List.map_append, List.map_cons, List.append_assoc,
          List.singleton_append] at distinct
        exact (List.nodup_cons.mp (List.nodup_append.mp distinct).2.1).1
      rw [edgesWalk, FvapiProof.Store.AdmissionWalk.trav_finish, blacken_append, blacken_append,
        blacken_absent absent, blacken_absent addedAbsent]
      refine ⟨⟨objectKey reference, bytes, .black⟩ :: added', ?_, ?_, ?_⟩
      · intro e member
        rcases List.mem_cons.mp member with rfl | other
        · exact ⟨liveKey, rfl⟩
        · exact addedLive e other
      · have shaded := frozen_blacken (key := objectKey reference) addedFrozen
        rw [blacken_append, blacken_append, blacken_absent absent,
          blacken_absent addedAbsent] at shaded
        simpa [blacken_eq_map, List.append_assoc] using shaded
      · simp [blacken_eq_map, List.append_assoc, List.reverse_cons]

/-! ### The pruned walk's steps -/

section LiveSteps
variable (hash : Hash) (O : ObjectObservations) (live : LiveSet) (fuel : Nat)
  (fast : FastCache) (reference : ObjectRef) (rest : List VisitTask) (found : List LiveNew)

theorem live_nil : traverseLive hash O live fuel fast [] found = (.ok fast, found.reverse) := by
  conv => lhs; unfold traverseLive

theorem live_finish (key : ObjectKey) :
    traverseLive hash O live fuel fast (.finish key :: rest) found =
      traverseLive hash O live fuel (fast.blacken key) rest found := by
  conv => lhs; unfold traverseLive

theorem live_invalid (h : ¬ reference.Valid) :
    traverseLive hash O live fuel fast (.enter reference :: rest) found =
      (.error (.corrupt .reference), found.reverse) := by
  conv => lhs; unfold traverseLive
  simp [h]

theorem live_own (valid : reference.Valid) (entry : LiveEntry)
    (hf : live.find? (objectKey reference) = some entry) (own : entry.ref = reference) :
    traverseLive hash O live fuel fast (.enter reference :: rest) found =
      traverseLive hash O live fuel fast rest found := by
  conv => lhs; unfold traverseLive
  simp [valid, hf, own]

theorem live_alias_error (valid : reference.Valid) (entry : LiveEntry)
    (hf : live.find? (objectKey reference) = some entry) (other : entry.ref ≠ reference)
    (e : ReadError)
    (he : readObject hash reference (live.backing.observe (objectKey reference)) = .error e) :
    traverseLive hash O live fuel fast (.enter reference :: rest) found =
      (.error e, found.reverse) := by
  conv => lhs; unfold traverseLive
  simp [valid, hf, other, he]

theorem live_hit_error (valid : reference.Valid) (hf : live.find? (objectKey reference) = none)
    (entry : CacheEntry) (hc : fast.find? (objectKey reference) = some entry) (e : ReadError)
    (he : readObject hash reference (.bytes entry.bytes) = .error e) :
    traverseLive hash O live fuel fast (.enter reference :: rest) found =
      (.error e, found.reverse) := by
  conv => lhs; unfold traverseLive
  simp [valid, hf, hc, he]

theorem live_hit_gray (valid : reference.Valid) (hf : live.find? (objectKey reference) = none)
    (entry : CacheEntry) (hc : fast.find? (objectKey reference) = some entry) (v : ObjectValue)
    (hv : readObject hash reference (.bytes entry.bytes) = .ok v) (hg : entry.shade = .gray) :
    traverseLive hash O live fuel fast (.enter reference :: rest) found =
      (.error (.corrupt .graph), found.reverse) := by
  conv => lhs; unfold traverseLive
  simp [valid, hf, hc, hv, hg]

theorem live_hit_cont (valid : reference.Valid) (hf : live.find? (objectKey reference) = none)
    (entry : CacheEntry) (hc : fast.find? (objectKey reference) = some entry) (v : ObjectValue)
    (hv : readObject hash reference (.bytes entry.bytes) = .ok v) (hg : entry.shade ≠ .gray) :
    traverseLive hash O live fuel fast (.enter reference :: rest) found =
      traverseLive hash O live fuel fast rest found := by
  conv => lhs; unfold traverseLive
  simp [valid, hf, hc, hv, hg]

theorem live_miss_error (valid : reference.Valid) (hf : live.find? (objectKey reference) = none)
    (hc : fast.find? (objectKey reference) = none) (e : ReadError)
    (he : readObject hash reference (O (objectKey reference)) = .error e) :
    traverseLive hash O live fuel fast (.enter reference :: rest) found =
      (.error e, found.reverse) := by
  conv => lhs; unfold traverseLive
  simp [valid, hf, hc, he]

theorem live_miss_read (valid : reference.Valid) (hf : live.find? (objectKey reference) = none)
    (hc : fast.find? (objectKey reference) = none) (v : ObjectValue)
    (hv : readObject hash reference (O (objectKey reference)) = .ok v) (b : Bytes)
    (hs : O (objectKey reference) = .bytes b) (m : Nat) :
    traverseLive hash O live (m + 1) fast (.enter reference :: rest) found =
      traverseLive hash O live m (fast.push (objectKey reference) b)
        ((valueEdges v).map VisitTask.enter ++ .finish (objectKey reference) :: rest)
        (⟨objectKey reference, reference, b, valueEdges v⟩ :: found) := by
  rw [hs] at hv
  conv => lhs; unfold traverseLive
  simp [valid, hf, hc, hs, hv]

end LiveSteps

/-! ### The simulation -/

/-- The pruned walk's cache against the frozen walk's over the same tasks: the NEW entries (keys
outside `live`) identical in order + shade, every cached live key black. -/
structure Sync (live : LiveSet) (fast : FastCache) (cache : ReadCache) : Prop where
  fresh : fast.Represents (cache.filter fun entry => !live.contains entry.key)
  old : ∀ entry ∈ cache, live.contains entry.key = true → entry.shade = .black

/-- Agreeing results: the same first error, or both succeed and the pruned walk's NEW reads = the
frozen reads outside `live`, in order. -/
def Matches (live : LiveSet) :
    Except ReadError FastCache × List LiveNew → Except ReadError ReadCache × List ObjectKey → Prop
  | (.error first, _), (.error second, _) => first = second
  | (.ok _, found), (.ok _, reads) =>
    found.map LiveNew.key = reads.filter fun key => !live.contains key
  | _, _ => False

theorem live_sim {hash : Hash} {observe : ObjectObservations} {live : LiveSet}
    {rank : ObjectKey → Nat} (sound : LiveSound hash observe live rank) (fuelL fuelF : Nat)
    (fast : FastCache) (cache : ReadCache) (tasks : List VisitTask) (found : List LiveNew)
    (readsRev : List ObjectKey) (sync : Sync live fast cache) (frozen : Frozen observe cache)
    (budgetF : fuelF + cache.length = addressKeyBudget)
    (budgetL : fuelL + (cache.filter fun entry => !live.contains entry.key).length =
      addressKeyBudget)
    (reads : found.map LiveNew.key = readsRev.filter fun key => !live.contains key) :
    Matches live (traverseLive hash observe live fuelL fast tasks found)
      (traverse hash observe fuelF cache tasks readsRev) := by
  match tasks with
  | [] =>
    rw [live_nil]
    conv => rhs; unfold traverse
    simp only [Matches, List.map_reverse, reads, List.filter_reverse]
  | .finish key :: rest =>
    rw [live_finish, FvapiProof.Store.AdmissionWalk.trav_finish]
    have filtered := filter_blacken cache key (fun key => !live.contains key)
    refine live_sim sound fuelL fuelF (fast.blacken key) (blacken cache key) rest found readsRev
      ⟨?_, ?_⟩ (frozen_blacken frozen) (by rw [blacken_eq_map, List.length_map]; exact budgetF)
      (by rw [filtered, blacken_eq_map, List.length_map]; exact budgetL) reads
    · rw [filtered]
      exact FastCache.blacken_represents sync.fresh key
    · intro entry member isLive
      obtain ⟨original, inside, sameKey, -, shaded, unchanged⟩ := mem_blacken member
      by_cases same : original.key = key
      · exact shaded same
      · rw [unchanged same] at isLive ⊢
        exact sync.old original inside isLive
  | .enter reference :: rest =>
    by_cases valid : reference.Valid
    case neg =>
      rw [live_invalid (h := valid), FvapiProof.Store.AdmissionWalk.trav_invalid (h := valid)]
      rfl
    cases hf : live.find? (objectKey reference) with
    | some entry =>
      have liveKey := contains_of_find hf
      obtain ⟨keyOf, bytes, value, observed, read, -⟩ := sound.entry _ entry hf
      by_cases own : entry.ref = reference
      · rw [live_own (valid := valid) (entry := entry) (hf := hf) (own := own)]
        rw [own] at read
        cases hc : cached cache (objectKey reference) with
        | some cachedEntry =>
          obtain ⟨member, cachedKey⟩ := cached_some hc
          have aligned := frozen.aligned cachedEntry member
          rw [cachedKey, observed] at aligned
          have sameBytes : cachedEntry.bytes = bytes := (SourceRead.bytes.inj aligned).symm
          have black := sync.old cachedEntry member (by rw [cachedKey]; exact liveKey)
          rw [FvapiProof.Store.AdmissionWalk.trav_hit_cont (valid := valid) (hc := hc) (v := value)
            (hv := by rw [sameBytes]; exact read) (hg := by rw [black]; decide)]
          exact live_sim sound fuelL fuelF fast cache rest found readsRev sync frozen budgetF
            budgetL reads
        | none =>
          obtain ⟨added, addedLive, addedFrozen, walk⟩ :=
            old_walk sound (rank (objectKey reference) + 1) reference entry hf own
              (Nat.lt_succ_self _) fuelF cache rest readsRev frozen budgetF (by
                intro e member isGray isLive
                rw [sync.old e member isLive] at isGray
                cases isGray)
          rw [walk]
          have addedOut : added.filter (fun entry => !live.contains entry.key) = [] := by
            rw [List.filter_eq_nil_iff]
            intro e member
            simp [(addedLive e member).1]
          have bound := frozen_budget addedFrozen
          simp only [List.length_append] at bound
          refine live_sim sound fuelL (fuelF - added.length) fast (cache ++ added) rest found
            ((added.map CacheEntry.key).reverse ++ readsRev) ⟨?_, ?_⟩ addedFrozen
            (by simp only [List.length_append]; omega)
            (by rw [List.filter_append, addedOut, List.append_nil]; exact budgetL) ?_
          · rw [List.filter_append, addedOut, List.append_nil]
            exact sync.fresh
          · intro e member isLive
            rcases List.mem_append.mp member with old | new
            · exact sync.old e old isLive
            · exact (addedLive e new).2
          · rw [List.filter_append, reads]
            have none : ((added.map CacheEntry.key).reverse.filter
                fun key => !live.contains key) = [] := by
              rw [List.filter_eq_nil_iff]
              intro key member
              obtain ⟨e, inside, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp member)
              simp [(addedLive e inside).1]
            rw [none, List.nil_append]
      · have backing := sound.backing _ liveKey
        cases hr : readObject hash reference (.bytes bytes) with
        | ok other =>
          exact absurd (readObject_unique read hr keyOf) own
        | error e =>
          rw [live_alias_error (valid := valid) (entry := entry) (hf := hf) (other := own) (e := e)
            (he := by rw [backing, observed]; exact hr)]
          cases hc : cached cache (objectKey reference) with
          | some cachedEntry =>
            obtain ⟨member, cachedKey⟩ := cached_some hc
            have aligned := frozen.aligned cachedEntry member
            rw [cachedKey, observed] at aligned
            have sameBytes : cachedEntry.bytes = bytes := (SourceRead.bytes.inj aligned).symm
            rw [trav_hit_error (valid := valid) (hc := hc) (e := e)
              (he := by rw [sameBytes]; exact hr)]
            rfl
          | none =>
            rw [trav_miss_error (valid := valid) (hc := hc) (e := e)
              (he := by rw [observed]; exact hr)]
            rfl
    | none =>
      have absentLive : live.contains (objectKey reference) = false := by
        cases h : live.contains (objectKey reference) with
        | false => rfl
        | true =>
          obtain ⟨entry, found'⟩ := contains_iff.mp h
          rw [hf] at found'
          cases found'
      have fastFind : fast.find? (objectKey reference) = cached cache (objectKey reference) := by
        rw [FastCache.find?_eq sync.fresh]
        apply cached_filter
        intro entry _ same
        rw [same, absentLive]
        rfl
      cases hc : cached cache (objectKey reference) with
      | some cachedEntry =>
        have hfc : fast.find? (objectKey reference) = some cachedEntry := fastFind.trans hc
        cases hr : readObject hash reference (.bytes cachedEntry.bytes) with
        | error e =>
          rw [live_hit_error (valid := valid) (hf := hf) (hc := hfc) (he := hr),
            trav_hit_error (valid := valid) (hc := hc) (he := hr)]
          rfl
        | ok v =>
          by_cases gray : cachedEntry.shade = .gray
          · rw [live_hit_gray (valid := valid) (hf := hf) (hc := hfc) (hv := hr) (hg := gray),
              trav_hit_gray (valid := valid) (hc := hc) (hv := hr) (hg := gray)]
            rfl
          · rw [live_hit_cont (valid := valid) (hf := hf) (hc := hfc) (hv := hr) (hg := gray),
              FvapiProof.Store.AdmissionWalk.trav_hit_cont (valid := valid) (hc := hc) (v := v)
                (hv := hr) (hg := gray)]
            exact live_sim sound fuelL fuelF fast cache rest found readsRev sync frozen budgetF
              budgetL reads
      | none =>
        have hfc : fast.find? (objectKey reference) = none := fastFind.trans hc
        cases hr : readObject hash reference (observe (objectKey reference)) with
        | error e =>
          rw [live_miss_error (valid := valid) (hf := hf) (hc := hfc) (he := hr),
            trav_miss_error (valid := valid) (hc := hc) (he := hr)]
          rfl
        | ok v =>
          obtain ⟨b, hs⟩ := FvapiProof.Store.AdmissionWalk.readObject_ok_bytes hr
          have absent := cached_none hc
          have pushed : Frozen observe (cache ++ [⟨objectKey reference, b, .gray⟩]) :=
            frozen_push frozen valid absent hs
          have pushedBound := frozen_budget pushed
          simp only [List.length_append, List.length_cons, List.length_nil] at pushedBound
          have filteredLe := List.length_filter_le (fun entry : CacheEntry =>
            !live.contains entry.key) cache
          obtain ⟨mF, rfl⟩ : ∃ m, fuelF = m + 1 := ⟨fuelF - 1, by omega⟩
          obtain ⟨mL, rfl⟩ : ∃ m, fuelL = m + 1 := ⟨fuelL - 1, by omega⟩
          rw [live_miss_read (valid := valid) (hf := hf) (hc := hfc) (v := v) (hv := hr) (b := b)
              (hs := hs) (m := mL),
            FvapiProof.Store.AdmissionWalk.trav_miss_read (valid := valid) (hc := hc) (v := v)
              (hv := hr) (b := b) (hs := hs) (m := mF)]
          have filteredPush : (cache ++ [CacheEntry.mk (objectKey reference) b .gray]).filter
              (fun entry => !live.contains entry.key) =
                cache.filter (fun entry => !live.contains entry.key) ++
                  [CacheEntry.mk (objectKey reference) b .gray] := by
            rw [List.filter_append]
            simp [absentLive]
          refine live_sim sound mL mF (fast.push (objectKey reference) b)
            (cache ++ [⟨objectKey reference, b, .gray⟩])
            ((valueEdges v).map VisitTask.enter ++ .finish (objectKey reference) :: rest)
            (⟨objectKey reference, reference, b, valueEdges v⟩ :: found)
            (objectKey reference :: readsRev) ⟨?_, ?_⟩ pushed
            (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
            (by rw [filteredPush]; simp only [List.length_append, List.length_cons,
              List.length_nil]; omega) ?_
          · rw [filteredPush]
            exact FastCache.push_represents sync.fresh
              (by rw [← fastFind.trans hc, FastCache.find?_eq sync.fresh]) b
          · intro e member isLive
            rcases List.mem_append.mp member with old | last
            · exact sync.old e old isLive
            · simp only [List.mem_singleton] at last
              subst last
              simp [absentLive] at isLive
          · simp [absentLive, reads]
termination_by (fuelL, tasks.length)
decreasing_by all_goals simp_wf; omega

/-- The live walk from the root = the frozen walk from the root: same first error; on success the
NEW reads = the frozen reads outside the live set, in order. -/
theorem traverseLive_matches {hash : Hash} {observe : ObjectObservations} {live : LiveSet}
    {rank : ObjectKey → Nat} (sound : LiveSound hash observe live rank) (root : ObjectRef) :
    Matches live (traverseLive hash observe live addressKeyBudget {} [.enter root] [])
      (traverse hash observe addressKeyBudget [] [.enter root] []) :=
  live_sim sound addressKeyBudget addressKeyBudget {} [] [.enter root] [] []
    ⟨by simpa using FastCache.represents_empty, by simp⟩ ⟨by simp, by simp, by simp⟩
    (by simp) (by simp) (by simp)

end FvapiProof.Store.LiveWalk
