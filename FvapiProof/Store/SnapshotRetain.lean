import FvapiProof.Store.StartupRetain

open private Fvapi.Store.objectAddress Fvapi.Store.CandidateData.objects from Fvapi.Store.Candidates
open private Fvapi.Store.Startup.retainCache Fvapi.Store.Startup.graph from Fvapi.Store.Startup

/-! Retained startup bytes = the startup cache, key for key: `retainCache` over a coherent,
retainable cache observes exactly what the cache holds, so a sealed root reads its own closure. -/
namespace FvapiProof.Store.SnapshotRetain

open Fvapi.Store Fvapi.Json FvapiProof.Store.StartupRetain

/-- What a cache shows at a key: its first entry's bytes. -/
def cacheObserve (cache : ReadCache) (key : ObjectKey) : SourceRead :=
  ((cached cache key).map fun entry => SourceRead.bytes entry.bytes).getD .missing

theorem observe_append (done : ReadCache) (entry : CacheEntry) (key : ObjectKey)
    (coherent : ∀ first ∈ done, first.key = entry.key → first.bytes = entry.bytes) :
    cacheObserve (done ++ [entry]) key =
      if key = entry.key then .bytes entry.bytes else cacheObserve done key := by
  unfold cacheObserve cached
  rw [List.find?_append]
  cases found : done.find? (fun item => item.key == key) with
  | none =>
    by_cases same : key = entry.key
    · subst same
      simp
    · have different : (entry.key == key) = false := by
        simp only [beq_eq_false_iff_ne]
        exact Ne.symm same
      simp [different, same]
  | some first =>
    have firstKey : first.key = key := by simpa using List.find?_some found
    by_cases same : key = entry.key
    · have bytes := coherent first (List.mem_of_find?_eq_some found) (firstKey.trans same)
      simp [same, bytes]
    · simp [same]

theorem fold_observe {f : CandidateData → CacheEntry → Except ReadError CandidateData}
    (cache : ReadCache) (coherent : Coherent cache)
    (step : ∀ data entry next, entry ∈ cache → f data entry = .ok next →
      ∀ key, next.observe key = if key = entry.key then .bytes entry.bytes else data.observe key) :
    ∀ (items done : List CacheEntry) (init final : CandidateData),
      (∀ x ∈ done ++ items, x ∈ cache) → (∀ key, init.observe key = cacheObserve done key) →
      items.foldlM f init = .ok final → ∀ key, final.observe key = cacheObserve (done ++ items) key
  | [], done, init, final, _, observed, folded => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at folded
    subst folded
    simpa using observed
  | entry :: rest, done, init, final, inside, observed, folded => by
    rw [List.foldlM_cons] at folded
    cases stepped : f init entry with
    | error e =>
      rw [stepped] at folded
      cases folded
    | ok next =>
      rw [stepped] at folded
      have entryIn : entry ∈ cache := inside entry (by simp)
      have nextObserved : ∀ key, next.observe key = cacheObserve (done ++ [entry]) key := by
        intro key
        rw [step init entry next entryIn stepped key, observe_append done entry key
          (fun first member same => coherent first (inside first (by simp [member])) entry
            entryIn same), observed key]
      have shifted := fold_observe cache coherent step rest (done ++ [entry]) next final
        (fun x member => inside x (by simpa using member)) nextObserved folded
      simpa using shifted

theorem retain_step (hash : Hash) (cache : ReadCache)
    (retainable : ∀ entry ∈ cache, Retainable hash entry) (before : CandidateData)
    (entry : CacheEntry) (after : CandidateData) (member : entry ∈ cache)
    (stepped : (match entry.key.space with
      | .blob => do
        let (data, ref) ← before.putBlob hash entry.bytes
        if objectKey (.blob ref) = entry.key then pure data else Fvapi.Store.Startup.graph
      | .record => do
        let .ok (.obj members) := Fvapi.Json.decode entry.bytes.toByteArray |
          Fvapi.Store.Startup.graph
        let some kind := kindOfName (textAt (.obj members) "kind") | Fvapi.Store.Startup.graph
        let (data, ref) ← before.putRecord hash kind (field (.obj members) "payload")
        if objectKey (.record ref) = entry.key then pure data else Fvapi.Store.Startup.graph) =
      .ok after) (key : ObjectKey) :
    after.observe key = if key = entry.key then .bytes entry.bytes else before.observe key := by
  have checks := retainable entry member
  unfold Retainable at checks
  cases space : entry.key.space with
  | blob =>
    simp only [space] at stepped
    cases put : before.putBlob hash entry.bytes with
    | error e => simp [put, bind, Except.bind] at stepped
    | ok pair =>
      obtain ⟨data, ref⟩ := pair
      simp only [put, bind, Except.bind] at stepped
      split at stepped
      · next keyEq =>
        simp only [pure, Except.pure, Except.ok.injEq] at stepped
        subst stepped
        obtain ⟨_, observe⟩ := FvapiProof.Store.Startup.put_blob_observe before data hash
          entry.bytes ref put key
        rw [observe, keyEq]
      · simp [Fvapi.Store.Startup.graph] at stepped
  | record =>
    simp only [space] at stepped checks
    obtain ⟨members, kind, value, decoded, kinded, encoded, _, _, _⟩ := checks
    simp only [decoded, kinded] at stepped
    cases put : before.putRecord hash kind (field (.obj members) "payload") with
    | error e => simp [put, bind, Except.bind] at stepped
    | ok pair =>
      obtain ⟨data, ref⟩ := pair
      simp only [put, bind, Except.bind] at stepped
      split at stepped
      · next keyEq =>
        simp only [pure, Except.pure, Except.ok.injEq] at stepped
        subst stepped
        obtain ⟨_, observe⟩ := FvapiProof.Store.Startup.put_record_observe before data hash kind
          _ ref put key
        rw [observe, keyEq, encoded]
      · simp [Fvapi.Store.Startup.graph] at stepped

/-- `retainCache` over a coherent, retainable cache observes exactly the cache. -/
theorem retain_observe (hash : Hash) (cache : ReadCache)
    (retainable : ∀ entry ∈ cache, Retainable hash entry) (coherent : Coherent cache)
    (data : CandidateData) (retained : Fvapi.Store.Startup.retainCache hash cache = .ok data) :
    ∀ key, data.observe key = cacheObserve cache key := by
  unfold Fvapi.Store.Startup.retainCache at retained
  have folded := fold_observe cache coherent (fun before entry after member stepped key =>
    retain_step hash cache retainable before entry after member stepped key) cache [] {} data
    (fun x member => by simpa using member) (fun key => rfl) retained
  simpa using folded

/-- Equal observations ⇒ equal decoded world. -/
theorem observe_world (data : CandidateData) (cache : ReadCache)
    (observed : ∀ key, data.observe key = cacheObserve cache key) :
    data.world = cacheWorld cache := by
  have getAt : ∀ key, Std.TreeMap.get? (Fvapi.Store.CandidateData.objects data)
      (Fvapi.Store.objectAddress key) = (cached cache key).map CacheEntry.bytes := by
    intro key
    have same := observed key
    unfold CandidateData.observe cacheObserve at same
    rw [Std.TreeMap.get?_eq_getElem?]
    cases found : (Fvapi.Store.CandidateData.objects data)[Fvapi.Store.objectAddress key]? <;>
      cases entry : cached cache key <;> simp_all
  unfold CandidateData.world cacheWorld
  congr 1
  · funext reference
    exact getAt _
  · funext reference
    rw [getAt]
    cases cached cache (objectKey (.record reference)) with
    | none => rfl
    | some item =>
      simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some]
      cases decodeRecord reference.kind item.bytes <;> rfl

end FvapiProof.Store.SnapshotRetain
